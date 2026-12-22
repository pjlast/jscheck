# Literal Types — Design

Status: **design only, not implemented.** This document scopes what it takes to
preserve concrete primitive values (`4`, `"option2"`, `true`) through
inference, display them, and exploit them in guard pruning — extending the
existing `LiteralStr` / `LiteralBool` refinements to numbers. Implementation
should land in the phases in §9, one phase per commit (AGENTS.md §2.1).

## 1. Motivation

```js
function dependsOnString(str) {
  if (str === 'option1') {
    return 4;
  }
  if (str === 'option2') {
    return { num: 4 };
  }
  return null;
}

const a = dependsOnString('option2');
// Desired: { num: 4 } — not just { num: number }
```

With `a.num` known to be `4`, downstream guards become decidable:

```js
generateConst(a.num, matrix) // typeLength >= 4 is provable: number[]
```

A literal is a *refinement* of its primitive type: every `4` is a `number`,
but not every `number` is `4`. Keeping the refinement where it is provable —
and widening honestly where it is not — is the whole feature. It must not
turn into a silent `Any` escape hatch (AGENTS.md §1.3) or a source of false
positives (Success Typing, §1.4): an unprovable value stays `number`.

### Verified baseline (release build, before any change)

| Call | Current result | Desired |
|---|---|---|
| `dependsOnString('option1')` | `number` | `4` |
| `dependsOnString('option2')` | `{ num: number }` | `{ num: 4 }` |
| `dependsOnString('other')` | `null` | `null` (unchanged) |
| `generateConst(4, matrix)` | `null \| number[]` | `number[]` |

Branch pruning by string equality already works (the `ConditionalFlow` /
`GuardFilter` machinery evaluates `EqualsStr` against `LiteralStr` leaves).
What is missing is only (a) preserving the numeric literal through return
frames and object fields, and (b) a decidable numeric-comparison guard.
`NumericLiteral` currently infers as the bare `Prim::Number`
(`crates/jscheck-infer/src/infer/expr.rs:39`).

## 2. What already exists (reuse, don't duplicate)

`LiteralStr(String)` and `LiteralBool(bool)` are arena `TypeData` variants
(`crates/jscheck-types/src/arena.rs:53-59`) that are subtypes of their
primitive. Their touchpoints are the template for `LiteralNum`:

| Subsystem | `LiteralStr` / `LiteralBool` behavior | File |
|---|---|---|
| Inference of literals | `StringLiteral` → `literal_str`, `BooleanLiteral` → `literal_bool` | `infer/expr.rs:28-40` |
| Subtyping (`constrain`) | same value: ok; literal <: `Prim`; `Prim` !<: literal → conflict | `solver.rs:2183-2188` |
| Union-right membership | `is_structurally_compatible` mirrors the same three cases | `solver.rs:3610-3613` |
| Prototype member access | dedicated `(LiteralStr, Object)` / `(LiteralBool, Object)` arms delegate to `builtin_prim_member` | `solver.rs:2506-2526` |
| Guard evaluation | `EqualsStr` / `EqualsBool` (3-valued), `Truthy` (`""`/`false` falsy), `Typeof`, `eval_prop_guard_on_leaf` | `solver.rs:1759-1939, 2035-2061` |
| Branch-guard extraction | `extract_path_eq_str_pair` / `extract_path_eq_bool_pair`, both operand orders | `narrow.rs:229-258, 427-450` |
| Narrowing facts | `PropEqualsStr` + `leaf_matches_fact` | `narrow.rs:71-76, 1410-1452` |
| Guards on schemes | `graft_type` copies literals by value | `solver.rs:471-472` |
| Display | **widened**: `LiteralStr` → `string`, `LiteralBool` → `boolean` in `Coalescer::coalesce` | `pretty.rs:434-436` |
| Deferred ops | `+` (`DeferredConstraint::Add` / `eval_add_pair`) string-dominance, `GetProp` dynamic keys | `solver.rs:1290-1407, 2099-2124` |
| `.d.ts` lowering | `TSLiteralType` string/bool → literals; numeric → bare `number` | `dts.rs:1657-1670` |

No other mechanism is needed: literal handling is uniformly "add the variant
to every match that already handles the string/bool literals, with the
value-comparison substituted". The compiler's exhaustiveness checks find
most sites; the non-exhaustive catch-alls are listed in §4.

## 3. Representation: `LiteralNum`

### 3.1 The `f64` equality problem

`TypeData` derives `Eq`, `PartialEq`, and `Hash` (`arena.rs:49`), but `f64`
implements none of them. Options:

1. **`LiteralNum(f64)` + hand-written `PartialEq`/`Eq`/`Hash` for `TypeData`.**
   Comparing via `to_bits()` after normalization. Loses the derived impls
   for the whole enum — every future variant must be considered.
2. **`LiteralNum(u64)` storing `f64::to_bits()`.** The enum keeps its
   derives untouched. Accessors: `arena.literal_num(f64) -> TypeId` and a
   helper `literal_num_value(&TypeData) -> Option<f64>` (or a method on
   `TypeData`). Display, equality, and arithmetic all decode the bits.
   This is the recommended option: zero churn to existing derives, and the
   bit pattern *is* the canonical identity of a JS number.
3. **`LiteralNum(String)` (source raw text).** Rejected: `"4"`, `"0x4"`,
   `"4.0"`, and `"4e0"` are the same value but different strings, breaking
   value equality in `constrain`/`is_structurally_compatible`.
4. **`Int(i64)` / `Float` split.** Rejected: `oxc` already parses every
   numeric literal to `f64` (`oxc_ast::NumericLiteral::value: f64`), so
   `4` and `4.0` are indistinguishable at the AST. A split would need a
   second source of truth (the `raw` field) and would still collapse on
   computed values.

### 3.2 Normalization rules (applied in `arena.literal_num`)

- **Non-finite values are literals too.** `NaN` and `±Infinity` (e.g.
  `1e999` overflows to `Infinity`) are preserved as `LiteralNum` and
  displayed as `NaN` / `Infinity` / `-Infinity`. They are valid JS with
  defined semantics, so this is a display signal only — never a hard
  error (Success Typing, §1.4). Bit equality stays sound as *type*
  identity because all `NaN` bit patterns canonicalize to `f64::NAN` in
  `literal_num`; guard evaluation must still special-case `NaN`
  (`NaN !== NaN`, every comparison false) — see §4.3. (Revised after
  Phase 1 shipped with a finite-only fallback; the original rationale —
  `NaN !== NaN` — only applies to guard evaluation, not type identity.)
- **`-0.0` → `0.0`.** JS `-0 === 0` is `true`; keeping distinct bit
  patterns for equal values would split leaves that must merge.
- All other values are stored as-is. Equality is exact bit equality —
  there is no epsilon, matching JS `===` on numbers.
- **No interning (yet).** `literal_str` / `literal_bool` `alloc` a fresh
  node per occurrence and rely on value-based `constrain` arms. `literal_num`
  should do the same for consistency; duplicate `TypeId`s are already
  handled by the `collect_*_leaves` dedup-by-id + 64-leaf cap. An optional
  `IndexMap<u64, TypeId>` interning table is a later optimization, not a
  correctness requirement (see §10).

## 4. Subsystem inventory — every touchpoint

### 4.1 Arena (`crates/jscheck-types/src/arena.rs`)

- Add `TypeData::LiteralNum(u64)` (bits) next to the other literals.
- Add `pub fn literal_num(&mut self, value: f64) -> TypeId` (accepts
  non-finite values; normalizes `-0.0` → `0.0` and all `NaN` payloads to
  the canonical `f64::NAN` bits).
- `type_level_rec` leaf arm: add `| TypeData::LiteralNum(_) => 0`.

### 4.2 Subtyping (`crates/jscheck-types/src/solver.rs`)

`constrain` (the `match (lhs, rhs)` ladder), in the same position as the
string/bool literal arms and **before** the catch-all conflict arm:

```rust
(TypeData::LiteralNum(a), TypeData::LiteralNum(b)) if a == b => {}
(TypeData::LiteralNum(_), TypeData::Prim(Prim::Number)) => {}
// Deliberately absent: (Prim::Number, LiteralNum) falls through to conflict.
// A generic number is not provably 4.
```

- `is_structurally_compatible` (union-on-the-right): same three cases.
  This is what prevents `constrain(Prim::Number, Union([LiteralNum(4)]))`
  from spuriously "matching" — and prevents `LiteralNum(4)` from being
  rejected by a union that legitimately contains it.
- `(LiteralNum(_), Object)` arm mirroring `LiteralStr`/`LiteralBool`:
  delegate to `builtin_prim_member(Number, …)`, missing members → `undefined`
  (never a conflict; Success Typing). Without this arm, reading `.toFixed`
  on a literal would hit the catch-all and produce a false positive.
- Audit `is_member_compatible_with_consumer` / `is_member_compatible_rec`
  for literal-vs-`Prim` handling; it gates union/intersection
  compatibility decisions and must agree with `constrain`.
- `graft_type`: add `LiteralNum(bits) => arena.literal_num_value(bits)`
  (decode, re-encode via `literal_num`; bits round-trip exactly).
  `instantiate_rec` needs no change: its final leaf fallthrough returns
  the type unchanged, which is correct for a literal.

### 4.3 Guard algebra (`solver.rs` `GuardKind`, `eval_guard_on_leaf`)

Two new guard kinds, mirroring `EqualsStr`/`EqualsBool`:

```rust
EqualsNum { value: u64 /* f64 bits */, positive: bool }
NumberCmp { op: CmpOp, value: u64, positive: bool } // op: Lt | Le | Gt | Ge
```

Evaluation rules (3-valued, same shape as `EqualsStr`):

| Leaf | `EqualsNum { value, positive }` | `NumberCmp { op, value, _ }` |
|---|---|---|
| `LiteralNum(bits)` | `AlwaysTrue` iff `bits == value` **and the leaf is not `NaN`** (then flip by `positive`); `NaN` → `AlwaysFalse` | compare decoded `f64`s; `NaN` leaf or `NaN` value → `AlwaysFalse` |
| `Prim::Number` | `Either` | `Either` — no literal refinement, cannot decide `>= 4` |
| `Dynamic` / `Unknown` / `Error` | `Either` | `Either` |
| anything else (`LiteralBool`, `LiteralStr`, `null`, …) | `AlwaysFalse` (flip by `positive`) | `AlwaysFalse` |

Also:

- `Truthy`: `LiteralNum(0.0 bits)` → `AlwaysFalse`; all other literals →
  `AlwaysTrue`. (Currently `_ => Either`, so `if (n)` on a known `0`
  cannot prune today.)
- `Typeof`: add `LiteralNum` to the `"number"` arm.
- `eval_prop_guard_on_leaf`: add a `LiteralNum` arm mirroring
  `LiteralBool` — `Number.prototype` members via `has_builtin_prim_member`,
  everything else → `undefined`. This is what makes `o.num === 4`
  decidable through `Prop { prop: "num", inner: EqualsNum }`, and what
  makes `o.num >= 4` decidable through `Prop` + `NumberCmp`.
- `negate_guard` (`narrow.rs:600`): flip `positive` for both new kinds
  (same as `EqualsStr`/`EqualsBool`), so else-branch negation stays sound.

### 4.4 Guard extraction (`crates/jscheck-infer/src/narrow.rs`)

In `extract_branch_guard_depth`'s equality arm, alongside the string/bool
pairs:

- `extract_path_eq_num_pair(left, right)` — either operand order, unwrapping
  parentheses and unary `-` (negative literals are `UnaryExpression`, not
  `NumericLiteral`). Only for `StrictEquality` / `StrictInequality`.
  **Loose `==` / `!=` must NOT extract `EqualsNum`:** JS loose equality
  coerces (`true == 1`, `"1" == 1`), so evaluating an `EqualsNum` guard
  against a `LiteralBool(true)` or `LiteralStr("1")` leaf as `AlwaysFalse`
  would be unsound. `EqualsStr`/`EqualsBool` have the same latent issue
  for loose operators, but numbers are the first kind where the coercion
  crosses primitive kinds, so this is the place to draw the line.
- New comparison arm for `<` / `<=` / `>` / `>=` (strict only — these
  operators are never loose): `extract_path_cmp_num_pair`, flipping `op`
  when the literal is on the left (`4 <= x` ⇔ `x >= 4`). The scrutinee
  must be an `extract_expr_path` path (identifier / member chain).
  Unary-minus literals supported the same way as equality.

This is the change that unblocks `generateConst(4, …)`: the
`ConditionalFlowMulti` firing already cartesian-products per-scrutinee
leaves and evaluates each guard; once `typeLength`'s leaf is
`LiteralNum(4)` and `>= 4` is a guard, the then-branch is provably taken.

### 4.5 Narrowing facts (`narrow.rs`)

`extract_facts_into` currently produces `PropEqualsStr` for
`obj.kind === "num"` but no fact at all for bare `x === 4`. Add:

- `NarrowFact::EqualsNum { sym, value, positive }` — direct scrutinee.
- `NarrowFact::PropEqualsNum { sym, prop, value, positive }` — property.
- `leaf_matches_fact` arms mirroring `PropEqualsStr`: `LiteralNum` →
  match/non-match by bits; `Prim::Number` → both (conservative);
  anything else → non-match. `Truthy` fact arm: `LiteralNum(0)` falsy,
  other literals truthy. `Typeof` fact arm: `LiteralNum` matches `"number"`.

Facts drive `apply_narrow_facts` (symbol rebinding in then/else branches),
which is a second, independent pruning path from `ConditionalFlow` — both
need the literal arms or one path will silently keep widening.

### 4.6 Inference of literals and operators (`infer/expr.rs`)

- `Expression::NumericLiteral(n)` → `literal_num(n.value)` (non-finite
  included; see §3.2).
- `UnaryOperator::UnaryNegation` / `UnaryPlus` on a `LiteralNum` argument
  → folded literal (negating `0.0` normalizes to `0.0`). Other unary ops
  keep returning `number()`.
- Arithmetic (§5) — deferred folding, not immediate widening.
- Comparisons (`<`, `===`, …) keep returning `boolean()` in Phase 1.
  Returning `LiteralBool` when both operands are literals is a display-only
  nicety; guard extraction is syntactic, so it buys no pruning. Defer it
  to avoid snapshot churn.

### 4.7 Deferred operations (`solver.rs`)

- `eval_add_pair`: `(LiteralNum(a), LiteralNum(b))` → `LiteralNum(a+b)`
  (non-finite results preserved, `NaN` canonicalized). `(LiteralNum, Prim::Number)` /
  `(Prim::Number, LiteralNum)` → `Prim::Number` (literal lost, honestly).
  Keep the string-dominance and `LiteralBool` arms untouched.
- `GetProp` firing: the `Prim::Number` arm (array index) must also fire
  for `LiteralNum` — otherwise `arr[1]` on a concrete array silently
  leaves the result `Unknown`. Numeric *object* keys (`obj[1]`) stay
  unmodeled (pre-existing gap, out of scope).
- `collect_concrete_leaves` / `collect_guard_value_leaves` need no change:
  literals fall into the `_ => push` leaf arm, exactly like
  `LiteralStr`/`LiteralBool`.

### 4.8 Pretty-printing (`crates/jscheck-types/src/pretty.rs`)

The display decision is the one real product choice here (see §6).

- Add `DisplayType::LiteralNum(u64)` (or carry the `f64`).
- `Coalescer::coalesce`: map `TypeData::LiteralNum(bits)` → `DisplayType::LiteralNum(bits)`
  (Phase 1: preserve; see §6 for the widening alternative).
- `collect_polarities` and `contains_var` leaf arms: add `LiteralNum(_)`.
- `render`: integral values print without a decimal point (`4`, not `4.0`);
  non-integral via Rust's shortest round-trip `f64` formatting (`2.5`,
  `0.30000000000000004` — faithful to the value, not the source text).
- `simplify`: union dedup via `BTreeSet<DisplayType>` already collapses
  duplicate literals and drops `never` for free. Audit intersection
  simplification: `LiteralNum(4) & Prim::Number` should absorb to
  `LiteralNum(4)` and `LiteralNum(4) & LiteralNum(5)` to `never`. The
  current `simplify` has **no** such absorption for `LiteralStr` either —
  if it is missing, decide whether to add it for numbers only or for all
  literal/primitive pairs in one pass. (Do not change `LiteralStr`/`LiteralBool`
  behavior in the numeric-literal commit; AGENTS.md §2.1.)
- `collect_members_rec`: `Prim::Number` and `LiteralNum` both offer
  `Number.prototype` members — add `LiteralNum` to the existing number arm
  so completion on a known `4` still works.

### 4.9 Other sites (small, mechanical)

- `infer/pattern.rs` `Undefinedness` matches: `LiteralNum` → `Never`
  (a literal number is never `undefined`), in both `undefinedness` helpers.
- `dts.rs`: `TSLiteralType::NumericLiteral` and the `UnaryExpression`
  case (`-4`) → `literal_num` / negated literal; `TSEnum` initializers
  with `NumericLiteral` → `literal_num` (currently all non-string
  initializers collapse to `number`).
- `infer/stmt.rs:1085` (`iterable_element_type`): `LiteralNum` is not
  iterable → falls to `unknown` element, which is already the `_` arm's
  behavior; no change expected, but confirm.

## 5. Arithmetic folding (Phase 3, not Phase 1)

Today only `+` is deferred (`DeferredConstraint::Add`, so late-arriving
lower bounds can still fold); `-`, `*`, `/`, `%`, `**`, shifts, and
bitwise ops return `Prim::Number` immediately in `infer_binary_expression`.
Literal folding should reuse the deferred pattern:

- Introduce `DeferredConstraint::NumericOp { op, lhs, rhs, out, span }` for
  the numeric-only ops (mirroring `Add`), folding only when *both* sides
  have a single literal leaf; mixed literal/number pairs yield `Prim::Number`.
- Division/modulo by zero and overflow to `±Infinity`/`NaN` fold to the
  corresponding non-finite `LiteralNum` (per §3.2). `**` with fractional exponents, shifts, and
  bitwise ops follow JS semantics (bitwise ops coerce via `ToInt32` —
  fold only when both operands are integral and in range, else `number`).
- **Termination:** deferred firing is bounded by the existing watcher /
  deferred-budget machinery; folding produces a concrete leaf, never a
  fresh variable, so it cannot loop. Add a cyclic/self-referential test
  (`function f(n) { return [f(n-1) + 1]; }`) per AGENTS.md §3.1(4).
- String `+` folding (`"a" + "b"` → `"ab"`) is a natural extension of
  `eval_add_pair` but is *not* part of this scope; the `Add` firing already
  has the pairwise structure if it is wanted later.

## 6. Display policy — the open decision

`LiteralStr` and `LiteralBool` are widened at display time, so hover
normally says `string` / `boolean` even when the value is known. The user's
motivation for numeric literals is precisely *not* to widen: `a` should be
`{ num: 4 }`. Three policies:

| Policy | Behavior | Problem |
|---|---|---|
| **Preserve always** | `const x = 4` hovers as `4`; union of returns `0 \| 1 \| 2` hovers as `0 \| 1 \| 2` | Hover noise for functions returning many literals (e.g. status-code tables); snapshot churn across the existing test suite. |
| **Widen always** (str/bool precedent) | `4` hovers as `number` | Defeats the feature for display; only guard pruning benefits. |
| **Preserve, widen above a cardinality threshold** | Single literal, or a union of ≤ *N* distinct literals, shows literally; larger unions collapse to `number` | Needs a defensible *N* (suggest 4, matching the `ConditionalFlowMulti` 64-combo cap spirit? No — independent). Adds a second, display-only subtyping rule to `simplify`. |

**Recommendation:** Phase 1 preserves always (simplest, and the motivating
examples need it). Phase 4 measures hover output on the three.js corpus
and picks a threshold from evidence, or keeps preservation if the churn is
small. Do not let the threshold be chosen by taste. Note: this decision
should eventually be made *uniformly* for `LiteralStr`/`LiteralBool` too —
but that is a separate commit, since it changes many existing expectations.

## 7. Risks and invariants

- **Loose-equality unsoundness** — the only soundness trap in the design
  (`true == 1`, `"1" == 1`). Mitigated by strict-only extraction (§4.4).
  Regression test required: `if (x == 1)` with `x: true` must not prune.
- **Union explosion** — a function called with 100 distinct numeric
  arguments accumulates 100 literal lower bounds; display and
  `collect_*_leaves` caps (64) bound the damage, but consider a
  widening trigger in Phase 4 (collapse a `Var`'s literal lower bounds to
  `Prim::Number` past a bound count). Phase 1 must not silently drop
  bounds; exhaustion behavior follows the array-push budget precedent
  (apply immediately / widen, never drop).
- **Float precision** — exact bit equality is JS `===` semantics, but
  computed literals (`0.1 + 0.2`) will *not* equal `0.3`. That is correct;
  do not add epsilon comparisons anywhere.
- **False positives from `Prim::Number` !<: `LiteralNum`** — any
  consumer demanding a specific literal (e.g. a `.d.ts` `type X = 4`)
  against a generic `number` must conflict *only* when the generic value
  is provably not that literal; under Success Typing, constraint
  propagation through `Var` lower bounds already handles this the same
  way `Prim::String` !<: `LiteralStr` does today. Verify with a diagnostic
  test before shipping Phase 1.
- **Determinism** — literal leaves iterate through `Vec`s / `BTreeSet`
  only; never iterate a `HashMap`/`HashSet` into display order
  (AGENTS.md §4.3). Union rendering sorts via `BTreeSet<DisplayType>`.
- **Termination** — every new arm is a leaf case in an already
  cycle-guarded traversal; no new recursion. Cyclic type tests remain
  mandatory.

## 8. Research attribution (AGENTS.md §1.7)

Literal types are prior art (TypeScript literal types; refinement types
generally). When implementing, add entries to `docs/REFERENCES.md` and
cite them in the implementing modules' doc comments — the
`LiteralStr`/`LiteralBool` precedent in `arena.rs` is the model. The
`NumberCmp` guard and the strict-only extraction rule are
JavaScript-specific extensions; document them under §5 (novel
extensions) of `REFERENCES.md` when implemented.

## 9. Phasing (one commit each)

1. **Core `LiteralNum`** — arena, `expr.rs` inference, `constrain` /
   `is_structurally_compatible` / `(LiteralNum, Object)`, `graft_type`,
   `pretty` display (preserve), `pattern.rs`, `GetProp`, `eval_add_pair`
   literal+literal folding, `Truthy`/`Typeof` guard + fact arms,
   `eval_prop_guard_on_leaf`. Acceptance: `dependsOnString` examples
   above; `const x = 4; x + 1` → `5` (via `Add` folding);
   `constrain(number, LiteralNum(4))` still conflicts.
2. **`EqualsNum` guards** — extraction, `GuardKind`, `eval_guard_on_leaf`,
   `negate_guard`, `EqualsNum`/`PropEqualsNum` facts. Acceptance:
   `if (n === 4)` prunes both branches for `n: 4` and `n: 5`; loose
   `==` does not prune; `generateConst(a.num, …)` with `a.num: 4` still
   blocked on `>=` (documented), but `typeLength === 4` variants prune.
3. **`NumberCmp` guards** — comparison extraction (incl. swapped
   operands and unary minus), evaluation. Acceptance:
   `generateConst(4, { isMatrix4: true, … })` → `number[]`;
   `generateConst(3, …)` → `null`; the `gc1` test expectation in
   `disjunctive_flag_guard_filters_concrete_leaves_in_then_branch` is
   tightened from `null | number[]` to `number[]` and fails without this
   phase. Three.js diagnostics stay at 7 (precision-only change).
4. **Arithmetic folding** — `DeferredConstraint::NumericOp` for
   `- * / % **`, shifts, bitwise; unary folding. Acceptance: `2 * 3` →
   `6`, `1 / 0` → `number`, `x * 2` with `x: number` → `number`.
5. **Policy & `.d.ts`** — widening threshold measurement (§6), `dts.rs`
   literal lowering, optional interning, optional `LiteralBigInt`
   (separate decision: bigint literals are strings in `oxc`
   `BigIntLiteral.raw`; value equality is string equality).

Each phase: `cargo fmt --check`, `cargo clippy --all-targets -- -D warnings`,
`cargo test`, and a release three.js re-run (expect 7 diagnostics until a
phase that fixes a remaining roadmap item; none of these phases should
change the count).

## 10. Test plan (per phase, AGENTS.md §3.1)

Inline expectation fixtures in `crates/jscheck-infer/src/infer/tests.rs`:

- **Positive:** `const four = 4; // ^? 4`, `const half = 2.5; // ^? 2.5`,
  `const neg = -4; // ^? -4`, `dependsOnString('option2')` → `{ num: 4 }`,
  `2 * 3` → `6` (Phase 4).
- **Isolation:** a polymorphic function returning its argument keeps
  per-call-site literals (`wrap(1)` → `1`, `wrap(2)` → `2`, no pollution).
- **Pruning:** `if (n === 4) return "four"; return "other"` with `n: 4`
  → `"four"`; with `n: 5` → `"other"`; `if (n >= 4)` with `n: 3` → else.
- **Diagnostics:** provably-wrong literal flow (`const x: 4 = 5` via a
  `.d.ts` demand, or `arr[1].map(...)` where `arr` is a `number` literal
  array) still errors; valid dynamic `number` flowing into a literal
  demand where the value is unknown stays silent (Success Typing).
- **Termination:** recursive function returning `[f(n - 1) + 1]`;
  self-referential object with a numeric-literal field.
- **Edge values:** `-0` → `0`, `1e999` → `Infinity`, `-1e999` →
  `-Infinity`, `1e999 + -1e999` → `NaN`, `0.1 + 0.2` ≠ `0.3`
  (assert both literal values, not equality), `if (n)` with `n: 0` →
  falsy branch, `if (n)` with `n: 2` → truthy branch.