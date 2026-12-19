# Architecture Blueprint

This document describes the technical design of `jscheck` (working name): a single-binary JavaScript type inferencer, CI checker, and LSP built in Rust.

---

## 1. Single Binary, Three Entry Points

One binary exposes all user-facing modes over the exact same core engine:

| Invocation | Purpose |
| :--- | :--- |
| `jscheck check <paths>` | Headless CI & CLI checker. Runs analysis across files/modules, prints span-annotated diagnostics, and exits non-zero on guaranteed errors. Supports `--format pretty\|json`. |
| `jscheck inspect <file>` | Developer & debugging tool. Prints inferred types for bindings/expressions, function summaries, and optional CFG/constraint dumps. |
| `jscheck --lsp` | Runs a stdio Language Server Protocol (LSP) daemon providing live hover, diagnostics, go-to-definition, and inferred completions. |

---

## 2. Crate / Module Layout

Keep the workspace lean—split along true dependency boundaries so the inference core stays pure, fast to compile, and trivial to test:

```text
crates/
├── jscheck-types/     # Arena, TypeId/VarId, Simple-sub polarity, simplification, pretty-printer
├── jscheck-infer/     # oxc_parser frontend, CFG lowering, constraint generation & solver, diagnostics
├── jscheck-workspace/ # Multi-file module graph (oxc_resolver), export summaries, stdlib/builtin models
├── jscheck-lsp/       # tower-lsp / lsp-server adapter translating LSP requests to workspace queries
└── jscheck-cli/       # Single binary entrypoint: `check`, `inspect`, and `--lsp`
```

> **Early-phase tip:** Start with `jscheck-types`, `jscheck-infer`, and `jscheck-cli` in Phases 0–4. Introduce `jscheck-workspace` in Phase 5 and `jscheck-lsp` in Phase 6 once the single-file inference core is battle-tested.

---

## 3. Analysis Pipeline

```mermaid
flowchart LR
    Src["JS (.js/.mjs/.cjs) or HTML (.html/.htm)"] --> Extract["HTML script-tag extractor (byte-offset preserving)"]
    Extract --> Parse["oxc_parser + oxc_semantic"]
    Parse --> Lower["Intra-Procedural CFG / SSA Lowering"]
    Lower --> Gen["Constraint Generation (Simple-sub + Deferred Ops)"]
    Gen --> Solve["Polar Subtyping Solver + Widening"]
    Solve --> Simp["Type Simplification & Coalescing"]
    Simp --> Out1["Hover / Completions / Inspect"]
    Solve --> Diag["Success-Typing Diagnostic Engine + Blame Traces"]
    Diag --> Out2["CLI / CI Check & LSP Diagnostics"]
```

### Stage 0.5: HTML `<script>` Extraction (`.html` / `.htm`)
When the input file is HTML, a lightweight, fault-tolerant `<script>` scanner extracts embedded JavaScript blocks before invoking `oxc_parser`:
- **Script classification:**
  - Classic inline `<script>` (no `type`, or JS MIME types like `text/javascript`, `application/javascript`, `text/ecmascript`) → parsed as `SourceType::script()`.
  - Module inline `<script type="module">` → parsed as `SourceType::mjs()` in its own isolated module scope.
  - Non-JS `<script type="...">` (e.g., `application/json`, `application/ld+json`, `importmap`, `text/template`) → skipped cleanly.
  - External `<script src="...">` → recorded as a script reference for multi-file workspace linking (Phase 5); its inline body (if any) is ignored per HTML spec.
- **Exact span remapping:** Every extracted script slice records its exact `base_offset: u32` in the host `.html` file. Every `Span` produced by `oxc_parser`, `oxc_semantic`, inference, or diagnostics is shifted by `+ base_offset` so CLI output, inline tests, and LSP hover/diagnostics point to the exact `.html` line and column.
- **Shared classic script scope:** Multiple classic `<script>` tags in the same HTML document execute sequentially in the same global/document environment—bindings declared in `<script>` #1 are visible to `<script>` #2 in document order. Each `<script type="module">` tag remains isolated (sharing only globals/`window` unless explicitly imported).

### Stage 1: Frontend (`oxc_parser` + `oxc_semantic`)
- Parses modern JS with full syntax error recovery (essential for mid-keystroke LSP editing).
- `oxc_semantic` resolves lexical scopes, bindings, closures, and references.
- **Boundary rule:** `oxc_ast` references (`'a`) are consumed during lowering/inference and **never** stored inside `TypeArena`. Only owned `Span`s (`u32` start/end offsets) and interned strings cross into the type engine.

### Stage 2: Intra-Procedural CFG Lowering
Pure AST walking cannot accurately model JavaScript's control flow or sequential mutation:
```js
const o = {};
o.x = 1;           // o evolves from {} -> { x: number }
if (typeof v === "string") {
  v.toUpperCase(); // v is narrowed to string in this branch
}
```
Each function body is lowered into a lightweight intra-procedural Control Flow Graph (CFG) of basic blocks with SSA-style versioned local bindings.
- At branch edges (`typeof x === "string"`, `x != null`, `"k" in obj`, `Array.isArray(x)`, `x instanceof Foo`), narrowing filters are inserted.
- At merge points (`phi` nodes), branch types join via union (`T1 | T2`) or fresh type variable with lower bounds from each predecessor.

### Stage 3: Core Type Representation (`Simple-sub` + Arenas)

All types live in a flat arena indexed by `Copy` IDs:

```rust
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub struct TypeId(pub u32);

#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub struct VarId(pub u32);

pub struct VarState {
    pub level: u32,                // Let-polymorphism generalization level
    pub lower_bounds: Vec<TypeId>, // Producers flowing INTO this var
    pub upper_bounds: Vec<TypeId>, // Consumers expecting FROM this var
    pub origin: Span,
}
```

Core type variants:
- **Primitives & Literals:** `Number`, `String`, `Boolean`, `Null`, `Undefined`, `Symbol`, `BigInt`, plus optional literal refinements (`LiteralStr("num")`, `LiteralNum(0)`, `LiteralBool(true)`) that widen to their base primitive when mutated or merged across large unions.
- **Polymorphic Variables:** `Var(VarId)` with lower/upper constraint bounds and generalization level (for HM/Simple-sub let-polymorphism).
- **Structural Composites:**
  - `Object { fields: BTreeMap<Atom, Field>, open: bool, proto: Option<TypeId> }`
  - `Array(TypeId)` and `Tuple(Vec<TypeId>)`
  - `Function { this_ty: TypeId, params: Vec<TypeId>, rest: Option<TypeId>, ret: TypeId }`
- **Algebraic & Special Types:**
  - `Union(Vec<TypeId>)` / `Inter(Vec<TypeId>)`
  - `Recursive { var: VarId, body: TypeId }` (`μT. ...`)
  - `Unknown` (unconstrained), `Dynamic` (opaque runtime boundary), `Never` (bottom), `Error` (syntax recovery).

### Stage 4: Deferred Constraints for Dynamic JS Semantics

Standard `Simple-sub` handles `lhs <: rhs` subtyping (`wrap(x) => [x]` works out of the box as `∀α. α -> α[]`). JavaScript also has **value-dependent operators and dispatch** (`+`, property lookup with optional chaining, `in`, callable/indexable checks).

Instead of prematurely forcing `a + b` to be `number` or `string`, we emit **deferred constraints** attached to type variables:

- `Add { lhs: TypeId, rhs: TypeId, out: TypeId, span: Span }`
  - When `lhs` and `rhs` receive concrete lower bounds:
    - `(Number, Number)` → flows `Number` into `out`
    - `(String, _)` or `(_, String)` → flows `String` into `out`
    - `(Number, Boolean)` → flows `Number` into `out` (following JS `+` semantics, optionally emitting a lint hint)
- `GetProp { base: TypeId, prop: PropKey, out: TypeId, span: Span }`
  - Handles object fields, prototype chain lookup, array/string builtin methods, and optional missing properties.
- `Call { callee: TypeId, this_ty: TypeId, args: Vec<TypeId>, ret: TypeId, span: Span }`
  - Instantiates polymorphic function summaries at the call site without polluting the function's generic definition.

### Stage 5: Polymorphism & Call-Site Summaries (Avoiding Exponential Blowup)

How we avoid both `tsserver`'s `any` collapse *and* whole-program exponential re-evaluation:
1. **Intra-module functions** are generalized using Simple-sub levels (let-polymorphism): a function's inferred type + deferred constraints form a compact **Function Summary**.
2. **At each call site**, the summary is instantiated with fresh `VarId`s at the caller's level. Deferred constraints (like `Add(a, b) -> out`) fire immediately on the caller's concrete argument types:
   - `add(1, 2)` instantiates `Add(number, number) -> out` ⇒ `out = number`.
   - `add("a", "b")` instantiates `Add(string, string) -> out` ⇒ `out = string`.
3. **Budget & Widening:** Recursive calls and deeply nested call chains enforce a bounded depth (and coinductive `(TypeId, TypeId)` cache). Once the bound is hit, types widen to a union or recursive `μT` type.

### Stage 6: Simplification & Pretty-Printing

Raw constraint graphs are noisy. Before displaying any type to users (hover, `inspect`, diagnostics) or snapshot tests:
1. **Coalesce** polar type variables: positive occurrences read lower bounds (unions), negative occurrences read upper bounds (intersections).
2. **Eliminate redundant variables:** Variables appearing strictly once in one polarity collapse directly to their bound.
3. **Normalize & Sort:** Flatten nested unions/intersections, drop `never` from unions, drop `unknown` from intersections, deduplicate, and sort deterministically (`BTreeSet`) so output never flakes.
4. **Render cleanly** in familiar TypeScript-like notation:
   - `<T>(x: T) => T[]`
   - `{ name: string, age: number }`
   - `string | number`

---

## 4. Design Decisions for Hard JavaScript Problems

### 4.1 Uncalled / Exported Functions
Because constraints flow both **forward** (producers → consumers) and **backward** (consumers → producers via upper bounds):
```js
export function greet(user) {
  return user.name.toUpperCase();
}
```
Even with zero callers, `user` accumulates the upper bound `{ name: { toUpperCase: () => R } }`. Hovering `user` shows its inferred required shape, and calling `greet({ name: 123 })` immediately flags a conflict because `number` lacks `toUpperCase`.

### 4.2 Mutable Aliasing (Strong vs. Weak Updates)
- **Local unescaped objects/arrays** (allocated in the current function and not yet passed to unknown functions or captured by escaping closures) get **strong updates**: `const o = {}; o.x = 1; o.y = "a";` produces `{ x: number, y: string }`.
- **Escaped / aliased objects** fall back to **weak updates** (monotonic widening of property types via union: `o.x` becomes `number | string`), preserving soundness without expensive whole-program alias analysis.

### 4.3 `this` Binding
Every non-arrow function takes `this` as an explicit hidden first parameter in its `Function` type:
- `obj.method(x)` passes `obj` as `this_ty`.
- `const m = obj.method; m(x)` passes `undefined` (strict mode) as `this_ty`—catching detached-method bugs!
- Arrow functions lexically capture enclosing `this`.

### 4.4 Recursion & Guaranteed Termination
- Subtyping (`constrain(lhs, rhs)`) tracks an active/visited set `HashSet<(TypeId, TypeId)>`. Re-encountering an in-progress pair succeeds coinductively.
- Expanding deferred constraints or instantiating recursive functions tracks a recursion depth cap (e.g., `MAX_DEPTH = 8`) and widens repeated structural nesting (`[T]` inside `[T]`) into `μX. Base | Array<X>`.

### 4.5 Provenance & Diagnostic Blame
Each `TypeId` / constraint edge stores a compact `Origin { span: Span, reason: Reason }`.
When a Success-Typing error triggers (e.g., calling a `number`), the diagnostic emits:
- **Primary label:** The failing call site (`bad()` — cannot call value of type `number`).
- **Secondary label(s):** Where the `number` originated and flowed (e.g., returned from `getCount()` at line 4).

### 4.6 Standard Library, DOM Globals, & Multi-File Boundaries
- **Builtins (`Array`, `String`, `Number`, `Object`, `Promise`, `Map`, `Set`, `Math`, `JSON`):** Modeled as compact built-in polymorphic type definitions in `jscheck-workspace`. Later phases may optionally parse `.d.ts` files (via `oxc_parser`'s TypeScript mode!) to ingest external npm/DOM library types automatically.
- **Browser / DOM environment for `.html` files:** Scripts inside `.html` files automatically receive core browser globals (`window`, `document`, `console`, `fetch`, `setTimeout`, `HTMLElement`, `Event`, `EventTarget`) so inline DOM code gets real inference without configuration.
- **Cross-file modules & `<script src>`:** Each module exports a **simplified module summary** (mapping export names to generalized types), and HTML `<script src="./app.js">` tags resolve through `oxc_resolver` / relative URL resolution into the document's script graph. Editing an internal implementation detail inside `a.js` does *not* invalidate downstream files if `a.js`'s exported summary did not change—solving [Meta Flow's scaling trap](./REFERENCES.md#meta-flow-types-first-architecture) without forcing manual annotations.

---

## 5. Incremental LSP Strategy

- **Phase 6 (Initial LSP):** Register for both `javascript` and `html` document languages. Keep parsed ASTs, extracted `<script>` ranges, module summaries, and diagnostics cached per open/workspace file in memory. On `textDocument/didChange`, re-parse and re-infer the edited file immediately (<10ms target); for `.html` files, translate LSP cursor positions directly via the host file's byte offsets (ignoring positions outside `<script>` tags) and only re-check dependents if exported summaries changed.
- **Future Scaling:** If large monorepos require fine-grained function-level memoization, wrap the pure `jscheck-infer` / `jscheck-workspace` queries in `salsa`—which is straightforward specifically because the core engine is pure and arena-indexed.

---

## 6. Research Attribution

All theoretical foundations referenced in this document (Simple-sub, Hindley–Milner, Success Typing, Abstract Interpretation, TAJS, SSA, k-CFA, Flow Types-First) are cited with links in [`docs/REFERENCES.md`](./REFERENCES.md).
