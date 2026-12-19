# AGENTS.md — Contributor & AI Agent Guidelines

This document defines the non-negotiable engineering standards, workflow rules, and architectural invariants for this repository. Read this before making any change.

---

## 1. Core Architectural Invariants (Do Not Violate)

### 1.1 Arena / Index-Based Data Structures Only
Type graphs, constraint sets, and control-flow graphs in a dynamic type inferencer are **inherently cyclic**.
- **ALWAYS** represent types, type variables, symbols, scopes, and CFG blocks as `Copy` integer IDs (`TypeId(u32)`, `VarId(u32)`, `SymbolId(u32)`, `BlockId(u32)`) stored in flat arena `Vec`s.
- **NEVER** use `Rc<RefCell<...>>`, `Arc<Mutex<...>>`, or self-referential lifetimes (`&'a Type`) for the type graph.

### 1.2 Cycle & Termination Safety Is Mandatory
Every recursive traversal over types, constraint bounds, object properties, or call graphs **MUST** be guaranteed to terminate even on cyclic or infinitely expanding inputs (e.g., `function f(n) { return n <= 0 ? 0 : [f(n - 1)]; }`).
- Maintain a visited set / coinductive cache (e.g., `HashSet<(TypeId, TypeId)>`) in subtyping/unification (`constrain`), simplification, and pretty-printing.
- Enforce bounded recursion/specialization depth and explicit widening to recursive types (`μT`) or unions.
- Any infinite loop or stack overflow on valid or malformed JS is a P0 bug.

### 1.3 Never Surrender to `Any`
Do not introduce a silent `Any` escape hatch just to get an unsupported JS construct to pass. Keep unknown states semantically distinct:
- `Unknown` — Unconstrained / not yet observed (open polymorphism).
- `Dynamic` — Explicitly opaque runtime boundary (`eval`, `Proxy`, unmodeled FFI, dynamic computed keys when key set is unknown).
- `Never` — Unreachable / bottom type (post-`throw`, contradictory narrowing).
- `Error` — Syntax error / broken AST node recovered from the parser (suppresses cascading diagnostics).

### 1.4 Success Typing for Diagnostics
Diagnostics must follow the **Success Typing** principle:
- **Hard errors** are emitted **only** when a runtime failure is provably guaranteed along an executable path (e.g., calling a guaranteed `number`, reading a property on guaranteed `null`/`undefined`, provably impossible operation).
- **Never** emit a hard error on valid dynamic JavaScript merely because the analyzer cannot statically prove it safe. Widen gracefully or emit an opt-in hint/warning instead.

### 1.5 Provenance / Blame Tracking
Every type introduction and constraint edge should carry a source `Span` (from `oxc_span`) or origin tag. When a constraint fails, the diagnostic must be able to point to both **where the incompatible value originated** and **where it was consumed**.

### 1.6 Strict Separation of Core Engine and Surfaces
- The core inference/analysis crates must have **zero** dependencies on LSP libraries, terminal formatting, or filesystem I/O.
- CLI (`check`, `inspect`) and LSP (`--lsp`) are thin frontends over the exact same core query/analysis API.
- Use `oxc_parser`, `oxc_ast`, `oxc_semantic`, and `oxc_resolver` rather than writing custom JS parsers or module resolvers.

### 1.7 Research Attribution & Provenance
Attribution is a first-class standard in this repository—we explicitly credit the giants whose shoulders we stand on.
- Whenever you implement an algorithm, type rule, or architecture derived from prior research or prior art (e.g., Simple-sub, Hindley–Milner, Success Typing, SSA, k-CFA, TAJS), you **MUST**:
  1. Add or update its entry in [`docs/REFERENCES.md`](./docs/REFERENCES.md) with a working link (paper DOI, official site, or Wikipedia page) and a brief note on how we apply it.
  2. Cite the source in the implementing module's doc comment (e.g., `//! Polar subtyping solver based on Simple-sub (Parreaux, ICFP 2020). See docs/REFERENCES.md.`).
- When existing research does not cover a JavaScript-specific problem and we invent a novel extension or heuristic, document it under **Section 5 (Project-Specific / Novel Extensions)** of `docs/REFERENCES.md` so the boundary between prior art and original work stays transparent.

### 1.8 First-Class HTML `<script>` Span Fidelity
JavaScript embedded in `.html`/`.htm` `<script>` tags is a primary target surface, not an afterthought.
- Whenever JS code is extracted from an HTML document, **all spans** (bindings, hover entries, provenance origins, diagnostics) **MUST** be mapped back to exact byte offsets in the host `.html` file.
- Respect browser script semantics: consecutive classic `<script>` blocks share a document script scope, `<script type="module">` blocks have isolated module scopes, and non-JS `<script type="...">` blocks (e.g. `application/json`, `importmap`) are ignored.

---

## 2. Development Workflow & Commit Hygiene

### 2.1 One Feature (or One Refactor) Per Commit
- Keep commits small, focused, and atomic. **One logical feature, one inference rule, or one bug fix per commit.**
- **NEVER** mix structural refactoring with behavioral changes in the same commit. If a feature requires refactoring first, land the refactor commit (with all existing tests unchanged and passing), then land the feature commit.
- Follow Conventional Commits:
  - `feat(infer): support typeof narrowing in if/else branches`
  - `fix(solver): prevent cycle stack overflow in recursive array types`
  - `refactor(types): split polar type display into dedicated pretty module`
  - `test(corpus): add regression tests for correlated union dispatch`
  - `docs(arch): document local strong updates for object literals`

### 2.2 Required Checks Before Every Commit
Every commit must pass cleanly with zero warnings:
```bash
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo test
```
Do not commit broken builds, ignored tests (unless explicitly tracking an unimplemented future roadmap item with an issue/phase comment), or debug `println!` spam.

---

## 3. Testing & Regression Discipline

This project will undergo structural refactors as the type system matures (e.g., adding CFG narrowing, mutation tracking, or cross-file summaries). **Our test suite is our safety net.**

### 3.1 Every Feature & Bug Fix Requires Tests
No feature commit is complete without tests covering:
1. **Positive inference tests:** Verify the exact inferred type (e.g., `wrap("hi")` -> `string[]`, `wrap(1)` -> `number[]`).
2. **Polymorphism / isolation tests:** Verify that instantiating a function at call site A does **not** pollute its type at call site B.
3. **Diagnostic tests:** Verify that guaranteed crashes produce the expected error with accurate spans, and that valid dynamic equivalents produce **zero** errors (no false positives).
4. **Termination / fuzz edge cases:** Whenever touching constraints, recursion, or unions, add a cyclic or self-referential test case.

### 3.2 Preferred Test Style: Inline Expectation Fixtures
Prefer concise inline-assertion tests (similar to Twoslash / `rust-analyzer`) so test expectations stay readable and decoupled from internal arena IDs:

```js
function wrap(x) {
  return [x];
}

const a = wrap("hello");
//    ^? string[]

const b = wrap(42);
//    ^? number[]

const bad = 123;
bad();
// ^ @error: cannot call value of type `number`
```

- Tests should assert against **simplified, pretty-printed user-facing types** (not raw internal `VarId(17)` numbers), so refactoring internal solver IDs doesn't break unrelated tests.
- Maintain separate unit tests for internal solver invariants (e.g., cycle detection, widening, arena deduplication).
- **Never** weaken, delete, or skip an existing regression test to make a refactor pass without documenting why the previous expectation was wrong.

### 3.3 Keep `docs/TEST_CORPUS.md` in Sync
When a milestone test case from `docs/TEST_CORPUS.md` starts passing, convert it into an active automated test and check it off in the corpus/roadmap.

---

## 4. Architecture & Implementation Guardrails

### 4.1 Build in Vertical Slices (Follow `docs/ROADMAP.md`)
- Prove the core inference engine on standalone JS snippets **before** building LSP protocol handlers or multi-file caching.
- **Do NOT** introduce `salsa` or complex multi-threaded incremental caches in early phases. Start with clean, pure, deterministic per-file/per-module functions; add incremental memoization only when multi-file benchmarks justify it.

### 4.2 Keep Displayed Types Human-Readable
Constraint-based inferencers can easily produce unreadable monsters like `α12 & (string | α19) | never`.
- Run a dedicated **type simplification / coalescing pass** before rendering types for hover, `inspect`, or diagnostics.
- Normalize unions/intersections (deduplicate, eliminate `never` from unions, eliminate `unknown` from intersections, sort deterministically so test snapshots never flake).

### 4.3 Deterministic Output Everywhere
- Never iterate over `HashMap` / `HashSet` in ways that affect constraint ordering, pretty-printed type strings, union member order, or diagnostic ordering.
- Use `IndexMap` / `IndexSet` or `BTreeMap` / `BTreeSet` anywhere iteration order is observable.

---

## 5. Anti-Patterns to Reject

If you catch yourself doing any of the following, stop and redesign:

- Adding `Type::Any` to silence an unhandled AST node.
- Evaluating a function body from scratch at every call site with no memoization or depth bound (exponential blowup risk).
- Coupling `oxc_ast` lifetime parameters (`'a`) directly into the `TypeArena` or solver state.
- Emitting errors for idiomatic dynamic JS where a value *might* be valid at runtime.
- Implementing LSP features (hover/completion) by duplicating inference logic instead of querying the core engine.
- Making a 1,500-line commit that adds five JS features at once with two superficial tests.

---

## 6. Session Checklist for AI Agents

When starting a task in this repository:
1. Read `docs/ROADMAP.md` and `docs/ARCHITECTURE.md` to confirm the current phase and design conventions.
2. Check `git log -n 10 --oneline` to match the repo's recent style and granularity.
3. Propose or select **one** scoped feature/fix.
4. Write failing tests (or update inline fixtures) for the target behavior.
5. Implement the minimal, clean change adhering to all Section 1 invariants.
6. Run `cargo fmt --check && cargo clippy --all-targets -- -D warnings && cargo test`.
7. If implementing a research-backed algorithm or novel extension, update `docs/REFERENCES.md` and module doc-comment citations.
8. Commit cleanly with one logical change per commit.
