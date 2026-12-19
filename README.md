# jscheck *(working name)*

A fast, dynamic-first static analyzer, type inferencer, CI checker, and Language Server (LSP) for **plain JavaScript**—written in Rust.

> **Note:** `jscheck` is a working placeholder name. Rename the crate and binary freely when initializing the repository.

---

## Why This Exists

JavaScript tooling today forces an uncomfortable binary choice:

1. **Adopt TypeScript (or heavy JSDoc annotations)** and accept a static type system that fights dynamic idioms, rejects valid correlated/polymorphic patterns, and requires manual type annotations everywhere.
2. **Write plain JavaScript** and suffer an editor experience (`tsserver` in JS mode) that immediately surrenders to `any` the moment an unannotated function parameter, empty array, callback, or post-hoc property mutation appears.

This project explores a third path: **lean into JavaScript's dynamic typing instead of giving up on it.**

If you write:

```js
function wrap(x) {
  return [x];
}

const a = wrap("hello"); // string[]
const b = wrap(42);      // number[]
```

or:

```js
function add(a, b) {
  return a + b;
}

const n = add(1, 2);       // number
const s = add("a", "b");   // string
```

or:

```js
export function greet(user) {
  return user.name.toUpperCase();
}
// Even with zero callers yet, we know:
// user: { name: { toUpperCase(): T } }
```

The checker should infer polymorphic, flow-sensitive, and usage-constrained types automatically—without requiring a single type annotation—and only flag errors it can prove will actually fail at runtime.

---

## Core Design Principles

1. **No `any` Surrender:** Unannotated parameters receive polymorphic type variables, not `any`. Functions are modeled as relational/polymorphic transformers, not rigid `any -> any` black holes.
2. **Algebraic Subtyping + Flow Sensitivity:** Combines constraint-based polymorphic inference (inspired by *Simple-sub* / *MLsub*) with intra-procedural control-flow analysis so narrowing (`typeof`, `in`, null checks) and sequential object construction (`const o = {}; o.x = 1;`) work naturally.
3. **Success Typing (Dialyzer Philosophy):** Diagnostics follow Erlang Dialyzer's rule—**report an error only when a crash is provably guaranteed** (e.g., calling a `number`, accessing a property on guaranteed `null`/`undefined`, provably incompatible operator/method usage). Never punish valid dynamic JS idioms with false-positive compiler nags.
4. **One Binary for CI and Editors:** A single fast Rust binary powers both headless CI verification and real-time editor tooling:
   - `jscheck check <paths>` — Run analysis in CI / terminal with human-readable or machine-readable diagnostics and proper exit codes.
   - `jscheck inspect <file>` — Dump inferred types, constraints, and flow graphs for debugging and exploration.
   - `jscheck --lsp` — Start a stdio Language Server Protocol (LSP) server for VS Code, Neovim, Helix, Zed, etc.
5. **Fast and Incremental by Construction:** Built on [`oxc`](https://oxc.rs) for spec-compliant, error-recovering JS parsing and an arena-based (`TypeId(u32)` / `VarId(u32)`) Rust type graph.

---

## Non-Goals (Scope Discipline)

To avoid the failure modes that stalled earlier dynamic JS analyzers:

- **Not a 100% sound whole-program verifier for arbitrary `eval`/`Proxy`/metaprogramming.** Dynamic boundaries are modeled explicitly (as `Dynamic` / open constraints) rather than silently breaking soundness or hanging the solver.
- **Not a TypeScript replacement or transpiler.** `jscheck` does not emit JS or invent new JavaScript syntax. It analyzes standard JavaScript (ESM & CJS).
- **Not a custom JS parser project.** Parsing and module resolution are delegated to `oxc_parser`, `oxc_semantic`, and `oxc_resolver`.

---

## Intellectual Foundations

This project stands on decades of programming language and static analysis research:

- **Simple-sub / MLsub** (Lionel Parreaux, ICFP 2020; Stephen Dolan, 2017) — Principal type inference with subtyping, structural records, unions, and intersections.
- **Success Typing / Dialyzer** (Tobias Lindahl & Konstantinos Sagonas) — Dynamic-first error reporting that avoids false positives.
- **Tern.js** (Marijn Haverbeke) — Constraint-propagation editor inference for unannotated JS.
- **TAJS** (Anders Møller et al.) & **Julia's Abstract Interpreter** — Call-site-aware abstract evaluation and widening for dynamic languages.
- **Meta Flow's "Types-First" Lesson** — Keeping per-function and per-module summaries compact and bounded so IDE latency stays fast as codebases grow.

---

## Documentation Map

| Document | Purpose |
| :--- | :--- |
| [`AGENTS.md`](./AGENTS.md) | Engineering rules, commit hygiene, testing discipline, and invariants for contributors and AI agents. |
| [`docs/ARCHITECTURE.md`](./docs/ARCHITECTURE.md) | Technical blueprint: crate layout, arena model, Simple-sub solver, CFG lowering, diagnostics, and LSP integration. |
| [`docs/ROADMAP.md`](./docs/ROADMAP.md) | Phased milestone plan broken into small, testable vertical slices. |
| [`docs/TEST_CORPUS.md`](./docs/TEST_CORPUS.md) | Canonical JS test cases defining expected inference, narrowing, and diagnostic behavior. |

---

## Planned CLI Usage

```bash
# Run type & bug checks across a project (CI-friendly)
jscheck check src/

# Inspect inferred types for every binding/expression in a file
jscheck inspect path/to/file.js

# Run as a Language Server over stdio
jscheck --lsp
```
