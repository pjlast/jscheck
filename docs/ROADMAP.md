# Development Roadmap

Each item below is designed to be **one focused vertical slice (roughly 1 commit)** paired with inline regression tests. We prove the core type inference math on standalone JS files *before* adding multi-file resolution or LSP protocol plumbing.

---

## Phase 0: Workspace Bootstrap & Test Harness

Goal: A compiling Rust workspace that parses JS with `oxc_parser`, runs inline `// ^?` and `// @error` expectation tests, and exposes `jscheck inspect`.

- [x] Initialize Cargo workspace (`jscheck-types`, `jscheck-infer`, `jscheck-cli`) + CI checks (`fmt`, `clippy`, `test`).
- [x] Integrate `oxc_parser` + `oxc_semantic` to parse `.js` files with syntax-error recovery.
- [x] Build the inline test runner supporting `// ^? <expected type>` hover assertions and `// @error: <substring>` diagnostic assertions.
- [x] Implement `jscheck inspect <file>` CLI subcommand printing inferred types for top-level bindings.
- [x] Extract inline `<script>` blocks from `.html`/`.htm` files with exact host byte-offset remapping, skipping non-JS MIME types (`application/json`, `importmap`, etc.) and external `src` bodies.

---

## Phase 1: Core `Simple-sub` Inferencer (Pure JS + Polymorphism)

Goal: Prove true annotation-free polymorphic inference (`wrap(x) => [x]`, higher-order functions, structural objects) with clean human-readable output.

- [x] Implement `TypeArena`, `TypeId`, `VarId`, primitive types, and polar `constrain(lhs, rhs)` solver with cycle cache.
- [x] Implement type simplification/coalescing and deterministic pretty-printer.
- [x] Infer primitive literals, `const`/`let` bindings, and variable references.
- [x] Infer array literals and tuple-to-array element unification (`[1, 2]`, `[1, "a"]`).
- [x] Infer object literals and static property reads (`obj.foo`), including structural upper-bound constraints on uncalled functions (`u => u.name`).
- [x] Implement let-polymorphism (generalization levels + call-site instantiation) for function declarations, function expressions, and arrow functions.
- [x] Support closures and higher-order functions (`apply(f, x) => f(x)`, `compose(f, g)`).
- [x] Support rest parameters (`...args`), default parameter values, and destructuring (`const { a, b } = obj`, `const [x, y] = arr`).
- [x] Share document-level top-level bindings across sequential classic `<script>` tags inside `.html` files while isolating `<script type="module">` tags.

**Phase 1 Exit Criteria:** `wrap("hi")` infers `string[]`, `wrap(42)` infers `number[]`, uncalled `greet(u)` infers `{ name: ... }` on `u`, and calling `wrap` with one type never pollutes another call site.

---

## Phase 2: Dynamic Operators, Control Flow, & Recursion

Goal: Handle real dynamic JS expressions, branching, narrowing, and guarantee termination on recursive code.

- [x] Lower function bodies into an intra-procedural CFG with SSA-versioned local bindings and merge (`phi`) unions.
- [x] Implement deferred operator constraints: `+` (`add(1, 2) -> number`, `add("a", "b") -> string`), arithmetic (`-`, `*`, `/`, `%`), comparisons, logical operators (`&&`, `||`, `??`), and template literals.
- [x] Support `if`/`else`, ternary (`?:`), `switch`, and early `return` / `throw` (`Never` propagation).
- [x] Implement control-flow narrowing: `typeof x === "..."`, `x === null` / `x != null`, truthiness checks, `"prop" in obj`, and `Array.isArray(x)`.
- [x] Support literal types for discriminants (`kind: "num"`) and correlated union dispatch (`handlers[msg.kind](msg.val)`).
- [x] Support loops (`for`, `while`, `for..of`) with fixed-point iteration and widening.
- [x] Handle direct and mutual recursion with depth caps and recursive type widening (`μT`), backed by termination stress tests.

**Phase 2 Exit Criteria:** `add(1, 2)` → `number`, `add("a", "b")` → `string`, `typeof` narrowing eliminates impossible branches, and recursive `nest(n)` terminates cleanly without stack overflow.

---

## Phase 3: Mutation, Objects, Prototypes, & `this`

Goal: Accurately model idiomatic imperative JavaScript without collapsing to `any`.

- [x] Sequential variable reassignment (`let x = 1; x = "hi";` with flow-sensitive local types).
- [x] Local strong updates on unescaped object literals (`const o = {}; o.x = 1; o.y = "a";`).
- [x] Local strong updates on empty arrays (`const arr = []; arr.push(1);` → `number[]`).
- [x] Escape detection: downgrade mutated objects/arrays to weak updates (union widening) once shared or captured by escaping closures.
- [x] Model `this` as a hidden first parameter on non-arrow functions (`obj.method()` vs detached `const m = obj.method; m()`).
- [x] Support `class` declarations, constructors, instance fields, inheritance (`extends`), and `instanceof` narrowing.
- [x] Model dynamic computed property access (`obj[k]`) safely (exact lookup for literal keys, union/value-type for known-key maps, `Dynamic` fallback otherwise).

**Phase 3 Exit Criteria:** Idiomatic imperative JS builders (`const o = {}; ...`) infer crisp object shapes, and detached `this` / mutated alias edge cases stay sound.

---

## Phase 4: Success-Typing Diagnostics & CI Runner

Goal: Make `jscheck check` genuinely useful in CI with zero false-positive noise and clear blame traces.

- [x] Attach provenance (`Origin { span, reason }`) to types and constraint edges.
- [x] Implement Success-Typing error checks:
  - Calling a guaranteed non-callable value (`number`, `string`, `null`, `undefined`, plain object).
  - Reading a property on guaranteed `null` or `undefined`.
  - Provably missing property/method on a closed, non-dynamic object shape.
  - Provably incompatible `this` context or arity mismatch where required parameters fail downstream.
- [x] Render rich terminal diagnostics with primary + secondary provenance labels (e.g., via `ariadne` or `miette`).
- [x] Implement `jscheck check <paths>` with exit codes (`0` clean, `1` errors, `2` usage/IO error) and `--format pretty|json`.

**Phase 4 Exit Criteria:** Running `jscheck check` on a multi-pattern test suite catches real bugs with multi-span blame trails and reports **0 false positives** on valid dynamic idioms.

---

## Phase 5: Standard Library & Multi-File Workspaces

Goal: Analyze real multi-file JavaScript projects and common built-in APIs without global re-check slowdowns.

- [x] Add `jscheck-workspace` using `oxc_resolver` for ESM (`import`/`export`), CommonJS (`require`/`module.exports`), and HTML `<script src="...">` script references.
- [x] Compute compact **Module Export Summaries** so editing a file only re-checks dependents when its exported summary changes.
- [x] Model core JS built-ins polymorphically (`Array.prototype.{map,filter,reduce,push,find}`, `String.prototype.*`, `Object.{keys,values,entries,assign}`, `Promise` + `async`/`await`, `Map`, `Set`, `Math`, `JSON`) plus core browser/DOM globals (`window`, `document`, `HTMLElement`, `Event`, `fetch`, `console`) for HTML scripts.
- [x] Handle dynamic boundaries cleanly (`JSON.parse` → `Dynamic`/`Unknown`, `Proxy`/`eval` → `Dynamic`).
- [x] *(Optional stretch)* Ingest `.d.ts` ambient type definitions via `oxc_parser` for Node.js/DOM/npm packages. *(Completed in Phase 7.)*

**Phase 5 Exit Criteria:** `jscheck check` runs accurately and quickly across a real multi-file JS project with `async`/`await` and standard library methods.

---

## Phase 6: Language Server (`--lsp`)

Goal: Deliver a snappy, modern JS IDE experience directly from the same binary.

- [x] Add `jscheck-lsp` crate (`tower-lsp` or `lsp-server`) wired to `jscheck --lsp`, registered for both `javascript` and `html` documents.
- [x] Support `textDocument/didOpen`, `didChange`, `didSave`, `didClose` with live diagnostic publishing.
- [x] Implement `textDocument/hover` showing simplified inferred types and function signatures.
- [x] Implement `textDocument/definition` and `textDocument/references` using `oxc_semantic` + workspace symbols.
- [x] Implement `textDocument/completion` using inferred structural shapes (including inferred upper bounds on uncalled function parameters!) plus workspace auto-import completions (`additionalTextEdits`) for JS and HTML `<script type="module">`.
- [x] Full `gopls`-grade LSP quality-of-life suite: `documentSymbol`, `workspace/symbol`, non-noisy inferred type `inlayHint`, mid-typing `signatureHelp`, read/write `documentHighlight`, safe cross-file `prepareRename` & `rename`, smart `codeAction` (auto-import, optional chaining `?.`, generate JSDoc with inferred types, remove unused imports, `source.organizeImports`), `foldingRange`, and `semanticTokens/full`.
- [x] Benchmark latency on medium-to-large JS repositories; introduce `salsa` memoization if profiling shows cross-file invalidation bottlenecks. *(Completed in [`docs/BENCHMARKS.md`](./BENCHMARKS.md): profiled on 500-file synthetic + Three.js `src/` & `examples/`, optimized dot-completion 84x and go-to-definition 266x, and deferred `salsa` in favor of our Flow-style summary fingerprint cache.)*

---

## Phase 7: Pragmatic `.d.ts` Ingestion & Dynamic-First JSDoc

Goal: Bridge real-world Web/DOM APIs, `node_modules` packages, CDN scripts, and opaque runtime boundaries without surrendering `jscheck`'s dynamic-first polymorphism.

- [x] Pragmatic `.d.ts` lowering into `ModuleSummary` (primitives, interfaces with `extends` & declaration merging, classes, generic `TypeScheme`s, merged overloads, namespaces, enums, cycle-safe recursive types, graceful `Dynamic` fallback for conditional/mapped/`infer` types).
- [x] Built-in browser Web/DOM library (`libs/dom.d.ts`, cached via `OnceLock`), workspace `package.json` `"types"`/`@types/*` resolution, and ambient workspace `.d.ts` globals for HTML `<script>` CDN libraries.
- [x] JSDoc Markdown prose surfaced in LSP hover and completion (local, cross-file JS/ESM, HTML `<script>`, and `.d.ts`).
- [x] Dynamic-first JSDoc boundary hints (`@type`, `@typedef`, `@property`, `@param`, `@returns`, and parenthesized casts) refining `Dynamic`/`Unknown`/`null`/empty/DOM boundaries while preserving call-site polymorphism and emitting zero false positives on stale comments.

---

## Post-Phase-7 Polish Backlog (Real-World Corpus Findings)

Items discovered during full-repo benchmarking against Three.js (`src/` + `examples/`):

- [x] **ES5 `.prototype` methods:** Model `Fn.prototype.method = function () { ... }` assignments on constructor functions (e.g. `new TWEEN.Tween(...).to(...)`).
- [x] **Nested & branch-scoped object literal strong updates:** Extend local strong updates beyond top-level `obj.prop = val` to handle nested paths (`data.data.attributes[k] = ...`) and conditional property initialization (`if (...) { object.children = []; object.children.push(...); }`).
- [x] **Branch-assigned default narrowing:** Track non-null refinement across `if (!end) end = start;` default-initialization patterns.
- [x] **Deferred conditional branch pruning & composable guards:** Automatic annotation-free conditional return types via `ConditionalFlow` and composable `GuardKind::Prop`, covering `if`/`else`, early returns, ternaries, `switch`, `??`, `||`, `&&`, optional chaining `?.`, `instanceof`, `LiteralBool` Result discriminants, stored `typeof` temps, and auto-inferred predicate functions.
- [x] **Class `set prop(val)` accessors & dynamic prototype extensions (`Cls.prototype[name] = ...`):** Model JS setters as writable property accessors (not callable `Func` fields) and mark classes/constructors with dynamic computed prototype writes or `Proxy` wrappers as `open: true` (e.g. Three.js `Texture.needsUpdate`, TSL `Node.prototype[name]`).
- [x] **Class `this.constructor` cloning & `Object.prototype` methods:** Resolve `instance.constructor` polymorphically to the class's constructor `TypeScheme` (making `clone() { return new this.constructor(...); }` return the exact class/subclass type across files like Three.js `Vector3` and `PolyhedronGeometry`) and model inherited `Object.prototype` methods (`toString`, `hasOwnProperty`, `valueOf`, etc.).
- [ ] **Cross-method & post-init class/closure field tracking:** Re-check `this._field` and external field writes across class methods and callbacks at finish time (eliminating false `null` errors on post-init callbacks like `BackgroundBlurNode`, `WebXRManager`, and circular linked lists like `earcut.js`).
- [ ] **Concrete-`lhs` fast path in `??`, `||`, `&&`:** Skip deferred `GuardFilter`/`ConditionalFlow` allocation when `lhs` is already a concrete non-variable type to keep full-repo cold checks fast.
- [ ] **Per-export fingerprints & lazy early-cutoff invalidation:** Reduce transitive re-checks on hub-module signature edits (e.g. adding an unused export to `Vector3.js`) without eagerly evicting unchanged intermediate summaries (or adopt `salsa` if monorepo scale warrants it).
- [ ] **Automated performance regression gates:** Encode deterministic work-count assertions (`analysis_runs`, `invalidated == 1`) into `cargo test` and add a `--check` latency-budget mode to `bench_workspace` for CI.
