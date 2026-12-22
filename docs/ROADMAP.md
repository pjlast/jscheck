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
- [x] **Cross-method & post-init class/closure field tracking:** Re-check `this._field` and external field writes across class methods and callbacks at finish time (eliminating false `null` errors on post-init callbacks like `BackgroundBlurNode`, `WebXRManager`, and circular linked lists like `earcut.js`).
- [x] **Concrete-`lhs` fast path in `??`, `||`, `&&`:** Skip deferred `GuardFilter`/`ConditionalFlow` allocation when `lhs` is already a concrete non-variable type to keep full-repo cold checks fast.
- [x] **Per-export fingerprints & lazy early-cutoff invalidation:** Reduce transitive re-checks on hub-module signature edits (e.g. adding an unused export to `Vector3.js`) without eagerly evicting unchanged intermediate summaries (or adopt `salsa` if monorepo scale warrants it).
- [x] **Automated performance regression gates:** Encode deterministic work-count assertions (`analysis_runs`, `invalidated == 1`) into `cargo test` and add a `--check` latency-budget mode to `bench_workspace` for CI.

---

## Three.js Remaining False-Positive Diagnostics (verified 2026-12-22)

Baseline: `cargo build --release` + `./target/release/jscheck check --format json /tmp/three.js`
(this checkout ships only `src/`, 766 `.js` files) reports **exactly 8 errors, in 6 files**.
All 8 were audited against the Three.js source on 2026-12-22 and are **false positives** —
none is a guaranteed runtime crash, and all 8 were present identically before the
default-parameter fix (`5fd8b8e`) and the array-push budget fix (`e58c15d`). Every one
violates Success Typing (§1.4) as currently implemented: the analyzer proves a value is
`undefined` where a guard, flag, or modeling gap makes that unprovable. Fixes must not use
`Any` (§1.3) or weaken diagnostics; each fix needs an inline regression test proving the
crisp type is kept (e.g. a provably-`undefined` read *does* still error) plus a re-run of
the release three.js check expecting the count to drop by the targeted amount. Note the
reported spans usually point at the **call/construction site** (e.g. a `super(...)` or
`new ...()`), not the failing read — the read is inside the callee, and most diagnostics
carry no blame labels yet.

- [ ] **`hasTangents` predicate guard not applied to `this.settings` reads**
  - Diagnostics: `src/animation/AnimationClip.js:193` ×2 — `cannot read property
    `inTangents` / `outTangents` of `undefined``.
  - Three.js evidence: `AnimationClip.CreateFromMorphTargetSequence` calls
    `new NumberKeyframeTrack(…).scale(1.0 / fps)`. `KeyframeTrack.scale()` (`src/animation/
    KeyframeTrack.js:341-342`) reads `this.settings.inTangents` / `.outTangents` only inside
    `if (AnimationUtils.hasTangents(this.settings))`, and `hasTangents` (`src/animation/
    AnimationUtils.js:34`) requires `settings !== undefined && settings.inTangents !==
    undefined && settings.outTangents !== undefined`. `NumberKeyframeTrack`'s constructor
    never sets `this.settings`, so the guard is false and the reads never execute. The same
    guarded pattern recurs in `shift()` (lines 310-311), `toJSON()` (lines 98-105), and
    `clone()` (lines 621-625) — fixing the mechanism should clear all of them.
  - Likely root cause: auto-inferred predicate functions exist
    (`crates/jscheck-infer/src/narrow.rs:324` `extract_function_predicate`,
    `fn_predicates` in `infer/mod.rs:283`), and call-site mapping is at `narrow.rs:293-302`.
    First verify whether `hasTangents` is recorded at all (its body is an `&&` of three
    `!== undefined` prop-path checks on one param — `extract_branch_guard`'s `And` combining
    at `narrow.rs:160-161` should handle that), then whether the call-site mapping drops
    `this.`-rooted arguments: `extract_expr_path` at `narrow.rs:300` is keyed on a
    `SymbolId`, and `this.settings` has no binding symbol. If so, extend the mapping to
    `this`-rooted paths (cf. `extract_this_prop_guards`, `narrow.rs:458`) and/or prune via
    `this` field state at `infer/mod.rs:351` (`apply_this_prop_guards`).
  - Acceptance: `CreateFromMorphTargetSequence` reports zero diagnostics; a synthetic
    `if (hasTangents(t)) { t.inTangents }` on an opaque `t` infers cleanly, while
    `undeclared.settings.inTangents` on a provably-`undefined` base still errors.

- [ ] **`"prop" in obj` guard not pruned for concrete closed objects**
  - Diagnostic: `src/textures/VideoFrameTexture.js:32` — `cannot call value of type
    `undefined`` at `super( {}, … )`.
  - Three.js evidence: `VideoFrameTexture` passes a literal `{}` as the video; the parent
    `VideoTexture` constructor (`src/textures/VideoTexture.js:77-79`) calls
    `video.requestVideoFrameCallback(…)` only inside
    `if ( 'requestVideoFrameCallback' in video )`. The `in` guard is precisely what makes
    the call safe for a plain object.
  - Likely root cause: `GuardKind::HasProp` exists and is extracted at `narrow.rs:261-264`
    and evaluated at `crates/jscheck-types/src/solver.rs:1677`. The failure is in the
    `super(...)` instantiation path (`infer/expr.rs:1149` `infer_super_call`): the parent
    constructor is instantiated with a concrete closed `{}` and the `in`-guard branch is
    not pruned before the call-site diagnostic check runs. Verify whether `ConditionalFlow` /
    `GuardFilter` filtering is skipped for constructor bodies or for `super` calls, and
    whether `HasProp` on a closed object evaluates to `AlwaysFalse` (it should — see the
    `open` / field-lookup branch at `solver.rs:1677-1694`).
  - Acceptance: `VideoFrameTexture.js` reports zero diagnostics; a synthetic
    `if ('cb' in {}) { {}.cb() }` is still an error (guard is `AlwaysFalse` — dead code,
    provable), while `if ('cb' in opaque) { opaque.cb() }` stays clean.

- [ ] **Derived-variable guard pruning: `nPlanes` from `planes !== null`**
  - Diagnostic: `src/renderers/webgl/WebGLClipping.js:43` — `cannot read property
    `matrixWorldInverse` of `undefined`` at `projectPlanes( null )` in `beginShadows`.
  - Three.js evidence: `projectPlanes` (`src/renderers/webgl/WebGLClipping.js:126-145`)
    computes `nPlanes = planes !== null ? planes.length : 0` and reads
    `camera.matrixWorldInverse` only inside `if ( nPlanes !== 0 )`. With `planes === null`,
    `nPlanes` is provably `0` and the read is unreachable. The call passes `camera ===
    undefined` explicitly, so this is a dataflow-through-a-local problem, not a
    `camera` type problem.
  - Likely root cause: branch pruning handles direct guards on scrutinees but not guards on
    a *derived* local (`const nPlanes = planes !== null ? …`) whose value is fully determined
    by a preceding guard. Investigate `ConditionalFlow` / `GuardKind` evaluation for
    ternary-derived locals and whether `nPlanes` gets a concrete lower bound (`0`) that
    `eval_guard_on_leaf` (`solver.rs:1544`) could use. A narrower alternative: teach the
    diagnostic check to re-evaluate the enclosing `if` when the scrutinee is a local with a
    single concrete lower bound.
  - Acceptance: `WebGLClipping.js` reports zero diagnostics; `const n = x !== null ?
    x.length : 0; if (n !== 0) { x.foo }` on opaque `x` stays clean, while
    `if (n !== 0) { undefined.foo }` still errors.

- [x] **Boolean-flag narrowing: `isMatrix2/3/4` implies `elements`** — Fixed: the root cause was not flag semantics but guard plumbing. `apply_fallback_guard_filter` was skipped whenever `apply_narrow_facts` had already rebound the scrutinee (dropping disjunctive guards), and multi-symbol `&&` conditions got no fallback filter at all. Now the full guard is applied when fact-narrowing left a lazy `Var`, and `apply_conjunct_guard_filters` applies per-conjunct filters on the then-branch when no whole-condition guard exists. Follow-up: branch guards generalized to conjunctions over several scrutinees (`ConditionalFlowMulti`), so multi-symbol `&&` conditions with extractable conjuncts now prune return types too. Remaining precision gap: `generateConst`'s `typeLength >= 4` conjunct still merges (`null | number[]`) because numbers have no literal refinement, so numeric comparisons are not yet guard-evaluable. Regression test: `disjunctive_flag_guard_filters_concrete_leaves_in_then_branch`.
  - Diagnostic: `src/nodes/core/NodeBuilder.js:1702` — `cannot read property `map` of
    `undefined`` at `value.elements.map(…)` (blame label: "value of type `undefined`
    originated here" on `value.elements`).
  - Three.js evidence: `generateConstant` reaches the read only when
    `typeLength >= 4 && value && ( value.isMatrix2 || value.isMatrix3 || value.isMatrix4 )`.
    In Three.js, `isMatrix2/3/4` are brand flags set only on `Matrix2/3/4` instances, which
    all have an `elements` array. The analyzer does not narrow an opaque parameter from
    truthy boolean-flag property checks.
  - Likely root cause: `GuardKind::Prop` with a `Truthy`/`Falsy` inner guard exists
    (`solver.rs:140-146`, `narrow.rs:171-174`), but truthiness of `value.isMatrix2` does
    not refine `value` to a shape carrying `elements`. This is a *brand/flag* heuristic, not
    general narrowing: only adopt it if the flag name is a known instance brand in the
    analyzed code (e.g. `isX` properties observed on concrete class instances) — do not
    invent `elements` for arbitrary truthy flags. Safer alternative: when the scrutinee is
    an unconstrained parameter variable and the read is guarded by *any* truthy check on
    one of its properties, widen the base to `Dynamic`/`Unknown` rather than proving it
    `undefined` (Success Typing: unprovable ≠ guaranteed crash).
  - Acceptance: `NodeBuilder.js` reports zero diagnostics; `if (v.isMatrix4) { v.elements }`
    on an opaque `v` is clean, while `v.elements` on a provably-plain `{}` still errors.

- [ ] **`addMethodChaining` prototype extensions not modeled**
  - Diagnostic: `src/nodes/utils/EventNode.js:137` — `cannot call value of type `undefined``
    at `new EventNode( type, callback ).toStack()`.
  - Three.js evidence: `toStack` is not a `Node` class method; it is registered in
    `src/nodes/tsl/TSLCore.js:1403-1427` via `addMethodChaining( 'toStack', Stack )`, which
    installs it on the `Node` prototype (used by `EventNode`, `DebugNode`, `Discard`,
    `LoopNode`, `BarrierNode`, …). ES5 `Fn.prototype.method = …` attachments *are* modeled
    (`infer/mod.rs:313`, `infer/expr.rs:1786`), but `addMethodChaining` calls are not.
  - Likely root cause: no AST-level detection of `addMethodChaining( 'name', fn )` calls
    analogous to the `Fn.prototype.method = …` / `Object.assign(Fn.prototype, …)` detection
    in `infer/expr.rs:389` and `infer/expr.rs:1786`. The helper itself is defined in
    `TSLCore.js` — check whether it writes `Node.prototype[name] = fn` (then the existing
    computed-prototype-write handling at `ROADMAP` "Class `set prop(val)` accessors …
    dynamic prototype extensions" may already cover the *write* but not the call form).
  - Acceptance: `EventNode.js` reports zero diagnostics; `new EventNode(…).toStack()`
    infers the `Stack` return type; a call to a genuinely absent method on a closed
    instance still errors.

- [ ] **Nested-function `this` is not the enclosing instance**
  - Diagnostics: `src/renderers/WebGLRenderer.js:483` ×2 — `cannot read property `type` /
    `enabled` of `undefined`` at `new WebGLShadowMap( _this, objects, capabilities )`.
  - Three.js evidence: inside `WebGLShadowMap` (`src/renderers/webgl/WebGLShadowMap.js`),
    `this.render = function ( … ) { if ( scope.enabled === false ) return; … if ( this.type
    === … ) … }` reads `this.type` / `scope.enabled` where `scope = this` is the
    constructor instance and `this.type` / `this.enabled` are set in the constructor
    (lines 84-90). At runtime `render` is invoked as a method, so `this` *is* the instance.
    The analyzer instead models a nested non-arrow function's hidden `this` parameter as
    `undefined` (the detached-call model), so both reads prove `undefined`.
  - Likely root cause: `this_stack` handling in `infer/expr.rs:264,299` pushes a fresh
    `this` type for each function body; nested function expressions do not inherit the
    enclosing constructor's `this`. The fix is subtle: a nested function *may* be detached
    and called unbound (where `undefined` is correct — see the `models_this_binding_for_
    methods_arrows_call_and_detached_functions` test), so blanket inheritance would reintroduce
    false negatives. Options to evaluate: (a) only treat the nested function as bound when
    it is assigned directly to a property of the enclosing `this` (`this.render = function …`)
    and keep the detached model otherwise; (b) track `scope = this` aliases and propagate
    `scope.enabled` reads through the alias instead of `this`. Note the `Cross-method &
    post-init class/closure field tracking` entry above already re-checks `this._field`
    reads across callbacks — check whether that machinery can be reused here before adding
    a parallel path.
  - Acceptance: `WebGLRenderer.js` reports zero diagnostics; a genuinely detached nested
    function (`const f = obj.method; f()` where `method` reads `this.x`) still errors, and
    the existing `this`-binding tests keep passing.

## Literal Types (design scoped, not implemented)

- [ ] **Numeric literal refinement (`LiteralNum`) + numeric guards** — Design in
  [`docs/LITERAL_TYPES.md`](LITERAL_TYPES.md). `dependsOnString('option2')` should infer
  `{ num: 4 }` (currently `{ num: number }`; string-guard pruning already works), and
  `generateConst(4, …)` should prune to `number[]` via a decidable `>= 4` guard once
  numeric literals and `NumberCmp`/`EqualsNum` guards exist. Phased: core `LiteralNum`,
  `EqualsNum`, `NumberCmp`, arithmetic folding, then display-widening policy + `.d.ts`.
  Strict-only equality extraction is mandatory (`true == 1` coercion).
