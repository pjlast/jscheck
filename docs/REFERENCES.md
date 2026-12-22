# Research References & Attribution

This project stands on decades of programming language theory, static analysis, and compiler engineering research. Whenever we implement an algorithm, type system rule, or data structure derived from prior work, we record its attribution here and reference it in the corresponding module doc comments.

---

## 1. Type Systems & Type Inference

### Hindley–Milner Type System & Let-Polymorphism
- **Origin:** J. Roger Hindley (1969), Robin Milner (1978), Luis Damas & Robin Milner (*Principal type-schemes for functional programs*, POPL 1982).
- **Links:**
  - Wikipedia: <https://en.wikipedia.org/wiki/Hindley%E2%80%93Milner_type_system>
  - Damas & Milner (POPL 1982): <https://doi.org/10.1145/582153.582176>
- **How we use it:** Generalization levels, let-polymorphism, and instantiating polymorphic function schemes at call sites so `function wrap(x) { return [x]; }` infers `<T>(x: T) => T[]` without annotations.

### Value Restriction for Imperative Polymorphism
- **Origin:** Andrew K. Wright (*Simple Imperative Polymorphism*, LISP and Symbolic Computation 1995).
- **Links:**
  - Paper DOI: <https://doi.org/10.1007/BF01018828>
  - Wikipedia: <https://en.wikipedia.org/wiki/Value_restriction>
- **How we use it:** Only function expressions, arrow functions, function declarations, and combinator call results are let-generalized into polymorphic `TypeScheme`s. Mutable object and array allocations (`{}`, `[]`) remain monomorphic at their declaration level so strong/weak updates mutate the true cell rather than cloning fresh copies per reference.

### Algebraic Subtyping (`MLsub`)
- **Origin:** Stephen Dolan (PhD Thesis, University of Cambridge, 2017) and Stephen Dolan & Alan Mycroft (*Polymorphism, Subtyping, and Type Inference in MLsub*, POPL 2017).
- **Links:**
  - POPL 2017 paper: <https://doi.org/10.1145/3009837.3009882>
  - PhD Thesis: <https://www.cl.cam.ac.uk/~sd601/thesis.pdf>
- **How we use it:** Polar types (positive producer bounds vs. negative consumer bounds), distributive unions/intersections, and principal type inference with structural subtyping.

### Simple-sub
- **Origin:** Lionel Parreaux (*The Simple Essence of Algebraic Subtyping: Principal Type Inference with Subtyping Made Easy*, ICFP 2020).
- **Links:**
  - ICFP 2020 paper: <https://doi.org/10.1145/3409006>
  - Reference implementation: <https://github.com/LPTK/simple-sub>
  - Companion blog post: <https://lptk.github.io/programming/2020/03/26/demystifying-mlsub.html>
- **How we use it:** The core `constrain(lhs, rhs)` polar subtyping solver, level-based polymorphic extrusion/generalization, and polar type coalescing/simplification pass in `jscheck-types`.

### Literal & Refinement Types
- **Origin:** Literal types in TypeScript (Microsoft; literal-type support landed in TypeScript 1.8/2.x for string/number/boolean literals); refinement types generally (Patrick Cousot & Radhia Cousot, *Refinement types for ML*, ICFP 1997).
- **Links:**
  - TypeScript handbook (literal types): <https://www.typescriptlang.org/docs/handbook/literal-types.html>
  - Cousot & Cousot (ICFP 1997): <https://doi.org/10.1145/263407.263408>
- **How we use it:** `LiteralStr` / `LiteralBool` / `LiteralNum` (stored as `f64::to_bits()` so the arena enum keeps `Eq`/`Hash`) are value refinements of their primitive types: a literal is a subtype of `Prim`, equal literals are compatible, and a generic `Prim` is never a subtype of a specific literal. Numeric literals are preserved in user-facing display (unlike string/boolean literals, which widen at display time) so `dependsOnString('option2')` infers `{ num: 4 }`; see `docs/LITERAL_TYPES.md`. The `NumberCmp` / `EqualsNum` guard kinds and strict-only (`===`) extraction for numeric equality are JavaScript-specific extensions — loose `==` coerces (`true == 1`, `"1" == 1`), so numeric equality guards must never be extracted from `==` — documented under §5 when implemented.

### Equirecursive Types & Coinductive Subtyping
- **Origin:** Roberto M. Amadio & Luca Cardelli (*Subtyping Recursive Types*, TOPLAS 1993); Benjamin C. Pierce (*Types and Programming Languages*, Chapters 20–21).
- **Links:**
  - Amadio & Cardelli (TOPLAS 1993): <https://doi.org/10.1145/155183.155231>
  - Wikipedia (Recursive data type / Coinduction): <https://en.wikipedia.org/wiki/Coinduction>
- **How we use it:** Coinductive `(TypeId, TypeId)` cycle caches during subtyping checks and recursive `μT` widening so self-referential functions and cyclic object graphs always terminate.

---

## 2. Dynamic Language Analysis & Diagnostics

### Success Typing (Erlang Dialyzer)
- **Origin:** Tobias Lindahl & Konstantinos Sagonas (*Practical Type Inference Based on Success Typings*, PPDP 2006).
- **Links:**
  - PPDP 2006 paper: <https://doi.org/10.1145/1140335.1140356>
  - Erlang Dialyzer documentation: <https://www.erlang.org/doc/apps/dialyzer/dialyzer.html>
- **How we use it:** Our core diagnostic philosophy—only emit hard errors when a runtime failure is provably guaranteed, never rejecting valid dynamic JavaScript idioms with false positives.

### Soft Typing
- **Origin:** Robert Cartwright & Mike Fagan (*Soft Typing*, PLDI 1991); Andrew K. Wright & Robert Cartwright (*A Practical Soft Type System for Scheme*, TOPLAS 1997).
- **Links:**
  - PLDI 1991 paper: <https://doi.org/10.1145/113445.113469>
  - TOPLAS 1997 paper: <https://doi.org/10.1145/239912.239917>
  - Wikipedia: <https://en.wikipedia.org/wiki/Soft_typing>
- **How we use it:** Inferring rich static types for unannotated dynamic code without imposing static-language restrictions on what programs are allowed to run.

### Abstract Interpretation & Widening
- **Origin:** Patrick Cousot & Radhia Cousot (*Abstract Interpretation: A Unified Lattice Model for Static Analysis of Programs by Construction or Approximation of Fixpoints*, POPL 1977).
- **Links:**
  - POPL 1977 paper: <https://doi.org/10.1145/512950.512973>
  - Wikipedia: <https://en.wikipedia.org/wiki/Abstract_interpretation>
- **How we use it:** Fixed-point iteration over loops/CFGs and widening operators to ensure finite convergence on unbounded recursive structures.

### Control-Flow Analysis (k-CFA)
- **Origin:** Olin Shivers (*Control-Flow Analysis of Higher-Order Languages*, PhD Thesis, Carnegie Mellon University, 1991).
- **Links:**
  - Wikipedia: <https://en.wikipedia.org/wiki/Control-flow_analysis>
- **How we use it:** Context-sensitive call-site specialization budgets (bounding specialization depth before widening to unions) so higher-order functions stay precise without exponential blowup.

---

## 3. JavaScript & Dynamic Language Prior Art

### TAJS (Type Analyzer for JavaScript)
- **Origin:** Simon Holm Jensen, Anders Møller, & Peter Thiemann (*Type Analysis for JavaScript*, SAS 2009, Aarhus University).
- **Links:**
  - SAS 2009 paper: <https://doi.org/10.1007/978-3-642-03237-0_17>
  - Project homepage: <https://www.brics.dk/TAJS/>
- **How we use it:** Modeling JavaScript-specific runtime semantics (coercions, `this` binding, prototype chains, property initialization, and weak vs. strong updates).

### Tern.js
- **Origin:** Marijn Haverbeke.
- **Links:**
  - Project homepage: <https://ternjs.net/>
  - Repository: <https://github.com/ternjs/tern>
- **How we use it:** Inspiration for editor-first constraint-propagation inference on unannotated JavaScript and inferring object shapes from usage sites.

### Julia Type Inference
- **Origin:** Jeff Bezanson, Alan Edelman, Stefan Karpinski, & Viral B. Shah (*Julia: A Fresh Approach to Numerical Computing*, SIAM Review 2017).
- **Links:**
  - SIAM Review paper: <https://doi.org/10.1137/141000671>
  - Julia devdocs (Inference): <https://docs.julialang.org/en/v1/devdocs/inference/>
- **How we use it:** Call-site-driven type specialization for dynamic polymorphic operators (e.g., `add(1, 2) -> number` vs. `add("a", "b") -> string`).

### Meta Flow ("Types-First" Architecture)
- **Origin:** Flow Team at Meta (2020).
- **Links:**
  - Architecture post: <https://medium.com/flow-type/types-first-a-scalable-new-architecture-for-flow-3d8c7ba1d4eb>
- **How we use it:** Architectural lesson on avoiding whole-program IDE stalls by isolating cross-file invalidation behind compact per-module export summaries.

---

## 4. Compiler & Tooling Foundations

### Static Single Assignment (SSA) & Control-Flow Graphs
- **Origin:** Ron Cytron, Jeanne Ferrante, Barry K. Rosen, Mark N. Wegman, & F. Kenneth Zadeck (*Efficiently Computing Static Single Assignment Form and the Control Dependence Graph*, TOPLAS 1991).
- **Links:**
  - TOPLAS 1991 paper: <https://doi.org/10.1145/115372.115320>
  - Wikipedia: <https://en.wikipedia.org/wiki/Static_single-assignment_form>
- **How we use it:** Intra-procedural CFG lowering with versioned local bindings for control-flow narrowing (`typeof`, null checks, `in`) and sequential local mutations.

### Arena / Index-Based Compiler IRs & Oxc
- **Origin:** Modern Rust compiler architecture (`rustc`, `rust-analyzer`, `Oxc`).
- **Links:**
  - Oxc (Oxidation Compiler): <https://oxc.rs/>
  - rustc dev guide: <https://rustc-dev-guide.rust-lang.org/>
- **How we use it:** `oxc_parser`, `oxc_semantic`, and `oxc_resolver` for spec-compliant JS parsing/resolution, paired with flat `Copy`-ID arenas (`TypeId(u32)`, `VarId(u32)`) for cyclic type graphs.

---

## 5. Project-Specific / Novel Extensions

*(Document any new algorithms, heuristics, or JavaScript-specific extensions invented in this repository as they are developed, explaining why existing prior art was insufficient and how our extension works.)*

### Opaque-Boundary Default Initializers
- **Why needed:** Hindley–Milner-style default-parameter lowering would add the default value's type to the parameter's lower bounds whenever the incoming argument might be `undefined`. In dynamic JavaScript, an unconstrained argument (`unknown` from an unresolved member/call) or an explicit `Dynamic` boundary already represents "any runtime value, including `undefined`"; contributing the default as a concrete lower bound invents a provable nullish flow and causes Success-Typing violations downstream. Symmetrically, admitting the default for *any* concrete argument was wrong: JS defaults apply only when the value `=== undefined`, so `withDefault("hi")` must be `string`, not `number | string` — exactly as `if (x === undefined) { x = 0; } return x;` infers.
- **How it works:** `jscheck-infer::infer::pattern` registers a `DeferredConstraint::DefaultParam` alongside the existing `NotUndefined` guard filter. The constraint is cloned on polymorphic instantiation/grafting and fires per call site: `Solver::has_undefined_lower_bound` admits the default only when a concrete `undefined` leaf is observable among the argument's lower bounds (explicit `undefined`, a missing argument — which function subtyping supplies as `undefined` — or a union containing `undefined`). Provably non-`undefined` arguments (`"hi"`, `null`) never trigger it. Arguments that remain `Unknown`, `Dynamic`, `Error`, or unconstrained inference variables keep their open type unchanged, avoiding invented nullish flows; the constraint re-fires as later lower bounds arrive, so a later `undefined` leaf still triggers it. Explicit `undefined` is still filtered and replaced by the default type.

### Truncation-Aware Leaf Collection

If the first 64 possible values are truthy, a 65th value of `0` can still change the branch taken. Treating the first 64 as exhaustive caused false errors. The solver uses iterative walks with visited sets and selects the stopping rule by operation:

- **Branch decisions:** `collect_leaves` reports truncation upon finding a 65th distinct leaf. Repeated visits and `Never` do not count. Incomplete observations keep both branches possible; property guards return `Either`.
- **Computed results:** `Add`, `GetProp` and `CorrelatedCall` retain observed results and add `Dynamic` on truncation. `widen_out_for_truncation` carries this uncertainty through existing variable upper bounds so callers of a wrapper function also see it.
- **Value forwarding and effects:** `GuardFilter` forwards every passing value with its origin. Field watchers, weak writes and array pushes visit all reachable targets. A partial traversal here could leave a stale type on an alias.
- **Default parameters:** `has_undefined_lower_bound` stops at the first concrete `undefined` or after exhausting the reachable graph. Opaque inputs alone never trigger the default.

### Deferred-Budget Fallback for Weak Property Writes & Array Pushes
- **Why needed:** Grafting cross-file export summaries can clone enough deferred constraints to exhaust `MAX_DEFERRED_CONSTRAINTS`. Silently dropping a later `o.prop = value` leaves an old concrete field value (for example `null`) in place, which can turn a runtime-widened boundary into a provable nullish/primitive value and produce a false hard error. The same hazard applies to `arr.push(elem)`: dropping it leaves the element cell provably `number` even after a `string` was pushed.
- **How it works:** When the deferred queue is full, `jscheck-types::Solver::apply_write_prop_now` / `apply_array_push_now` apply the mutation immediately to every concrete object field / array element cell currently reachable, using the exhaustive, cycle-safe `collect_all_concrete_leaves` traversal (no leaf cap, so targets beyond the proof cap are still widened; registration exhaustion itself remains a separate concern). The mutation is therefore still widened at the point it is seen, preserving Success Typing even when no later deferred firing is possible. Neither fallback allocates a deferred entry, so termination/memory bounds stay intact.

### Deferred Polar Operator & Conditional Branch Constraints (`Add`, `GetProp`, `WriteProp`, `ArrayPush`, `GuardFilter`, `ConditionalFlow`, Correlated Union Dispatch)
- **Why needed:** Classic Simple-sub (Parreaux, ICFP 2020) solves purely structural subtyping constraints (`lhs <: rhs`), whereas JavaScript's `+` operator, dynamic `obj[key]` / `handlers[msg.kind](msg.val)` dispatch, in-place mutations across aliases (`o.x = v`, `arr.push(v)`), and runtime type/property guards inside polymorphic functions (`function maybeReturn(o) { if (o.doSomething) return o.doSomething(); else return null; }`) depend on concrete types arriving at each call site.
- **How it works:** We attach lightweight `DeferredConstraint` nodes (`Add`, `GetProp`, `CorrelatedCall`, `WriteProp`, `ArrayPush`, `DefaultParam`, `GuardFilter`, `ConditionalFlow`) to `VarId`s in `jscheck-types::Solver`. When a polymorphic scheme is instantiated at a call site (or grafted across files into a `ModuleSummary`), deferred constraints referencing generalized variables are cloned transitively alongside those variables and fire lazily as concrete lower bounds arrive. `GuardFilter` routes only runtime-feasible variants into guarded branches, while `ConditionalFlow` evaluates composable single-scrutinee guard predicates (`Prop` paths of arbitrary depth, `typeof`, `!= null`, `"prop" in o`, `Array.isArray`, `instanceof`, string/boolean literal discriminants, stored `const t = typeof ...` temps, auto-inferred type-guard predicate functions, and compound `&&`/`||`/`!`) in Kleene 3-valued logic (`AlwaysTrue` / `AlwaysFalse` / `Either`), pruning provably dead branch flows across `if`/`else`, early returns, ternaries, `switch`, `??`, `||`, `&&`, and optional chaining `?.`—yielding automatic, annotation-free conditional return types (`maybeReturn({ doSomething: () => 10 })` → `number`, `maybeReturn({})` → `null`) without re-evaluating function bodies. Each lower-bound edge also preserves its source provenance `Span` so diagnostics report both where an incompatible value originated and where it was consumed.

### Pragmatic `.d.ts` Boundary Lowering into Simple-sub Summaries
- **Why needed:** Browser Web/DOM APIs, Node built-ins, compiled `node_modules` packages, and CDN `<script>` libraries already ship TypeScript `.d.ts` declarations, while full TypeScript type-level computation (conditional types, mapped types, `infer`) is Turing-complete and orthogonal to `jscheck`'s dynamic-first Simple-sub solver.
- **How it works:** `jscheck-infer::dts` parses `.d.ts` files with `oxc_parser` (`SourceType::d_ts()`) and lowers the practical declaration subset (primitives, interfaces with inheritance & declaration merging, classes, generic `TypeScheme`s, merged function overloads, namespaces, enums, and utility types) directly into a compacted `ModuleSummary` with cycle-safe recursive interface placeholders (`VarId`) and bounded expansion depth. Exotic type-level constructs degrade cleanly to `Dynamic`, preserving Success Typing with zero false positives.

### Dynamic-First JSDoc Boundary Hints (`@type`, `@typedef`, `@param`, `@returns`)
- **Why needed:** Real-world JavaScript contains opaque runtime boundaries (`JSON.parse`, `fetch().json()`, `document.getElementById`, empty `[]`/`null`-initialized `let`) that no static inferencer can deduce, while simultaneously containing stale or overly vague JSDoc (`@param {*}`, `@param {Object}`) that would destroy polymorphism or emit false positives if enforced rigidly like TypeScript.
- **How it works:** `jscheck-infer::jsdoc` parses JSDoc tags and lowers `{TypeExpr}` payloads via `dts::lower_ts_type_str`. Vague types (`*`, `any`, `unknown`, `Object`, `Function`) are ignored. `@type` and `@returns` refine *only* opaque/unrefined boundaries (`Dynamic`, `Unknown`, `null`/`undefined`, empty arrays/objects, open DOM base elements), leaving concrete inferred values untouched. `@param` hints attach as open Simple-sub upper bounds on parameter variables—enabling rich hover & dot-completion on uncalled functions while keeping call-site polymorphism intact and emitting zero false-positive errors on stale comments.
