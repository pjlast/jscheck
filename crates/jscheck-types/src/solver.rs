//! Polar algebraic subtyping constraint solver.
//!
//! # Attribution
//! - Polar subtyping, level-based extrusion, and let-polymorphic instantiation are based on
//!   **Simple-sub** by Lionel Parreaux (*The Simple Essence of Algebraic Subtyping*, ICFP 2020)
//!   and **MLsub** by Stephen Dolan & Alan Mycroft (POPL 2017).
//! - Coinductive cycle caching for recursive/self-referential types follows Amadio & Cardelli
//!   (*Subtyping Recursive Types*, TOPLAS 1993).
//! - Conflict recording follows the **Success Typing** philosophy (Lindahl & Sagonas, PPDP 2006).
//! - The deferred-budget fallback for weak property writes is a project-specific extension
//!   documented in `docs/REFERENCES.md` under "Deferred-Budget Fallback for Weak Property Writes".
//! - Truncation-aware bounded leaf collection (explicit `truncated` reporting,
//!   separate `undefined` existence query) is a project-specific extension
//!   documented in `docs/REFERENCES.md` under "Truncation-Aware Leaf Collection".
//!
//! See `docs/REFERENCES.md` for full citations and links.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::{ClassId, Span, TypeArena, TypeData, TypeId, TypeScheme, VarId};

/// Mapping state used when grafting a reachable type/constraint subgraph from one [`Solver`]
/// into another (for compact cross-module export summaries and importing summaries).
#[derive(Default, Debug)]
pub struct GraftMap {
    types: HashMap<TypeId, TypeId>,
    vars: HashMap<VarId, VarId>,
    var_tys: HashMap<VarId, TypeId>,
    classes: HashMap<ClassId, ClassId>,
    pending_class_ctors: Vec<(ClassId, ClassId)>,
    pending_deferred: Vec<usize>,
    deferred_copied: HashSet<usize>,
}

impl GraftMap {
    pub fn new() -> Self {
        Self::default()
    }
}

/// Polarity of a type position (positive = producer/output, negative = consumer/input).
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub enum Polarity {
    Positive,
    Negative,
}

impl Polarity {
    pub const fn flip(self) -> Self {
        match self {
            Self::Positive => Self::Negative,
            Self::Negative => Self::Positive,
        }
    }
}

/// A provable subtyping conflict recorded during constraint solving.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct TypeConflict {
    pub lhs: TypeId,
    pub rhs: TypeId,
    /// Primary span where the incompatible value was consumed (e.g. call site or property read).
    pub span: Span,
    /// Optional secondary provenance span where the incompatible value originated.
    pub origin_span: Option<Span>,
    /// Optional type variable cell from which `lhs` was propagated into `rhs`
    /// (used to re-check late-arriving writes on closure-captured mutable cells).
    pub source_var: Option<VarId>,
    pub reason: ConflictReason,
}

/// Specific category of a subtyping conflict for clear diagnostics.
#[derive(Clone, Eq, PartialEq, Debug)]
pub enum ConflictReason {
    /// Attempted to call a value that is provably not a function.
    NotCallable,
    /// Attempted to access a property on a primitive that cannot host it (e.g. `null`/`undefined`).
    InvalidPropertyAccess { property: String },
    /// General incompatible flow (`lhs` cannot flow into `rhs`).
    IncompatibleTypes,
}

/// Three-valued abstract evaluation of a runtime guard predicate on a concrete leaf type.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum GuardOutcome {
    /// Every runtime value inhabiting this type is provably guaranteed to satisfy the guard.
    AlwaysTrue,
    /// Every runtime value inhabiting this type is provably guaranteed to fail the guard.
    AlwaysFalse,
    /// Runtime values inhabiting this type may satisfy or fail the guard.
    Either,
}

impl GuardOutcome {
    pub const fn negate(self) -> Self {
        match self {
            Self::AlwaysTrue => Self::AlwaysFalse,
            Self::AlwaysFalse => Self::AlwaysTrue,
            Self::Either => Self::Either,
        }
    }

    pub const fn and(self, other: Self) -> Self {
        match (self, other) {
            (Self::AlwaysTrue, Self::AlwaysTrue) => Self::AlwaysTrue,
            (Self::AlwaysFalse, _) | (_, Self::AlwaysFalse) => Self::AlwaysFalse,
            _ => Self::Either,
        }
    }
}

/// Runtime guard predicate used by [`DeferredConstraint::GuardFilter`] and
/// [`DeferredConstraint::ConditionalFlow`] to evaluate guarded polymorphic branches.
///
/// Forms a composable predicate algebra: value predicates (`Truthy`, `NonNullish`, `Typeof`,
/// `IsArray`, `EqualsStr`, `HasProp`) combine arbitrarily via `Prop`, `And`, and `Not`.
#[derive(Clone, Eq, PartialEq, Hash, Debug)]
pub enum GuardKind {
    Truthy,
    Falsy,
    NonNullish,
    NotNull,
    NotUndefined,
    IsArray,
    Typeof {
        tag: String,
        positive: bool,
    },
    /// String literal equality (`x === "num"` or composed via `Prop` for `x.kind === "num"`).
    EqualsStr {
        value: String,
        positive: bool,
    },
    /// Boolean literal equality (`x === true` or composed via `Prop` for `res.ok === true`).
    EqualsBool {
        value: bool,
        positive: bool,
    },
    /// Nominal class instance check (`x instanceof Foo`, including subclasses).
    InstanceOf(ClassId),
    /// Property presence check (`"prop" in x`).
    HasProp(String),
    /// Composable property path combinator: applies `inner` to property `prop` of the scrutinee
    /// (supports arbitrary nesting like `o.a.b`, `typeof(o.property) === "string"`,
    /// `Array.isArray(o.items)`, `o.prop != null`, etc.).
    Prop {
        prop: String,
        inner: Box<GuardKind>,
    },
    /// Logical conjunction of two guards on the same scrutinee (`if (o && o.doSomething)`).
    And(Box<GuardKind>, Box<GuardKind>),
    /// Logical negation of a guard (`if (!o.doSomething)`).
    Not(Box<GuardKind>),
}

impl GuardKind {
    /// Wrap `inner` in a property-access combinator `obj.<prop>`.
    pub fn prop(prop: impl Into<String>, inner: Self) -> Self {
        Self::Prop {
            prop: prop.into(),
            inner: Box::new(inner),
        }
    }

    /// Wrap `inner` in a chain of property accesses `obj.<path[0]>.<path[1]>...`.
    pub fn prop_path(path: &[String], inner: Self) -> Self {
        path.iter()
            .rev()
            .fold(inner, |acc, p| Self::prop(p.clone(), acc))
    }
}

/// A deferred type-level constraint attached to type variables that fires lazily
/// as concrete lower bounds arrive (e.g. polymorphic JS `+` operator).
///
/// See `docs/REFERENCES.md` §5 (Deferred Polar Operator Constraints).
#[derive(Clone, Eq, PartialEq, Hash, Debug)]
pub enum DeferredConstraint {
    /// JavaScript `+` operator: `(number, number) -> number`, `(string, _) -> string`,
    /// `(_, string) -> string`, `(bigint, bigint) -> bigint`, etc.
    Add {
        lhs: TypeId,
        rhs: TypeId,
        out: TypeId,
        span: Span,
    },
    /// Dynamic computed property read `base[key] -> out` resolved when `key` receives literal keys.
    GetProp {
        base: TypeId,
        key: TypeId,
        out: TypeId,
        span: Span,
    },
    /// Correlated union dispatch `table[source.key_prop](source.val_prop) -> out`,
    /// evaluated per object variant of `source` so each handler only sees its paired payload.
    CorrelatedCall {
        table: TypeId,
        source: TypeId,
        key_prop: String,
        val_prop: String,
        out: TypeId,
        span: Span,
    },
    /// Weak-update property mutation `base.prop = value`, flowing `value` into the
    /// mutable field cell of concrete object lower bounds on `base`.
    WriteProp {
        base: TypeId,
        prop: String,
        value: TypeId,
        span: Span,
    },
    /// Array element mutation `array.push(elem)`, flowing `elem` into the element variable
    /// of concrete array lower bounds on `array`.
    ArrayPush {
        array: TypeId,
        elem: TypeId,
        span: Span,
    },
    /// Polymorphic runtime guard filter: forwards only concrete lower bounds of `src`
    /// that can pass `guard` into `out` (preventing false errors on dead call-site paths).
    GuardFilter {
        src: TypeId,
        guard: GuardKind,
        out: TypeId,
        span: Span,
    },
    /// JavaScript default-parameter lowering: contribute `default` to `out` only when `src`
    /// may actually be `undefined` — i.e. a concrete `undefined` leaf is observable among its
    /// lower bounds (explicit `undefined`, a missing argument, or a union containing
    /// `undefined`). A provably non-`undefined` argument (e.g. `"hi"`) never triggers the
    /// default, matching `if (x === undefined) { x = default; }`. Opaque `Unknown`/`Dynamic`
    /// arguments and still-unconstrained inference variables must keep the parameter open.
    ///
    /// See `docs/REFERENCES.md` §5 (Opaque-Boundary Default Initializers).
    DefaultParam {
        src: TypeId,
        default: TypeId,
        out: TypeId,
        span: Span,
    },
    /// Deferred conditional branch constraint: evaluates `guard` on concrete lower bounds of
    /// `scrutinee` and flows `then_ty <: out` only when the guard can hold, and `else_ty <: out`
    /// only when the guard can fail. Enables automatic, annotation-free conditional return types
    /// (e.g. `maybeReturn({ doSomething: () => 10 })` -> `number`, `maybeReturn({})` -> `null`).
    ///
    /// See `docs/REFERENCES.md` §5 (Deferred Conditional Branch Constraints).
    ConditionalFlow {
        scrutinee: TypeId,
        guard: GuardKind,
        then_ty: TypeId,
        else_ty: TypeId,
        out: TypeId,
        span: Span,
    },
    /// Conjunction of conditional flows over several scrutinees: the `then`
    /// branch is taken iff *every* `(scrutinee, guard)` pair evaluates
    /// `AlwaysTrue` on the corresponding leaves. Used for multi-symbol `&&`
    /// conditions (e.g. `typeLength >= 4 && value && (value.isMatrix2 || …)`),
    /// where no single scrutinee captures the whole condition.
    ConditionalFlowMulti {
        guards: Vec<(TypeId, GuardKind)>,
        then_ty: TypeId,
        else_ty: TypeId,
        out: TypeId,
        span: Span,
    },
}

/// Maximum structural subtyping recursion depth before widening/stopping to guarantee
/// termination on pathological cyclic or infinitely expanding inputs.
const MAX_CONSTRAIN_DEPTH: u32 = 64;

/// Exactly 64 distinct leaves form a complete observation. Only a further
/// distinct leaf sets `CollectedLeaves::truncated`.
const MAX_LEAF_COLLECTION: usize = 64;

/// Maximum number of type nodes grafted per `GraftMap` before widening cleanly to `Unknown`
/// (prevents exponential arena growth across deep diamond imports and large barrel files).
const MAX_GRAFT_NODES: usize = 4_096;

/// Maximum total arena nodes allowed in a single file's [`Solver`] before widening new
/// instantiations/grafts (bounds peak memory on mega-barrel files like `Three.Core.js`).
const MAX_SOLVER_ARENA_NODES: usize = 65_536;

/// Maximum number of fresh type variables allocated in a single polymorphic `instantiate` call.
const MAX_INSTANTIATE_VARS: usize = 256;

/// Maximum total `constrain` calls per file solver before widening cleanly (prevents hangs on
/// pathological deeply-cyclic JS graphs).
const MAX_CONSTRAIN_CALLS: usize = 50_000;

/// Maximum deferred constraints registered per file solver.
const MAX_DEFERRED_CONSTRAINTS: usize = 2_048;

/// Maximum deferred constraint evaluations per file solver (prevents `wake_watchers` cascades).
const MAX_DEFERRED_FIRES: usize = 4_096;

/// Simple-sub constraint solver operating over a [`TypeArena`].
#[derive(Clone, Debug, Default)]
pub struct Solver {
    pub arena: TypeArena,
    /// Coinductive cache of `(lhs, rhs)` pairs already constrained or in progress.
    cache: HashSet<(TypeId, TypeId)>,
    /// Recorded conflicts discovered during solving.
    conflicts: Vec<TypeConflict>,
    /// Deferred operator constraints that wake up when their watched variables receive lower bounds.
    deferred: Vec<DeferredConstraint>,
    /// Index from `VarId` to indices in `self.deferred` watching that variable.
    var_watchers: HashMap<VarId, Vec<usize>>,
    /// Reverse edges `rhs_var -> [lhs_var]` recorded when `Var(lhs_var) <: Var(rhs_var)` so
    /// finish-time Success-Typing re-checks observe late-arriving writes and unconstrained
    /// incoming parameters (e.g. `session = value;` in a sibling method).
    var_incoming: HashMap<VarId, Vec<VarId>>,
    /// Deferred constraint indices currently being fired (re-entrancy cycle guard).
    firing_deferred: HashSet<usize>,
    /// Total `constrain` invocations performed in this solver.
    constrain_calls: usize,
    /// Total deferred evaluations performed in this solver.
    deferred_fires: usize,
    /// Current recursive call depth inside `constrain` (stack-overflow guard).
    constrain_depth: u32,
    /// Current recursive depth of `instance.constructor` scheme instantiations (cycle guard).
    class_ctor_depth: u32,
    /// Class names whose `.prototype` was dynamically mutated (e.g. `Object.setPrototypeOf`,
    /// `Object.defineProperty`, or computed prototype writes). Instances of these classes and
    /// their subclasses are treated as open objects without weakening unrelated closed classes.
    open_proto_class_names: BTreeSet<String>,
    /// Constructor `TypeScheme` per nominal `ClassId` so `this.constructor` / `obj.constructor`
    /// resolves to the class constructor (e.g. `clone() { return new this.constructor(...); }`)
    /// without embedding a cyclic `constructor` field in every class instance object.
    class_ctors: BTreeMap<ClassId, TypeScheme>,
}

/// Which leaf classification a [`Solver::collect_leaves`] walk uses.
#[derive(Clone, Copy, PartialEq, Eq)]
enum LeafKind {
    /// Every non-`Var`/`Union` node except `Never`/`Unknown` is a leaf.
    Concrete,
    /// Like `Concrete`, but `Unknown` is recorded as `saw_unknown`
    /// instead of becoming a leaf (branch-pruning consumers).
    Conditional,
    /// Like `Conditional`, but `Dynamic`/`Error` also record
    /// `saw_unknown` and empty `Var`/`Union` nodes do too (guard-value
    /// consumers, where an opaque value may fail any predicate).
    GuardValue,
}

/// Result of a capped leaf walk: distinct leaves in deterministic
/// (depth-first, stored-order) discovery order, whether the walk was
/// cut short at [`MAX_LEAF_COLLECTION`] (partial, never exhaustive),
/// and whether an opaque/empty boundary was seen.
struct CollectedLeaves {
    leaves: Vec<TypeId>,
    truncated: bool,
    saw_unknown: bool,
}

impl Solver {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn conflicts(&self) -> &[TypeConflict] {
        &self.conflicts
    }

    /// Record the polymorphic constructor scheme for nominal class `cid` so property reads of
    /// `.constructor` on instances instantiate the class constructor cleanly.
    pub fn set_class_ctor(&mut self, cid: ClassId, ctor_scheme: TypeScheme) {
        self.class_ctors.insert(cid, ctor_scheme);
    }

    /// Mark a class (and transitively all its subclasses) as having a dynamically extended
    /// prototype so unknown property reads treat instances as open objects.
    pub fn mark_class_proto_open(&mut self, class_name: impl Into<String>) {
        self.open_proto_class_names.insert(class_name.into());
    }

    /// Returns `true` if `cid` or any ancestor class in its superclass chain has a dynamically
    /// extended prototype.
    pub fn is_class_open_proto(&self, cid: ClassId) -> bool {
        if self.open_proto_class_names.is_empty() {
            return false;
        }
        let mut cur = Some(cid);
        let mut steps = 0usize;
        while let Some(c) = cur {
            if steps >= 32 {
                break;
            }
            steps += 1;
            let def = self.arena.class_def(c);
            if self.open_proto_class_names.contains(&def.name) {
                return true;
            }
            cur = def.parent;
        }
        false
    }

    /// Returns `true` if `var` (or any upstream variable flowing into `var`) currently has at
    /// least one non-`Never` compatible lower bound — or an unconstrained upstream input variable
    /// — that can satisfy `rhs` under Success Typing.
    pub fn var_has_compatible_lower_bound(&self, var: VarId, rhs: TypeId) -> bool {
        let mut visited = HashSet::new();
        self.var_has_compatible_lower_bound_rec(var, rhs, &mut visited, false)
    }

    fn var_has_compatible_lower_bound_rec(
        &self,
        var: VarId,
        rhs: TypeId,
        visited: &mut HashSet<VarId>,
        allow_unconstrained: bool,
    ) -> bool {
        if !visited.insert(var) {
            return false;
        }
        let lowers = &self.arena.var(var).lower_bounds;
        let incoming = self.var_incoming.get(&var);
        let has_incoming = incoming.is_some_and(|v| !v.is_empty());
        if allow_unconstrained && lowers.is_empty() && !has_incoming {
            return true;
        }
        for &lb in lowers {
            match self.arena.get(lb) {
                TypeData::Never => {}
                TypeData::Var(lb_v) => {
                    if self.var_has_compatible_lower_bound_rec(*lb_v, rhs, visited, true) {
                        return true;
                    }
                }
                _ => {
                    if self.is_member_compatible_with_consumer(lb, rhs) {
                        return true;
                    }
                }
            }
        }
        if let Some(inc) = incoming {
            for &in_v in inc {
                if self.var_has_compatible_lower_bound_rec(in_v, rhs, visited, true) {
                    return true;
                }
            }
        }
        false
    }

    fn record_var_incoming(&mut self, from: VarId, to: VarId) {
        if from == to {
            return;
        }
        let entry = self.var_incoming.entry(to).or_default();
        if !entry.contains(&from) {
            entry.push(from);
        }
    }

    /// Graft a nominal [`ClassId`] (and its superclass chain) from `src` into `self`.
    pub fn graft_class(&mut self, src: &Solver, class_id: ClassId, map: &mut GraftMap) -> ClassId {
        if let Some(&existing) = map.classes.get(&class_id) {
            return existing;
        }
        let def = src.arena.class_def(class_id).clone();
        let mapped_parent = def.parent.map(|p| self.graft_class(src, p, map));
        let new_id = self.arena.alloc_class(def.name, mapped_parent);
        map.classes.insert(class_id, new_id);
        if src.class_ctors.contains_key(&class_id) {
            map.pending_class_ctors.push((class_id, new_id));
        }
        new_id
    }

    /// Cycle-safely graft `ty` (and all reachable type variables, bounds, classes, and queued
    /// deferred constraints) from `src` into `self`.
    ///
    /// Call [`Self::finish_graft`] after grafting all roots to attach reachable deferred
    /// constraints without re-triggering source-file conflicts.
    pub fn graft_type(
        &mut self,
        src: &Solver,
        ty: TypeId,
        map: &mut GraftMap,
        clear_origins: bool,
    ) -> TypeId {
        if let Some(&existing) = map.types.get(&ty) {
            return existing;
        }
        if map.types.len() >= MAX_GRAFT_NODES || self.arena.len() >= MAX_SOLVER_ARENA_NODES {
            let unk = self.arena.unknown();
            map.types.insert(ty, unk);
            return unk;
        }

        let mapped = match src.arena.get(ty) {
            TypeData::Prim(p) => self.arena.prim(*p),
            TypeData::Unknown => self.arena.unknown(),
            TypeData::Dynamic => self.arena.dynamic(),
            TypeData::Never => self.arena.never(),
            TypeData::Error => self.arena.error(),
            TypeData::LiteralStr(s) => self.arena.literal_str(s.clone()),
            TypeData::LiteralBool(b) => self.arena.literal_bool(*b),
            TypeData::LiteralNum(bits) => self.arena.literal_num(f64::from_bits(*bits)),
            TypeData::Var(v) => {
                if let Some(&existing_ty) = map.var_tys.get(v) {
                    map.types.insert(ty, existing_ty);
                    return existing_ty;
                }
                let src_var = src.arena.var(*v);
                let origin = if clear_origins {
                    Span::default()
                } else {
                    src_var.origin
                };
                let (new_var, new_ty) = self.arena.fresh_var(src_var.level, origin);
                // Insert BEFORE recursing into bounds so cyclic type graphs always terminate.
                map.vars.insert(*v, new_var);
                map.var_tys.insert(*v, new_ty);
                map.types.insert(ty, new_ty);

                if let Some(watchers) = src.var_watchers.get(v) {
                    for &idx in watchers {
                        if !map.deferred_copied.contains(&idx) {
                            map.pending_deferred.push(idx);
                        }
                    }
                }

                let src_lowers = src_var.lower_bounds.clone();
                let src_origins = src_var.lower_origins.clone();
                let src_uppers = src_var.upper_bounds.clone();

                let mapped_lowers: Vec<TypeId> = src_lowers
                    .into_iter()
                    .map(|lb| self.graft_type(src, lb, map, clear_origins))
                    .collect();
                let mapped_origins: Vec<Span> = if clear_origins {
                    vec![Span::default(); mapped_lowers.len()]
                } else {
                    src_origins
                };
                let mapped_uppers: Vec<TypeId> = src_uppers
                    .into_iter()
                    .map(|ub| self.graft_type(src, ub, map, clear_origins))
                    .collect();

                for &ub in &mapped_uppers {
                    if let TypeData::Var(ub_v) = *self.arena.get(ub) {
                        self.record_var_incoming(new_var, ub_v);
                    }
                }

                let dst_var = self.arena.var_mut(new_var);
                dst_var.lower_bounds = mapped_lowers;
                dst_var.lower_origins = mapped_origins;
                dst_var.upper_bounds = mapped_uppers;
                return new_ty;
            }
            TypeData::Array(elem) => {
                let ne = self.graft_type(src, *elem, map, clear_origins);
                self.arena.array(ne)
            }
            TypeData::Promise(inner) => {
                let ni = self.graft_type(src, *inner, map, clear_origins);
                self.arena.promise(ni)
            }
            TypeData::Object {
                fields,
                open,
                class_id,
            } => {
                let mut new_fields = BTreeMap::new();
                for (k, &v) in fields {
                    let nv = self.graft_type(src, v, map, clear_origins);
                    new_fields.insert(k.clone(), nv);
                }
                let mapped_class = class_id.map(|cid| self.graft_class(src, cid, map));
                self.arena.alloc(TypeData::Object {
                    fields: new_fields,
                    open: *open,
                    class_id: mapped_class,
                })
            }
            TypeData::Func {
                this_ty,
                params,
                rest,
                ret,
            } => {
                let new_this = this_ty.map(|t| self.graft_type(src, t, map, clear_origins));
                let new_params: Vec<TypeId> = params
                    .iter()
                    .map(|&p| self.graft_type(src, p, map, clear_origins))
                    .collect();
                let new_rest = rest.map(|r| self.graft_type(src, r, map, clear_origins));
                let new_ret = self.graft_type(src, *ret, map, clear_origins);
                self.arena.alloc(TypeData::Func {
                    this_ty: new_this,
                    params: new_params,
                    rest: new_rest,
                    ret: new_ret,
                })
            }
            TypeData::Union(members) => {
                let new_members: Vec<TypeId> = members
                    .iter()
                    .map(|&m| self.graft_type(src, m, map, clear_origins))
                    .collect();
                self.arena.union(new_members)
            }
            TypeData::Inter(members) => {
                let new_members: Vec<TypeId> = members
                    .iter()
                    .map(|&m| self.graft_type(src, m, map, clear_origins))
                    .collect();
                self.arena.inter(new_members)
            }
        };

        map.types.insert(ty, mapped);
        mapped
    }

    /// Finish grafting by copying and registering all deferred constraints reachable from
    /// grafted type variables (without firing them prematurely on already-solved source bounds).
    pub fn finish_graft(&mut self, src: &Solver, map: &mut GraftMap, clear_origins: bool) {
        for name in &src.open_proto_class_names {
            self.open_proto_class_names.insert(name.clone());
        }
        while let Some((src_cid, dst_cid)) = map.pending_class_ctors.pop() {
            if map.types.len() >= MAX_GRAFT_NODES || self.arena.len() >= MAX_SOLVER_ARENA_NODES {
                map.pending_class_ctors.clear();
                break;
            }
            if self.class_ctors.contains_key(&dst_cid) {
                continue;
            }
            if let Some(&scheme) = src.class_ctors.get(&src_cid) {
                let body = self.graft_type(src, scheme.body, map, clear_origins);
                self.class_ctors.insert(
                    dst_cid,
                    TypeScheme {
                        level: scheme.level,
                        body,
                    },
                );
            }
        }
        while let Some(src_idx) = map.pending_deferred.pop() {
            if map.types.len() >= MAX_GRAFT_NODES || self.arena.len() >= MAX_SOLVER_ARENA_NODES {
                map.pending_deferred.clear();
                break;
            }
            if !map.deferred_copied.insert(src_idx) {
                continue;
            }
            let Some(c) = src.deferred.get(src_idx) else {
                continue;
            };
            let map_span = |s: Span| if clear_origins { Span::default() } else { s };
            let (mapped, watched): (DeferredConstraint, Vec<TypeId>) = match c {
                DeferredConstraint::Add {
                    lhs,
                    rhs,
                    out,
                    span,
                } => {
                    let nl = self.graft_type(src, *lhs, map, clear_origins);
                    let nr = self.graft_type(src, *rhs, map, clear_origins);
                    let no = self.graft_type(src, *out, map, clear_origins);
                    (
                        DeferredConstraint::Add {
                            lhs: nl,
                            rhs: nr,
                            out: no,
                            span: map_span(*span),
                        },
                        vec![nl, nr],
                    )
                }
                DeferredConstraint::GetProp {
                    base,
                    key,
                    out,
                    span,
                } => {
                    let nb = self.graft_type(src, *base, map, clear_origins);
                    let nk = self.graft_type(src, *key, map, clear_origins);
                    let no = self.graft_type(src, *out, map, clear_origins);
                    (
                        DeferredConstraint::GetProp {
                            base: nb,
                            key: nk,
                            out: no,
                            span: map_span(*span),
                        },
                        vec![nb, nk],
                    )
                }
                DeferredConstraint::CorrelatedCall {
                    table,
                    source,
                    key_prop,
                    val_prop,
                    out,
                    span,
                } => {
                    let nt = self.graft_type(src, *table, map, clear_origins);
                    let ns = self.graft_type(src, *source, map, clear_origins);
                    let no = self.graft_type(src, *out, map, clear_origins);
                    (
                        DeferredConstraint::CorrelatedCall {
                            table: nt,
                            source: ns,
                            key_prop: key_prop.clone(),
                            val_prop: val_prop.clone(),
                            out: no,
                            span: map_span(*span),
                        },
                        vec![nt, ns],
                    )
                }
                DeferredConstraint::WriteProp {
                    base,
                    prop,
                    value,
                    span,
                } => {
                    let nb = self.graft_type(src, *base, map, clear_origins);
                    let nv = self.graft_type(src, *value, map, clear_origins);
                    (
                        DeferredConstraint::WriteProp {
                            base: nb,
                            prop: prop.clone(),
                            value: nv,
                            span: map_span(*span),
                        },
                        vec![nb],
                    )
                }
                DeferredConstraint::ArrayPush { array, elem, span } => {
                    let na = self.graft_type(src, *array, map, clear_origins);
                    let ne = self.graft_type(src, *elem, map, clear_origins);
                    (
                        DeferredConstraint::ArrayPush {
                            array: na,
                            elem: ne,
                            span: map_span(*span),
                        },
                        vec![na],
                    )
                }
                DeferredConstraint::DefaultParam {
                    src: dsrc,
                    default,
                    out,
                    span,
                } => {
                    let ns = self.graft_type(src, *dsrc, map, clear_origins);
                    let nd = self.graft_type(src, *default, map, clear_origins);
                    let no = self.graft_type(src, *out, map, clear_origins);
                    (
                        DeferredConstraint::DefaultParam {
                            src: ns,
                            default: nd,
                            out: no,
                            span: map_span(*span),
                        },
                        vec![ns],
                    )
                }
                DeferredConstraint::GuardFilter {
                    src: gsrc,
                    guard,
                    out,
                    span,
                } => {
                    let ns = self.graft_type(src, *gsrc, map, clear_origins);
                    let no = self.graft_type(src, *out, map, clear_origins);
                    let ng = self.graft_guard(src, guard, map);
                    (
                        DeferredConstraint::GuardFilter {
                            src: ns,
                            guard: ng,
                            out: no,
                            span: map_span(*span),
                        },
                        vec![ns],
                    )
                }
                DeferredConstraint::ConditionalFlow {
                    scrutinee,
                    guard,
                    then_ty,
                    else_ty,
                    out,
                    span,
                } => {
                    let nsc = self.graft_type(src, *scrutinee, map, clear_origins);
                    let nth = self.graft_type(src, *then_ty, map, clear_origins);
                    let nel = self.graft_type(src, *else_ty, map, clear_origins);
                    let no = self.graft_type(src, *out, map, clear_origins);
                    let ng = self.graft_guard(src, guard, map);
                    (
                        DeferredConstraint::ConditionalFlow {
                            scrutinee: nsc,
                            guard: ng,
                            then_ty: nth,
                            else_ty: nel,
                            out: no,
                            span: map_span(*span),
                        },
                        vec![nsc],
                    )
                }
                DeferredConstraint::ConditionalFlowMulti {
                    guards,
                    then_ty,
                    else_ty,
                    out,
                    span,
                } => {
                    let mut ng = Vec::with_capacity(guards.len());
                    let mut watched = Vec::with_capacity(guards.len());
                    for (sc, g) in guards {
                        let nsc = self.graft_type(src, *sc, map, clear_origins);
                        ng.push((nsc, self.graft_guard(src, g, map)));
                        watched.push(nsc);
                    }
                    (
                        DeferredConstraint::ConditionalFlowMulti {
                            guards: ng,
                            then_ty: self.graft_type(src, *then_ty, map, clear_origins),
                            else_ty: self.graft_type(src, *else_ty, map, clear_origins),
                            out: self.graft_type(src, *out, map, clear_origins),
                            span: map_span(*span),
                        },
                        watched,
                    )
                }
            };
            let new_idx = self.deferred.len();
            // Watch every scrutinee of a multi-guard flow individually; the
            // single-guard arms below only handle one pair.
            if let DeferredConstraint::ConditionalFlowMulti { guards, .. } = &mapped {
                for (sc, g) in guards {
                    self.watch_vars_for_guard(*sc, g, new_idx);
                }
                self.deferred.push(mapped);
                for w in watched {
                    self.watch_vars_in(w, new_idx);
                }
                continue;
            }
            let guard_watch = match &mapped {
                DeferredConstraint::ConditionalFlow {
                    scrutinee, guard, ..
                } => Some((*scrutinee, guard.clone())),
                DeferredConstraint::GuardFilter { src, guard, .. } => Some((*src, guard.clone())),
                _ => None,
            };
            self.deferred.push(mapped);
            for w in watched {
                self.watch_vars_in(w, new_idx);
            }
            if let Some((sc, g)) = guard_watch {
                self.watch_vars_for_guard(sc, &g, new_idx);
            }
        }
    }

    pub fn graft_guard(
        &mut self,
        src: &Solver,
        guard: &GuardKind,
        map: &mut GraftMap,
    ) -> GuardKind {
        match guard {
            GuardKind::InstanceOf(cid) => GuardKind::InstanceOf(self.graft_class(src, *cid, map)),
            GuardKind::Prop { prop, inner } => GuardKind::Prop {
                prop: prop.clone(),
                inner: Box::new(self.graft_guard(src, inner, map)),
            },
            GuardKind::And(a, b) => GuardKind::And(
                Box::new(self.graft_guard(src, a, map)),
                Box::new(self.graft_guard(src, b, map)),
            ),
            GuardKind::Not(inner) => GuardKind::Not(Box::new(self.graft_guard(src, inner, map))),
            other => other.clone(),
        }
    }

    /// Register a deferred JavaScript `+` constraint `lhs + rhs -> out` and immediately
    /// evaluate it for any concrete lower bounds already present.
    pub fn add_deferred_add(&mut self, lhs: TypeId, rhs: TypeId, out: TypeId, span: Span) {
        if self.deferred.len() >= MAX_DEFERRED_CONSTRAINTS {
            return;
        }
        let constraint = DeferredConstraint::Add {
            lhs,
            rhs,
            out,
            span,
        };
        let idx = self.deferred.len();
        self.deferred.push(constraint.clone());
        self.watch_vars_in(lhs, idx);
        self.watch_vars_in(rhs, idx);
        self.fire_deferred_indexed(idx, &constraint);
    }

    /// Register a deferred computed property read `base[key] -> out`.
    pub fn add_deferred_get_prop(&mut self, base: TypeId, key: TypeId, out: TypeId, span: Span) {
        if self.deferred.len() >= MAX_DEFERRED_CONSTRAINTS {
            return;
        }
        let constraint = DeferredConstraint::GetProp {
            base,
            key,
            out,
            span,
        };
        let idx = self.deferred.len();
        self.deferred.push(constraint.clone());
        self.watch_vars_in(base, idx);
        self.watch_vars_in(key, idx);
        self.fire_deferred_indexed(idx, &constraint);
    }

    /// Register a correlated union dispatch `table[source.key_prop](source.val_prop) -> out`.
    pub fn add_deferred_correlated_call(
        &mut self,
        table: TypeId,
        source: TypeId,
        key_prop: String,
        val_prop: String,
        out: TypeId,
        span: Span,
    ) {
        if self.deferred.len() >= MAX_DEFERRED_CONSTRAINTS {
            return;
        }
        let constraint = DeferredConstraint::CorrelatedCall {
            table,
            source,
            key_prop,
            val_prop,
            out,
            span,
        };
        let idx = self.deferred.len();
        self.deferred.push(constraint.clone());
        self.watch_vars_in(table, idx);
        self.watch_vars_in(source, idx);
        self.fire_deferred_indexed(idx, &constraint);
    }

    /// Apply a weak-update property write to every concrete object currently reachable from `base`.
    fn apply_write_prop_now(&mut self, base: TypeId, prop: &str, value: TypeId, span: Span) {
        // Exhaustive (not 64-leaf-capped): a weak write must widen *every*
        // reachable field cell, or an unseen target keeps a provable stale
        // value (e.g. `1`) and downstream reads/calls falsely error.
        for target in self.collect_all_concrete_leaves(base) {
            if let TypeData::Object { fields, .. } = self.arena.get(target).clone()
                && let Some(&field_cell) = fields.get(prop)
            {
                self.constrain(value, field_cell, span);
            }
        }
    }

    /// Register a weak-update property write `base.prop = value`.
    pub fn add_deferred_write_prop(
        &mut self,
        base: TypeId,
        prop: String,
        value: TypeId,
        span: Span,
    ) {
        if self.deferred.len() >= MAX_DEFERRED_CONSTRAINTS {
            // Budget exhausted: apply what is known now instead of silently dropping the write.
            // Leaving a concrete old field value in place could turn a widened runtime boundary
            // into a provable null/primitive and emit a false hard error (Success Typing).
            self.apply_write_prop_now(base, &prop, value, span);
            return;
        }
        let constraint = DeferredConstraint::WriteProp {
            base,
            prop,
            value,
            span,
        };
        let idx = self.deferred.len();
        self.deferred.push(constraint.clone());
        self.watch_vars_in(base, idx);
        self.fire_deferred_indexed(idx, &constraint);
    }

    /// Apply a mutable array push to every concrete array currently reachable from `array`.
    fn apply_array_push_now(&mut self, array: TypeId, elem: TypeId, span: Span) {
        // Exhaustive (not 64-leaf-capped): a push must widen *every*
        // reachable element cell, or an unseen array keeps a provable
        // element type and downstream reads/calls falsely error.
        for target in self.collect_all_concrete_leaves(array) {
            if let TypeData::Array(elem_cell) = *self.arena.get(target) {
                self.constrain(elem, elem_cell, span);
            }
        }
    }

    /// Register a mutable array push `array.push(elem)`.
    pub fn add_deferred_array_push(&mut self, array: TypeId, elem: TypeId, span: Span) {
        if self.deferred.len() >= MAX_DEFERRED_CONSTRAINTS {
            // Budget exhausted: apply what is known now instead of silently dropping the push.
            // Leaving a concrete element type in place could turn a widened runtime boundary
            // into a provable primitive and emit a false hard error (Success Typing).
            self.apply_array_push_now(array, elem, span);
            return;
        }
        let constraint = DeferredConstraint::ArrayPush { array, elem, span };
        let idx = self.deferred.len();
        self.deferred.push(constraint.clone());
        self.watch_vars_in(array, idx);
        self.fire_deferred_indexed(idx, &constraint);
    }

    /// True when a concrete `undefined` leaf is observable among `ty`'s lower bounds.
    ///
    /// Used by [`DeferredConstraint::DefaultParam`]: a default initializer only applies when
    /// the incoming value `=== undefined`, so a provably non-`undefined` argument must not
    /// acquire the default's type, and an argument that is still `Unknown`, `Dynamic`, or an
    /// unconstrained inference variable must keep the parameter open (the deferred constraint
    /// re-fires as later lower bounds arrive, so a later `undefined` leaf still triggers it).
    /// See `docs/REFERENCES.md` §5 (Opaque-Boundary Default Initializers).
    pub fn has_undefined_lower_bound(&self, ty: TypeId) -> bool {
        // Separate iterative existence query, deliberately not the capped
        // leaf collector: `undefined` may sit beyond the leaf bound (e.g.
        // after 64 distinct positive values), and a partial scan must not
        // conclude "no undefined" and suppress a default. Work is bounded
        // by the visited set (each reachable `Var`/`Union` node is expanded
        // once, so cycles terminate) and the search stops at the first
        // `undefined`. A `false` result means no `undefined` is reachable in
        // the current graph; opaque (`Unknown`/`Dynamic`/`Error`) or unbound
        // leaves are not `undefined`, so no default is invented for them —
        // the deferred constraint re-fires if a concrete `undefined` bound
        // arrives later. See `docs/REFERENCES.md` §5.
        let mut visited = HashSet::new();
        let mut stack = vec![ty];
        while let Some(current) = stack.pop() {
            if !visited.insert(current) {
                continue;
            }
            match self.arena.get(current) {
                TypeData::Prim(crate::Prim::Undefined) => return true,
                TypeData::Var(v) => {
                    for &lb in self.arena.var(*v).lower_bounds.iter().rev() {
                        stack.push(lb);
                    }
                }
                TypeData::Union(ms) => {
                    for &m in ms.iter().rev() {
                        stack.push(m);
                    }
                }
                _ => {}
            }
        }
        false
    }

    /// Register a default-parameter lower bound that fires only when `src` may be `undefined`.
    pub fn add_deferred_default_param(
        &mut self,
        src: TypeId,
        default: TypeId,
        out: TypeId,
        span: Span,
    ) {
        if self.deferred.len() >= MAX_DEFERRED_CONSTRAINTS {
            return;
        }
        let constraint = DeferredConstraint::DefaultParam {
            src,
            default,
            out,
            span,
        };
        let idx = self.deferred.len();
        self.deferred.push(constraint.clone());
        self.watch_vars_in(src, idx);
        self.fire_deferred_indexed(idx, &constraint);
    }

    /// Register a polymorphic guard filter forwarding only `guard`-compatible leaves of `src` into `out`.
    pub fn add_deferred_guard_filter(
        &mut self,
        src: TypeId,
        guard: GuardKind,
        out: TypeId,
        span: Span,
    ) {
        if self.deferred.len() >= MAX_DEFERRED_CONSTRAINTS {
            return;
        }
        let constraint = DeferredConstraint::GuardFilter {
            src,
            guard: guard.clone(),
            out,
            span,
        };
        let idx = self.deferred.len();
        self.deferred.push(constraint.clone());
        self.watch_vars_for_guard(src, &guard, idx);
        self.fire_deferred_indexed(idx, &constraint);
    }

    /// Register a deferred conditional branch constraint `if guard(scrutinee) then then_ty else else_ty <: out`.
    pub fn add_deferred_conditional_flow(
        &mut self,
        scrutinee: TypeId,
        guard: GuardKind,
        then_ty: TypeId,
        else_ty: TypeId,
        out: TypeId,
        span: Span,
    ) {
        if self.deferred.len() >= MAX_DEFERRED_CONSTRAINTS {
            self.constrain(then_ty, out, span);
            self.constrain(else_ty, out, span);
            return;
        }
        let constraint = DeferredConstraint::ConditionalFlow {
            scrutinee,
            guard: guard.clone(),
            then_ty,
            else_ty,
            out,
            span,
        };
        let idx = self.deferred.len();
        self.deferred.push(constraint.clone());
        self.watch_vars_for_guard(scrutinee, &guard, idx);
        self.fire_deferred_indexed(idx, &constraint);
    }

    /// Register a deferred conditional branch constraint over a conjunction of
    /// `(scrutinee, guard)` pairs: `then_ty` flows into `out` iff every guard
    /// holds, `else_ty` iff at least one guard fails.
    pub fn add_deferred_conditional_flow_multi(
        &mut self,
        guards: Vec<(TypeId, GuardKind)>,
        then_ty: TypeId,
        else_ty: TypeId,
        out: TypeId,
        span: Span,
    ) {
        if self.deferred.len() >= MAX_DEFERRED_CONSTRAINTS {
            self.constrain(then_ty, out, span);
            self.constrain(else_ty, out, span);
            return;
        }
        let constraint = DeferredConstraint::ConditionalFlowMulti {
            guards: guards.clone(),
            then_ty,
            else_ty,
            out,
            span,
        };
        let idx = self.deferred.len();
        self.deferred.push(constraint.clone());
        for (scrutinee, guard) in &guards {
            self.watch_vars_for_guard(*scrutinee, guard, idx);
        }
        self.fire_deferred_indexed(idx, &constraint);
    }

    /// Watch `scrutinee` and, for property-inspecting guards (including nested paths `o.a.b`),
    /// also watch the referenced field cells on any concrete object lower bounds so late
    /// weak-update mutations wake the guard.
    fn watch_vars_for_guard(&mut self, scrutinee: TypeId, guard: &GuardKind, deferred_idx: usize) {
        let mut seen = HashSet::new();
        self.watch_vars_for_guard_rec(scrutinee, guard, deferred_idx, &mut seen, 0);
    }

    fn watch_vars_for_guard_rec(
        &mut self,
        ty: TypeId,
        guard: &GuardKind,
        deferred_idx: usize,
        seen: &mut HashSet<TypeId>,
        depth: u8,
    ) {
        self.watch_vars_in(ty, deferred_idx);
        if depth >= 8 {
            return;
        }
        match guard {
            GuardKind::And(a, b) => {
                self.watch_vars_for_guard_rec(ty, a, deferred_idx, seen, depth);
                self.watch_vars_for_guard_rec(ty, b, deferred_idx, seen, depth);
            }
            GuardKind::Not(inner) => {
                self.watch_vars_for_guard_rec(ty, inner, deferred_idx, seen, depth);
            }
            GuardKind::HasProp(prop) => {
                // Exhaustive: a field cell on an unseen (>64) target
                // must be watched so a late weak write wakes this
                // constraint. Bounded by the visited set in the walk;
                // `ty` itself stays watched and re-registers on wake.
                for leaf in self.collect_all_concrete_leaves(ty) {
                    if let TypeData::Object { fields, .. } = self.arena.get(leaf).clone()
                        && let Some(&field_ty) = fields.get(prop)
                    {
                        self.watch_vars_in(field_ty, deferred_idx);
                    }
                }
            }
            GuardKind::Prop { prop, inner } => {
                // Exhaustive as in `HasProp`; recursion is bounded by
                // `depth` and the `seen` set, so unseen nested fields
                // are watched without unbounded traversal.
                for leaf in self.collect_all_concrete_leaves(ty) {
                    if !seen.insert(leaf) {
                        continue;
                    }
                    if let TypeData::Object { fields, .. } = self.arena.get(leaf).clone()
                        && let Some(&field_ty) = fields.get(prop)
                    {
                        self.watch_vars_for_guard_rec(
                            field_ty,
                            inner,
                            deferred_idx,
                            seen,
                            depth + 1,
                        );
                    }
                    seen.remove(&leaf);
                }
            }
            _ => {}
        }
    }

    fn watch_vars_in(&mut self, ty: TypeId, deferred_idx: usize) {
        let mut visited = HashSet::new();
        self.watch_vars_rec(ty, deferred_idx, &mut visited);
    }

    fn watch_vars_rec(&mut self, ty: TypeId, deferred_idx: usize, visited: &mut HashSet<TypeId>) {
        if !visited.insert(ty) {
            return;
        }
        match self.arena.get(ty).clone() {
            TypeData::Var(v) => {
                let entry = self.var_watchers.entry(v).or_default();
                if !entry.contains(&deferred_idx) {
                    entry.push(deferred_idx);
                }
                let lowers = self.arena.var(v).lower_bounds.clone();
                for lb in lowers {
                    self.watch_vars_rec(lb, deferred_idx, visited);
                }
            }
            TypeData::Union(ms) | TypeData::Inter(ms) => {
                for m in ms {
                    self.watch_vars_rec(m, deferred_idx, visited);
                }
            }
            _ => {}
        }
    }

    fn wake_watchers(&mut self, v: VarId) {
        if self.deferred_fires >= MAX_DEFERRED_FIRES || self.constrain_calls >= MAX_CONSTRAIN_CALLS
        {
            return;
        }
        let Some(indices) = self.var_watchers.get(&v).cloned() else {
            return;
        };
        for idx in indices {
            if self.deferred_fires >= MAX_DEFERRED_FIRES
                || self.constrain_calls >= MAX_CONSTRAIN_CALLS
            {
                break;
            }
            if self.firing_deferred.contains(&idx) {
                continue;
            }
            if let Some(c) = self.deferred.get(idx).cloned() {
                // Propagate watcher registration to any newly arrived lower-bound vars.
                match &c {
                    DeferredConstraint::Add { lhs, rhs, .. } => {
                        self.watch_vars_in(*lhs, idx);
                        self.watch_vars_in(*rhs, idx);
                    }
                    DeferredConstraint::GetProp { base, key, .. } => {
                        self.watch_vars_in(*base, idx);
                        self.watch_vars_in(*key, idx);
                    }
                    DeferredConstraint::CorrelatedCall { table, source, .. } => {
                        self.watch_vars_in(*table, idx);
                        self.watch_vars_in(*source, idx);
                    }
                    DeferredConstraint::WriteProp { base, .. } => {
                        self.watch_vars_in(*base, idx);
                    }
                    DeferredConstraint::ArrayPush { array, .. } => {
                        self.watch_vars_in(*array, idx);
                    }
                    DeferredConstraint::DefaultParam { src, .. } => {
                        self.watch_vars_in(*src, idx);
                    }
                    DeferredConstraint::GuardFilter { src, guard, .. } => {
                        self.watch_vars_for_guard(*src, guard, idx);
                    }
                    DeferredConstraint::ConditionalFlow {
                        scrutinee, guard, ..
                    } => {
                        self.watch_vars_for_guard(*scrutinee, guard, idx);
                    }
                    DeferredConstraint::ConditionalFlowMulti { guards, .. } => {
                        for (scrutinee, guard) in guards {
                            self.watch_vars_for_guard(*scrutinee, guard, idx);
                        }
                    }
                }
                self.fire_deferred_indexed(idx, &c);
            }
        }
    }

    fn fire_deferred_indexed(&mut self, idx: usize, constraint: &DeferredConstraint) {
        if self.deferred_fires >= MAX_DEFERRED_FIRES || self.constrain_calls >= MAX_CONSTRAIN_CALLS
        {
            return;
        }
        if !self.firing_deferred.insert(idx) {
            return;
        }
        self.deferred_fires += 1;
        self.fire_deferred(constraint);
        self.firing_deferred.remove(&idx);
    }

    fn fire_deferred(&mut self, constraint: &DeferredConstraint) {
        match *constraint {
            DeferredConstraint::Add {
                lhs,
                rhs,
                out,
                span,
            } => {
                let lhs_collected = self.collect_leaves(LeafKind::Concrete, lhs);
                let rhs_collected = self.collect_leaves(LeafKind::Concrete, rhs);
                let lhs_prims = lhs_collected.leaves;
                let rhs_prims = rhs_collected.leaves;
                let truncated = lhs_collected.truncated || rhs_collected.truncated;

                if lhs_prims.is_empty() && rhs_prims.is_empty() {
                    return;
                }

                // In JavaScript `+`: if EITHER operand is known `string`, result is `string`
                // even before the other operand is fully resolved.
                let lhs_has_string = lhs_prims.iter().any(|t| {
                    matches!(
                        self.arena.get(*t),
                        TypeData::Prim(crate::Prim::String) | TypeData::LiteralStr(_)
                    )
                });
                let rhs_has_string = rhs_prims.iter().any(|t| {
                    matches!(
                        self.arena.get(*t),
                        TypeData::Prim(crate::Prim::String) | TypeData::LiteralStr(_)
                    )
                });
                if lhs_has_string || rhs_has_string {
                    let s = self.arena.string();
                    self.constrain(s, out, span);
                }

                // Pairwise evaluation when both sides have concrete leaves.
                for &l in &lhs_prims {
                    for &r in &rhs_prims {
                        if let Some(res) = self.eval_add_pair(l, r) {
                            self.constrain(res, out, span);
                        }
                    }
                }
                if truncated {
                    // The observed pairs are a partial set: an unseen pair
                    // (e.g. a falsy `0` beyond the leaf bound, or a string)
                    // could change both the result and downstream guards.
                    // Flow the observed pairs above, plus an explicit opaque
                    // fallback so guards see uncertainty instead of proof.
                    self.widen_out_for_truncation(out, span);
                }
            }
            DeferredConstraint::GetProp {
                base,
                key,
                out,
                span,
            } => {
                let key_collected = self.collect_leaves(LeafKind::Concrete, key);
                let key_leaves = key_collected.leaves;
                let key_truncated = key_collected.truncated;

                let mut saw_dynamic_string_key = false;
                for k in key_leaves {
                    match self.arena.get(k).clone() {
                        TypeData::LiteralStr(prop_name) => {
                            let mut req = BTreeMap::new();
                            req.insert(prop_name, out);
                            let req_obj = self.arena.object(req, true);
                            self.constrain(base, req_obj, span);
                        }
                        TypeData::Prim(crate::Prim::String) | TypeData::Dynamic => {
                            saw_dynamic_string_key = true;
                        }
                        TypeData::Prim(crate::Prim::Number) | TypeData::LiteralNum(_) => {
                            // Numeric dynamic index on an array (`arr[i]`).
                            let base_collected = self.collect_leaves(LeafKind::Concrete, base);
                            let base_leaves = base_collected.leaves;
                            if base_collected.truncated {
                                self.widen_out_for_truncation(out, span);
                            }
                            for b in base_leaves {
                                if let TypeData::Array(elem) = *self.arena.get(b) {
                                    self.constrain(elem, out, span);
                                }
                            }
                        }
                        _ => {}
                    }
                }

                if key_truncated {
                    // An unseen key (e.g. `'good'` beyond the bound) may
                    // resolve to a different handler/value than any observed
                    // key, so the observed lookups cannot prove the result.
                    self.widen_out_for_truncation(out, span);
                }
                if saw_dynamic_string_key {
                    let base_collected = self.collect_leaves(LeafKind::Concrete, base);
                    let base_leaves = base_collected.leaves;
                    if base_collected.truncated {
                        self.widen_out_for_truncation(out, span);
                    }
                    if base_leaves.is_empty() {
                        let dyn_ty = self.arena.dynamic();
                        self.constrain(dyn_ty, out, span);
                    } else {
                        let undef = self.arena.undefined();
                        let dyn_ty = self.arena.dynamic();
                        for b in base_leaves {
                            match self.arena.get(b).clone() {
                                TypeData::Object {
                                    fields,
                                    open,
                                    class_id,
                                } => {
                                    let is_open = open
                                        || class_id
                                            .is_some_and(|cid| self.is_class_open_proto(cid));
                                    if !is_open && !fields.is_empty() {
                                        for (_, val_ty) in fields {
                                            self.constrain(val_ty, out, span);
                                        }
                                        self.constrain(undef, out, span);
                                    } else {
                                        self.constrain(dyn_ty, out, span);
                                    }
                                }
                                TypeData::Dynamic => self.constrain(dyn_ty, out, span),
                                _ => {}
                            }
                        }
                    }
                }
            }
            DeferredConstraint::CorrelatedCall {
                table,
                source,
                ref key_prop,
                ref val_prop,
                out,
                span,
            } => {
                let source_collected = self.collect_leaves(LeafKind::Concrete, source);
                let source_variants = source_collected.leaves;
                let mut truncated = source_collected.truncated;
                for variant in source_variants {
                    let TypeData::Object { fields, .. } = self.arena.get(variant).clone() else {
                        continue;
                    };
                    let Some(&key_ty) = fields.get(key_prop) else {
                        continue;
                    };
                    let val_ty = fields
                        .get(val_prop)
                        .copied()
                        .unwrap_or_else(|| self.arena.undefined());

                    let key_collected = self.collect_leaves(LeafKind::Concrete, key_ty);
                    let key_leaves = key_collected.leaves;
                    truncated |= key_collected.truncated;
                    for k in key_leaves {
                        if let TypeData::LiteralStr(prop_name) = self.arena.get(k).clone() {
                            let call_expect = self.arena.func(vec![val_ty], out);
                            let mut req = BTreeMap::new();
                            req.insert(prop_name, call_expect);
                            let req_obj = self.arena.object(req, true);
                            self.constrain(table, req_obj, span);
                        }
                    }
                }
                if truncated {
                    // An unseen variant/key may dispatch to a handler with a
                    // different return type than every observed one, so the
                    // observed demands cannot prove `out` (same fallback as
                    // `GetProp`). Observed demands above are still applied.
                    self.widen_out_for_truncation(out, span);
                }
            }
            DeferredConstraint::WriteProp {
                base,
                ref prop,
                value,
                span,
            } => {
                self.apply_write_prop_now(base, prop, value, span);
            }
            DeferredConstraint::ArrayPush { array, elem, span } => {
                self.apply_array_push_now(array, elem, span);
            }
            DeferredConstraint::DefaultParam {
                src,
                default,
                out,
                span,
            } => {
                if self.has_undefined_lower_bound(src) {
                    self.constrain(default, out, span);
                }
            }
            DeferredConstraint::GuardFilter {
                src,
                ref guard,
                out,
                span,
            } => {
                // Value forwarding, like a weak write: walk *all*
                // distinct reachable leaves (no 64 proof cap on
                // forwarding; the nested guard proof itself stays
                // capped) and flow each passing leaf with its origin.
                // A capped scan here would drop a passing 65th leaf
                // (e.g. a callback) and prove the result narrower.
                for (leaf, origin) in self.collect_concrete_leaves_with_origins(src) {
                    if self.leaf_passes_guard(leaf, guard) {
                        self.constrain_with_origin(leaf, out, span, origin);
                    }
                }
            }
            DeferredConstraint::ConditionalFlow {
                scrutinee,
                ref guard,
                then_ty,
                else_ty,
                out,
                span,
            } => {
                let collected = self.collect_leaves(LeafKind::Conditional, scrutinee);
                // Truncation: unseen leaves may take either branch, so the
                // partial leaf set cannot prune either side.
                let mut need_then = collected.saw_unknown || collected.truncated;
                let mut need_else = collected.saw_unknown || collected.truncated;
                for leaf in collected.leaves {
                    let mut eval_visited = HashSet::new();
                    match self.eval_guard_on_leaf(leaf, guard, &mut eval_visited) {
                        GuardOutcome::AlwaysTrue => need_then = true,
                        GuardOutcome::AlwaysFalse => need_else = true,
                        GuardOutcome::Either => {
                            need_then = true;
                            need_else = true;
                        }
                    }
                    if need_then && need_else {
                        break;
                    }
                }
                if need_then {
                    self.constrain(then_ty, out, span);
                }
                if need_else {
                    self.constrain(else_ty, out, span);
                }
            }
            DeferredConstraint::ConditionalFlowMulti {
                ref guards,
                then_ty,
                else_ty,
                out,
                span,
            } => {
                let (need_then, need_else) = self.eval_conditional_flow_multi(guards);
                if need_then {
                    self.constrain(then_ty, out, span);
                }
                if need_else {
                    self.constrain(else_ty, out, span);
                }
            }
        }
    }

    /// Evaluate a conjunction of `(scrutinee, guard)` pairs. Returns whether
    /// the `then` branch (all guards true) and/or `else` branch (some guard
    /// false) is still possible. Scrutinee leaves are independent, so the
    /// conjunction is decidable only over the cartesian product of leaf sets;
    /// any `Either` outcome, unknown scrutinee, or combination explosion
    /// conservatively needs both branches.
    fn eval_conditional_flow_multi(&self, guards: &[(TypeId, GuardKind)]) -> (bool, bool) {
        if guards.is_empty() {
            return (true, false);
        }
        let mut per_scrutinee: Vec<Vec<TypeId>> = Vec::with_capacity(guards.len());
        let mut any_unbound = false;
        for &(scrutinee, _) in guards {
            let collected = self.collect_leaves(LeafKind::Conditional, scrutinee);
            if collected.truncated {
                // A partial leaf set for one scrutinee cannot prove the
                // conjunction or its negation over the unseen combinations.
                return (true, true);
            }
            let leaves = collected.leaves;
            if collected.saw_unknown {
                // An `Unknown` scrutinee may satisfy or fail its guard.
                return (true, true);
            }
            if leaves.is_empty() {
                // Not-yet-bound scrutinee: defer until lower bounds arrive,
                // mirroring the single-scrutinee `ConditionalFlow`.
                any_unbound = true;
            }
            per_scrutinee.push(leaves);
        }
        if any_unbound {
            return (false, false);
        }
        let total: usize = per_scrutinee.iter().map(|l| l.len()).product();
        if total > 64 {
            return (true, true);
        }
        let mut combos: Vec<Vec<TypeId>> = vec![Vec::new()];
        for leaves in &per_scrutinee {
            let mut next = Vec::with_capacity(combos.len() * leaves.len());
            for combo in &combos {
                for &leaf in leaves {
                    let mut c = combo.clone();
                    c.push(leaf);
                    next.push(c);
                }
            }
            combos = next;
        }
        let mut need_then = false;
        let mut need_else = false;
        for combo in combos {
            let mut verdict = GuardOutcome::AlwaysTrue;
            for ((_, guard), &leaf) in guards.iter().zip(combo.iter()) {
                let mut eval_visited = HashSet::new();
                match self.eval_guard_on_leaf(leaf, guard, &mut eval_visited) {
                    GuardOutcome::AlwaysFalse => {
                        verdict = GuardOutcome::AlwaysFalse;
                        break;
                    }
                    GuardOutcome::Either => {
                        verdict = GuardOutcome::Either;
                        break;
                    }
                    GuardOutcome::AlwaysTrue => {}
                }
            }
            match verdict {
                GuardOutcome::AlwaysTrue => need_then = true,
                GuardOutcome::AlwaysFalse => need_else = true,
                GuardOutcome::Either => {
                    need_then = true;
                    need_else = true;
                }
            }
            if need_then && need_else {
                break;
            }
        }
        (need_then, need_else)
    }

    fn leaf_passes_guard(&self, leaf: TypeId, guard: &GuardKind) -> bool {
        let mut visited = HashSet::new();
        self.eval_guard_on_leaf(leaf, guard, &mut visited) != GuardOutcome::AlwaysFalse
    }

    /// Cycle-safe 3-valued evaluation of `guard` on a concrete leaf type `leaf`.
    pub fn eval_guard_on_leaf(
        &self,
        leaf: TypeId,
        guard: &GuardKind,
        visited: &mut HashSet<TypeId>,
    ) -> GuardOutcome {
        use crate::Prim;
        let data = self.arena.get(leaf);
        match guard {
            GuardKind::Not(inner) => self.eval_guard_on_leaf(leaf, inner, visited).negate(),
            GuardKind::And(a, b) => {
                let oa = self.eval_guard_on_leaf(leaf, a, visited);
                if oa == GuardOutcome::AlwaysFalse {
                    return GuardOutcome::AlwaysFalse;
                }
                let ob = self.eval_guard_on_leaf(leaf, b, visited);
                oa.and(ob)
            }
            GuardKind::Truthy => match data {
                TypeData::Prim(Prim::Null | Prim::Undefined) => GuardOutcome::AlwaysFalse,
                TypeData::Object { .. }
                | TypeData::Array(_)
                | TypeData::Func { .. }
                | TypeData::Promise(_) => GuardOutcome::AlwaysTrue,
                TypeData::LiteralStr(s) => {
                    if s.is_empty() {
                        GuardOutcome::AlwaysFalse
                    } else {
                        GuardOutcome::AlwaysTrue
                    }
                }
                TypeData::LiteralBool(b) => {
                    if *b {
                        GuardOutcome::AlwaysTrue
                    } else {
                        GuardOutcome::AlwaysFalse
                    }
                }
                TypeData::LiteralNum(bits) => {
                    if f64::from_bits(*bits) == 0.0 {
                        GuardOutcome::AlwaysFalse
                    } else {
                        GuardOutcome::AlwaysTrue
                    }
                }
                _ => GuardOutcome::Either,
            },
            GuardKind::Falsy => self
                .eval_guard_on_leaf(leaf, &GuardKind::Truthy, visited)
                .negate(),
            GuardKind::NonNullish => match data {
                TypeData::Prim(Prim::Null | Prim::Undefined) => GuardOutcome::AlwaysFalse,
                TypeData::Dynamic | TypeData::Unknown | TypeData::Error => GuardOutcome::Either,
                _ => GuardOutcome::AlwaysTrue,
            },
            GuardKind::NotNull => match data {
                TypeData::Prim(Prim::Null) => GuardOutcome::AlwaysFalse,
                TypeData::Dynamic | TypeData::Unknown | TypeData::Error => GuardOutcome::Either,
                _ => GuardOutcome::AlwaysTrue,
            },
            GuardKind::NotUndefined => match data {
                TypeData::Prim(Prim::Undefined) => GuardOutcome::AlwaysFalse,
                TypeData::Dynamic | TypeData::Unknown | TypeData::Error => GuardOutcome::Either,
                _ => GuardOutcome::AlwaysTrue,
            },
            GuardKind::IsArray => match data {
                TypeData::Array(_) => GuardOutcome::AlwaysTrue,
                TypeData::Dynamic | TypeData::Unknown | TypeData::Error => GuardOutcome::Either,
                _ => GuardOutcome::AlwaysFalse,
            },
            GuardKind::InstanceOf(target_cid) => match data {
                TypeData::Object {
                    class_id: Some(cid),
                    ..
                } => {
                    if self.arena.is_subclass(*cid, *target_cid) {
                        GuardOutcome::AlwaysTrue
                    } else {
                        GuardOutcome::AlwaysFalse
                    }
                }
                TypeData::Object { open: true, .. }
                | TypeData::Dynamic
                | TypeData::Unknown
                | TypeData::Error => GuardOutcome::Either,
                _ => GuardOutcome::AlwaysFalse,
            },
            GuardKind::Typeof { tag, positive } => {
                if matches!(
                    data,
                    TypeData::Dynamic | TypeData::Unknown | TypeData::Error
                ) {
                    return GuardOutcome::Either;
                }
                let matches = matches!(
                    (data, tag.as_str()),
                    (
                        TypeData::Prim(Prim::String) | TypeData::LiteralStr(_),
                        "string"
                    ) | (
                        TypeData::Prim(Prim::Number) | TypeData::LiteralNum(_),
                        "number"
                    ) | (
                        TypeData::Prim(Prim::Boolean) | TypeData::LiteralBool(_),
                        "boolean"
                    ) | (TypeData::Prim(Prim::Undefined), "undefined")
                        | (TypeData::Prim(Prim::BigInt), "bigint")
                        | (TypeData::Prim(Prim::Symbol), "symbol")
                        | (TypeData::Func { .. }, "function")
                        | (
                            TypeData::Prim(Prim::Null)
                                | TypeData::Object { .. }
                                | TypeData::Array(_)
                                | TypeData::Promise(_),
                            "object"
                        )
                );
                let result = if *positive { matches } else { !matches };
                if result {
                    GuardOutcome::AlwaysTrue
                } else {
                    GuardOutcome::AlwaysFalse
                }
            }
            GuardKind::HasProp(prop) => match data {
                TypeData::Object {
                    fields,
                    open,
                    class_id,
                } => {
                    let is_open =
                        *open || class_id.is_some_and(|cid| self.is_class_open_proto(cid));
                    if let Some(&field_ty) = fields.get(prop) {
                        // Conservative if field might be an optional `.d.ts` property (`T | undefined`).
                        if !visited.insert(leaf) {
                            return GuardOutcome::Either;
                        }
                        // Both flags force `Either`: an opaque leaf, or
                        // truncation (unseen leaves may be `undefined`).
                        let guard_collected = self.collect_leaves(LeafKind::GuardValue, field_ty);
                        let fl = guard_collected.leaves;
                        let has_unk = guard_collected.saw_unknown;
                        visited.remove(&leaf);
                        if !has_unk
                            && !guard_collected.truncated
                            && !fl.is_empty()
                            && fl.iter().all(|&f| {
                                !matches!(self.arena.get(f), TypeData::Prim(Prim::Undefined))
                            })
                        {
                            GuardOutcome::AlwaysTrue
                        } else {
                            GuardOutcome::Either
                        }
                    } else if is_open {
                        GuardOutcome::Either
                    } else if is_object_proto_method(prop) {
                        GuardOutcome::AlwaysTrue
                    } else {
                        GuardOutcome::AlwaysFalse
                    }
                }
                TypeData::Array(_) => {
                    if is_builtin_array_prop(prop) || is_object_proto_method(prop) {
                        GuardOutcome::AlwaysTrue
                    } else {
                        GuardOutcome::Either
                    }
                }
                _ => GuardOutcome::Either,
            },
            GuardKind::EqualsStr { value, positive } => {
                let raw = match data {
                    TypeData::LiteralStr(s) => {
                        if s == value {
                            GuardOutcome::AlwaysTrue
                        } else {
                            GuardOutcome::AlwaysFalse
                        }
                    }
                    TypeData::Prim(Prim::String)
                    | TypeData::Dynamic
                    | TypeData::Unknown
                    | TypeData::Error => GuardOutcome::Either,
                    _ => GuardOutcome::AlwaysFalse,
                };
                if *positive { raw } else { raw.negate() }
            }
            GuardKind::EqualsBool { value, positive } => {
                let raw = match data {
                    TypeData::LiteralBool(b) => {
                        if b == value {
                            GuardOutcome::AlwaysTrue
                        } else {
                            GuardOutcome::AlwaysFalse
                        }
                    }
                    TypeData::Prim(Prim::Boolean)
                    | TypeData::Dynamic
                    | TypeData::Unknown
                    | TypeData::Error => GuardOutcome::Either,
                    _ => GuardOutcome::AlwaysFalse,
                };
                if *positive { raw } else { raw.negate() }
            }
            GuardKind::Prop { prop, inner } => {
                self.eval_prop_guard_on_leaf(leaf, prop, inner, visited)
            }
        }
    }

    fn eval_prop_guard_on_leaf(
        &self,
        leaf: TypeId,
        prop: &str,
        value_guard: &GuardKind,
        visited: &mut HashSet<TypeId>,
    ) -> GuardOutcome {
        use crate::Prim;
        let data = self.arena.get(leaf);
        match data {
            TypeData::Object {
                fields,
                open,
                class_id,
            } => {
                let is_open = *open || class_id.is_some_and(|cid| self.is_class_open_proto(cid));
                match fields.get(prop) {
                    Some(&field_ty) => {
                        if !visited.insert(leaf) {
                            return GuardOutcome::Either;
                        }
                        // Both flags force `Either`: an opaque leaf, or
                        // truncation (unseen leaves may be `undefined` /
                        // falsy).
                        let guard_collected = self.collect_leaves(LeafKind::GuardValue, field_ty);
                        let fl = guard_collected.leaves;
                        let has_unk = guard_collected.saw_unknown;
                        let outcome = if has_unk || guard_collected.truncated || fl.is_empty() {
                            GuardOutcome::Either
                        } else {
                            let mut saw_true = false;
                            let mut saw_false = false;
                            for f in fl {
                                match self.eval_guard_on_leaf(f, value_guard, visited) {
                                    GuardOutcome::AlwaysTrue => saw_true = true,
                                    GuardOutcome::AlwaysFalse => saw_false = true,
                                    GuardOutcome::Either => {
                                        saw_true = true;
                                        saw_false = true;
                                    }
                                }
                            }
                            match (saw_true, saw_false) {
                                (true, false) => GuardOutcome::AlwaysTrue,
                                (false, true) => GuardOutcome::AlwaysFalse,
                                _ => GuardOutcome::Either,
                            }
                        };
                        visited.remove(&leaf);
                        outcome
                    }
                    None => {
                        if is_open {
                            GuardOutcome::Either
                        } else if is_object_proto_method(prop) {
                            eval_guard_on_proto_func(value_guard)
                        } else {
                            // Missing property on a closed object evaluates to `undefined`.
                            let undef = self.arena.undefined();
                            self.eval_guard_on_leaf(undef, value_guard, visited)
                        }
                    }
                }
            }
            TypeData::Array(_) => {
                if prop == "length" {
                    // `arr.length` is `number` (can be `0` -> falsy, always non-nullish).
                    let num = self.arena.number();
                    self.eval_guard_on_leaf(num, value_guard, visited)
                } else if is_builtin_array_prop(prop) || is_object_proto_method(prop) {
                    eval_guard_on_proto_func(value_guard)
                } else {
                    GuardOutcome::Either
                }
            }
            TypeData::Prim(Prim::Null | Prim::Undefined) => GuardOutcome::AlwaysFalse,
            TypeData::Prim(prim) => {
                if prop == "length" && *prim == Prim::String {
                    let num = self.arena.number();
                    self.eval_guard_on_leaf(num, value_guard, visited)
                } else if self.has_builtin_prim_member(*prim, prop) {
                    eval_guard_on_proto_func(value_guard)
                } else {
                    let undef = self.arena.undefined();
                    self.eval_guard_on_leaf(undef, value_guard, visited)
                }
            }
            TypeData::LiteralStr(s) => {
                if prop == "length" {
                    if matches!(value_guard, GuardKind::Truthy) {
                        if s.is_empty() {
                            GuardOutcome::AlwaysFalse
                        } else {
                            GuardOutcome::AlwaysTrue
                        }
                    } else {
                        let num = self.arena.number();
                        self.eval_guard_on_leaf(num, value_guard, visited)
                    }
                } else if self.has_builtin_prim_member(Prim::String, prop) {
                    eval_guard_on_proto_func(value_guard)
                } else {
                    let undef = self.arena.undefined();
                    self.eval_guard_on_leaf(undef, value_guard, visited)
                }
            }
            TypeData::LiteralBool(_) => {
                if self.has_builtin_prim_member(Prim::Boolean, prop) {
                    eval_guard_on_proto_func(value_guard)
                } else {
                    let undef = self.arena.undefined();
                    self.eval_guard_on_leaf(undef, value_guard, visited)
                }
            }
            TypeData::LiteralNum(_) => {
                if self.has_builtin_prim_member(Prim::Number, prop) {
                    eval_guard_on_proto_func(value_guard)
                } else {
                    let undef = self.arena.undefined();
                    self.eval_guard_on_leaf(undef, value_guard, visited)
                }
            }
            TypeData::Dynamic | TypeData::Unknown | TypeData::Error => GuardOutcome::Either,
            _ => {
                let undef = self.arena.undefined();
                self.eval_guard_on_leaf(undef, value_guard, visited)
            }
        }
    }

    /// Shared iterative, cycle-safe walk over `Var` lower bounds and
    /// `Union` members, collecting up to [`MAX_LEAF_COLLECTION`] distinct
    /// leaves. Unlike recursive collectors, stack depth is O(1) and each
    /// node is visited once; containers are always fully expanded (only
    /// leaf additions are capped), so 64 leaves followed by `Never` /
    /// duplicate / cyclic nodes stay complete. `truncated` is set only
    /// when a new leaf would exceed the cap. Proof consumers must treat
    /// `truncated` as uncertainty; effect consumers use
    /// [`Solver::collect_all_concrete_leaves`] instead.
    fn collect_leaves(&self, kind: LeafKind, root: TypeId) -> CollectedLeaves {
        let mut result = CollectedLeaves {
            leaves: Vec::new(),
            truncated: false,
            saw_unknown: false,
        };
        let mut visited = HashSet::new();
        let mut stack = vec![root];
        while let Some(current) = stack.pop() {
            if !visited.insert(current) {
                continue;
            }
            match self.arena.get(current) {
                TypeData::Var(v) => {
                    let state = self.arena.var(*v);
                    if state.lower_bounds.is_empty() && kind == LeafKind::GuardValue {
                        result.saw_unknown = true;
                    }
                    for &lb in state.lower_bounds.iter().rev() {
                        stack.push(lb);
                    }
                }
                TypeData::Union(ms) => {
                    if ms.is_empty() && kind == LeafKind::GuardValue {
                        result.saw_unknown = true;
                    }
                    for &m in ms.iter().rev() {
                        stack.push(m);
                    }
                }
                TypeData::Never => {}
                TypeData::Unknown => {
                    if kind != LeafKind::Concrete {
                        result.saw_unknown = true;
                    }
                }
                TypeData::Dynamic | TypeData::Error if kind == LeafKind::GuardValue => {
                    result.saw_unknown = true;
                }
                // Single catch-all leaf cap (`Dynamic`/`Error` for other
                // kinds, plus every concrete leaf). `truncated` and
                // `saw_unknown` stay distinct: truncation is not an
                // opaque boundary, and must not overwrite `saw_unknown`.
                _ => {
                    if result.leaves.len() >= MAX_LEAF_COLLECTION {
                        result.truncated = true;
                        return result;
                    }
                    result.leaves.push(current);
                }
            }
        }
        result
    }

    /// Exhaustive, origin-preserving leaf walk shared by *effects*
    /// (weak writes, array pushes), `GuardFilter` forwarding, and
    /// guard-watcher registration. Unlike [`Solver::collect_leaves`]
    /// there is no 64-leaf proof cap: every distinct reachable concrete
    /// leaf is returned, in discovery order. Bounded only by the visited
    /// set (each node expanded once), so it terminates on cyclic graphs
    /// and reaches targets beyond any proof cap. A leaf that is a direct
    /// lower bound of a `Var` carries that edge's provenance `Span`;
    /// leaves reached through `Union` members or the root carry `None`.
    fn collect_concrete_leaves_with_origins(&self, root: TypeId) -> Vec<(TypeId, Option<Span>)> {
        let mut out: Vec<(TypeId, Option<Span>)> = Vec::new();
        let mut visited = HashSet::new();
        // Stack entries carry the origin to attach if this node is a leaf.
        let mut stack: Vec<(TypeId, Option<Span>)> = vec![(root, None)];
        while let Some((current, origin)) = stack.pop() {
            if !visited.insert(current) {
                continue;
            }
            match self.arena.get(current) {
                TypeData::Var(v) => {
                    // Borrow (no clone) and push EVERY lower bound in
                    // reverse stored order, carrying its edge origin;
                    // classification happens only on pop, so discovery
                    // order and origins are preserved exactly.
                    let state = self.arena.var(*v);
                    for (i, &lb) in state.lower_bounds.iter().enumerate().rev() {
                        let edge_origin =
                            state.lower_origins.get(i).copied().or(Some(state.origin));
                        stack.push((lb, edge_origin));
                    }
                }
                TypeData::Union(ms) => {
                    for &m in ms.iter().rev() {
                        stack.push((m, None));
                    }
                }
                TypeData::Never | TypeData::Unknown => {}
                _ => out.push((current, origin)),
            }
        }
        out
    }

    /// Exhaustive leaf IDs for mutation targets and field watchers.
    fn collect_all_concrete_leaves(&self, root: TypeId) -> impl Iterator<Item = TypeId> + use<> {
        self.collect_concrete_leaves_with_origins(root)
            .into_iter()
            .map(|(leaf, _)| leaf)
    }

    /// Truncation-only fallback for computed outputs (`Add`, `GetProp`,
    /// `CorrelatedCall`): widen `out` to `Dynamic`, carrying it along
    /// *already attached* `Var` -> `Var` upper bounds. The plain
    /// `(Dynamic, Var)` arm records the lower bound but does not forward
    /// to existing uppers, so a `Dynamic` on an intermediate return var
    /// would be lost before the call-site var. The visited set breaks
    /// cycles in the upper-bound graph.
    fn widen_out_for_truncation(&mut self, out: TypeId, span: Span) {
        let dyn_ty = self.arena.dynamic();
        let mut visited = HashSet::new();
        let mut stack = vec![out];
        while let Some(current) = stack.pop() {
            if !visited.insert(current) {
                continue;
            }
            if let TypeData::Var(v) = *self.arena.get(current) {
                for &upper in self.arena.var(v).upper_bounds.iter().rev() {
                    stack.push(upper);
                }
            }
            self.constrain(dyn_ty, current, span);
        }
    }

    fn eval_add_pair(&mut self, lhs: TypeId, rhs: TypeId) -> Option<TypeId> {
        use crate::Prim;
        match (self.arena.get(lhs), self.arena.get(rhs)) {
            (TypeData::Dynamic, _) | (_, TypeData::Dynamic) => Some(self.arena.dynamic()),
            (TypeData::Error, _) | (_, TypeData::Error) => Some(self.arena.error()),
            (TypeData::Prim(Prim::String) | TypeData::LiteralStr(_), _)
            | (_, TypeData::Prim(Prim::String) | TypeData::LiteralStr(_)) => {
                Some(self.arena.string())
            }
            (TypeData::Prim(Prim::BigInt), TypeData::Prim(Prim::BigInt)) => {
                Some(self.arena.bigint())
            }
            // Numeric literal folding: two concrete literals produce the
            // literal sum, including non-finite results (`1e999 + -1e999`
            // folds to the canonical `NaN` literal); a literal paired with
            // a generic number loses the refinement honestly.
            (TypeData::LiteralNum(a), TypeData::LiteralNum(b)) => Some(
                self.arena
                    .literal_num(f64::from_bits(*a) + f64::from_bits(*b)),
            ),
            (TypeData::LiteralNum(_), TypeData::Prim(Prim::Number))
            | (TypeData::Prim(Prim::Number), TypeData::LiteralNum(_)) => Some(self.arena.number()),
            (
                TypeData::Prim(Prim::Number | Prim::Boolean | Prim::Null | Prim::Undefined)
                | TypeData::LiteralBool(_),
                TypeData::Prim(Prim::Number | Prim::Boolean | Prim::Null | Prim::Undefined)
                | TypeData::LiteralBool(_),
            ) => Some(self.arena.number()),
            // Objects/arrays/functions coerce via ToPrimitive (typically string concatenation).
            (TypeData::Array(_) | TypeData::Object { .. } | TypeData::Func { .. }, _)
            | (_, TypeData::Array(_) | TypeData::Object { .. } | TypeData::Func { .. }) => {
                Some(self.arena.string())
            }
            _ => None,
        }
    }

    /// Constrain `lhs <: rhs` ("values of `lhs` may flow into consumers expecting `rhs`").
    ///
    /// Guaranteed to terminate on cyclic graphs via both the coinductive `(lhs, rhs)` cache
    /// and a bounded structural recursion depth cap (`MAX_CONSTRAIN_DEPTH`).
    pub fn constrain(&mut self, lhs: TypeId, rhs: TypeId, span: Span) {
        self.constrain_with_origin(lhs, rhs, span, None);
    }

    /// Constrain `lhs <: rhs` while carrying an explicit provenance origin span for `lhs`.
    pub fn constrain_with_origin(
        &mut self,
        lhs: TypeId,
        rhs: TypeId,
        span: Span,
        origin_span: Option<Span>,
    ) {
        if self.constrain_depth >= MAX_CONSTRAIN_DEPTH
            || self.constrain_calls >= MAX_CONSTRAIN_CALLS
        {
            return;
        }
        if lhs == rhs || !self.cache.insert((lhs, rhs)) {
            return;
        }
        self.constrain_calls += 1;
        self.constrain_depth += 1;
        self.constrain_inner(lhs, rhs, span, origin_span);
        self.constrain_depth -= 1;
    }

    fn constrain_inner(&mut self, lhs: TypeId, rhs: TypeId, span: Span, origin_span: Option<Span>) {
        let lhs_data = self.arena.get(lhs).clone();
        let rhs_data = self.arena.get(rhs).clone();

        match (lhs_data, rhs_data) {
            // `Never` and `Dynamic` flowing into a type variable record themselves as lower
            // bounds so unreachable expressions render `never` and dynamic boundaries render `Dynamic`.
            (TypeData::Never | TypeData::Dynamic, TypeData::Var(v)) => {
                if !self.arena.var(v).lower_bounds.contains(&lhs) {
                    let state = self.arena.var_mut(v);
                    state.lower_bounds.push(lhs);
                    state.lower_origins.push(origin_span.unwrap_or(span));
                    self.wake_watchers(v);
                }
            }

            // Bottom, Top, Dynamic, and Error short-circuit without false conflicts.
            (TypeData::Never, _)
            | (_, TypeData::Unknown)
            | (TypeData::Dynamic, _)
            | (_, TypeData::Dynamic)
            | (TypeData::Error, _)
            | (_, TypeData::Error) => {}

            // Unconstrained `Unknown` flowing into a consumer is treated as open (no error).
            (TypeData::Unknown, _) => {}

            // Identical primitives and string/boolean literal refinements.
            (TypeData::Prim(p1), TypeData::Prim(p2)) if p1 == p2 => {}
            (TypeData::LiteralStr(a), TypeData::LiteralStr(b)) if a == b => {}
            (TypeData::LiteralStr(_), TypeData::Prim(crate::Prim::String)) => {}
            (TypeData::LiteralBool(a), TypeData::LiteralBool(b)) if a == b => {}
            (TypeData::LiteralBool(_), TypeData::Prim(crate::Prim::Boolean)) => {}
            (TypeData::LiteralNum(a), TypeData::LiteralNum(b)) if a == b => {}
            (TypeData::LiteralNum(_), TypeData::Prim(crate::Prim::Number)) => {}
            // Deliberately absent: (Prim::Number, LiteralNum) falls through to
            // a conflict — a generic number is not provably a specific literal.

            // Unions on the left: under Success Typing, if at least one non-`Never` branch can
            // satisfy a demanding consumer (`Func` / `Object`), propagate only compatible branches
            // instead of emitting a false-positive error on a valid dynamic union.
            (TypeData::Union(members), ref rhs_d) => {
                let is_demanding = matches!(rhs_d, TypeData::Func { .. } | TypeData::Object { .. });
                if is_demanding {
                    let compatible: Vec<TypeId> = members
                        .iter()
                        .copied()
                        .filter(|&m| !matches!(self.arena.get(m), TypeData::Never))
                        .filter(|&m| self.is_member_compatible_with_consumer(m, rhs))
                        .collect();
                    if !compatible.is_empty() {
                        for m in compatible {
                            self.constrain_with_origin(m, rhs, span, origin_span);
                        }
                        return;
                    }
                }
                for m in members {
                    self.constrain_with_origin(m, rhs, span, origin_span);
                }
            }

            // Intersections on the right decompose: `A <: (B & C)` iff `A <: B` and `A <: C`.
            (_, TypeData::Inter(members)) => {
                for m in members {
                    self.constrain_with_origin(lhs, m, span, origin_span);
                }
            }

            // Variable on the left: record upper bound (with level extrusion if needed)
            // and propagate against all existing lower bounds.
            (TypeData::Var(v), ref rhs_d) => {
                let v_level = self.arena.var(v).level;
                let rhs_level = self.arena.type_level(rhs);
                if rhs_level > v_level {
                    let mut cache = HashMap::new();
                    let extruded = self.extrude(rhs, Polarity::Negative, v_level, &mut cache);
                    self.constrain_with_origin(lhs, extruded, span, origin_span);
                    return;
                }

                if !self.arena.var(v).upper_bounds.contains(&rhs) {
                    self.arena.var_mut(v).upper_bounds.push(rhs);
                    if let TypeData::Var(rhs_v) = *rhs_d {
                        self.record_var_incoming(v, rhs_v);
                    }
                    let lowers = self.arena.var(v).lower_bounds.clone();
                    let origins = self.arena.var(v).lower_origins.clone();
                    let v_origin = self.arena.var(v).origin;
                    let is_demanding =
                        matches!(rhs_d, TypeData::Func { .. } | TypeData::Object { .. });
                    if is_demanding {
                        let any_compatible = lowers.iter().any(|&lb| {
                            !matches!(self.arena.get(lb), TypeData::Never)
                                && self.is_member_compatible_with_consumer(lb, rhs)
                        });
                        if any_compatible {
                            for (i, lb) in lowers.into_iter().enumerate() {
                                if self.is_member_compatible_with_consumer(lb, rhs) {
                                    let lb_origin = origins.get(i).copied().or(Some(v_origin));
                                    self.constrain_with_origin(lb, rhs, span, lb_origin);
                                }
                            }
                            return;
                        }
                    }
                    for (i, lb) in lowers.into_iter().enumerate() {
                        let lb_origin = origins.get(i).copied().or(Some(v_origin));
                        let prev_len = self.conflicts.len();
                        self.constrain_with_origin(lb, rhs, span, lb_origin);
                        for c in &mut self.conflicts[prev_len..] {
                            if c.source_var.is_none() {
                                c.source_var = Some(v);
                            }
                        }
                    }
                }
            }

            // Variable on the right: record lower bound (with level extrusion if needed)
            // and propagate against all existing upper bounds.
            (_, TypeData::Var(v)) => {
                let v_level = self.arena.var(v).level;
                let lhs_level = self.arena.type_level(lhs);
                if lhs_level > v_level {
                    let mut cache = HashMap::new();
                    let extruded = self.extrude(lhs, Polarity::Positive, v_level, &mut cache);
                    self.constrain_with_origin(extruded, rhs, span, origin_span);
                    return;
                }

                if !self.arena.var(v).lower_bounds.contains(&lhs) {
                    let lb_origin = origin_span.unwrap_or(span);
                    let state = self.arena.var_mut(v);
                    state.lower_bounds.push(lhs);
                    state.lower_origins.push(lb_origin);
                    let uppers = self.arena.var(v).upper_bounds.clone();
                    let all_lowers = self.arena.var(v).lower_bounds.clone();
                    for ub in uppers {
                        let is_demanding = matches!(
                            self.arena.get(ub),
                            TypeData::Func { .. } | TypeData::Object { .. }
                        );
                        if is_demanding
                            && !self.is_member_compatible_with_consumer(lhs, ub)
                            && all_lowers.iter().any(|&other| {
                                !matches!(self.arena.get(other), TypeData::Never)
                                    && self.is_member_compatible_with_consumer(other, ub)
                            })
                        {
                            continue;
                        }
                        let prev_len = self.conflicts.len();
                        self.constrain_with_origin(lhs, ub, span, Some(lb_origin));
                        for c in &mut self.conflicts[prev_len..] {
                            if c.source_var.is_none() {
                                c.source_var = Some(v);
                            }
                        }
                    }
                    self.wake_watchers(v);
                }
            }

            // Arrays and Promises: covariant inner flow.
            (TypeData::Array(e1), TypeData::Array(e2))
            | (TypeData::Promise(e1), TypeData::Promise(e2)) => {
                self.constrain_with_origin(e1, e2, span, origin_span);
            }

            // Functions: contravariant `this`, parameters & rest elements; covariant return.
            // Per JS semantics: missing arguments receive `undefined`; extra arguments are ignored
            // unless captured by a rest parameter (`...args`).
            (
                TypeData::Func {
                    this_ty: this1,
                    params: p1,
                    rest: rest1,
                    ret: r1,
                },
                TypeData::Func {
                    this_ty: this2,
                    params: p2,
                    rest: rest2,
                    ret: r2,
                },
            ) => {
                let undef = self.arena.undefined();
                if let Some(t1) = this1 {
                    let t2 = this2.unwrap_or(undef);
                    self.constrain(t2, t1, span);
                }
                for (idx, param_lhs) in p1.iter().copied().enumerate() {
                    let arg_rhs = p2.get(idx).copied().or(rest2).unwrap_or(undef);
                    self.constrain(arg_rhs, param_lhs, span);
                }
                if let Some(rest_lhs) = rest1 {
                    for &extra_arg in p2.iter().skip(p1.len()) {
                        self.constrain(extra_arg, rest_lhs, span);
                    }
                    if let Some(rest_rhs) = rest2 {
                        self.constrain(rest_rhs, rest_lhs, span);
                    }
                }
                self.constrain(r1, r2, span);
            }

            // Objects: structural width & depth subtyping.
            // In JS, reading an absent property on a closed object yields `undefined`.
            (
                TypeData::Object {
                    fields: lhs_fields,
                    open: lhs_open,
                    class_id: lhs_class_id,
                },
                TypeData::Object {
                    fields: rhs_fields, ..
                },
            ) => {
                let is_open =
                    lhs_open || lhs_class_id.is_some_and(|cid| self.is_class_open_proto(cid));
                let undef = self.arena.undefined();
                for (name, rhs_ty) in rhs_fields {
                    if let Some(&lhs_ty) = lhs_fields.get(&name) {
                        self.constrain(lhs_ty, rhs_ty, span);
                    } else if name == "constructor"
                        && let Some(cid) = lhs_class_id
                        && let Some(&ctor_scheme) = self.class_ctors.get(&cid)
                    {
                        if self.class_ctor_depth < 4 {
                            let inst_level = match self.arena.get(rhs_ty) {
                                TypeData::Var(v) => self.arena.var(*v).level,
                                _ => 0,
                            };
                            let inst_ctor = self.instantiate(ctor_scheme, inst_level);
                            self.class_ctor_depth += 1;
                            self.constrain(inst_ctor, rhs_ty, span);
                            self.class_ctor_depth -= 1;
                        }
                    } else if let Some(proto_ty) = self.object_proto_method_type(&name) {
                        self.constrain(proto_ty, rhs_ty, span);
                    } else if !is_open {
                        self.constrain(undef, rhs_ty, span);
                    }
                }
            }

            // Union on the right: succeed if at least one member can accept `lhs` without new conflicts.
            (_, TypeData::Union(members)) => {
                // Only match compatible concrete branches; if none match structurally, record conflict.
                let mut matched = false;
                for m in &members {
                    if self.is_structurally_compatible(lhs, *m) {
                        self.constrain(lhs, *m, span);
                        matched = true;
                        break;
                    }
                }
                if !matched {
                    self.conflicts.push(TypeConflict {
                        lhs,
                        rhs,
                        span,
                        origin_span,
                        source_var: None,
                        reason: ConflictReason::IncompatibleTypes,
                    });
                }
            }

            // Intersection on the left: compatible if any branch satisfies `rhs`.
            (TypeData::Inter(members), _) => {
                let mut matched = false;
                for m in &members {
                    if self.is_member_compatible_with_consumer(*m, rhs) {
                        self.constrain_with_origin(*m, rhs, span, origin_span);
                        matched = true;
                        break;
                    }
                }
                if !matched {
                    self.conflicts.push(TypeConflict {
                        lhs,
                        rhs,
                        span,
                        origin_span,
                        source_var: None,
                        reason: ConflictReason::IncompatibleTypes,
                    });
                }
            }

            // Non-function flowing into a function call expectation.
            (_, TypeData::Func { .. }) => {
                self.conflicts.push(TypeConflict {
                    lhs,
                    rhs,
                    span,
                    origin_span,
                    source_var: None,
                    reason: ConflictReason::NotCallable,
                });
            }

            // Promise built-in prototype methods (`then`, `catch`, `finally`).
            (TypeData::Promise(inner), TypeData::Object { fields, .. }) => {
                for (name, rhs_ty) in fields {
                    if let Some(member_ty) = self.builtin_promise_member(inner, &name, rhs_ty, span)
                    {
                        self.constrain(member_ty, rhs_ty, span);
                    } else {
                        let undef = self.arena.undefined();
                        self.constrain(undef, rhs_ty, span);
                    }
                }
            }

            // Array built-in prototype properties (`length`, `map`, `filter`, `find`, `join`, etc.).
            (TypeData::Array(elem), TypeData::Object { fields, .. }) => {
                for (name, rhs_ty) in fields {
                    if let Some(member_ty) = self.builtin_array_member(elem, &name, rhs_ty, span) {
                        self.constrain(member_ty, rhs_ty, span);
                    } else {
                        let undef = self.arena.undefined();
                        self.constrain(undef, rhs_ty, span);
                    }
                }
            }

            // String / Number / Boolean prototype members vs. guaranteed-crashing null/undefined.
            (TypeData::Prim(prim), TypeData::Object { fields, .. }) => {
                for (name, rhs_ty) in fields {
                    if let Some(member_ty) = self.builtin_prim_member(prim, &name) {
                        self.constrain(member_ty, rhs_ty, span);
                    } else if matches!(prim, crate::Prim::Null | crate::Prim::Undefined) {
                        self.conflicts.push(TypeConflict {
                            lhs,
                            rhs,
                            span,
                            origin_span,
                            source_var: None,
                            reason: ConflictReason::InvalidPropertyAccess { property: name },
                        });
                    } else {
                        // In JavaScript, reading a missing property on a non-nullish primitive
                        // evaluates to `undefined` without throwing. Flowing `undefined` catches
                        // real downstream crashes (e.g. calling `(123).toUpperCase()`) while keeping
                        // idiomatic duck-typing (`if (x && x.isStackTrace)`) free of false positives.
                        let undef = self.arena.undefined();
                        self.constrain_with_origin(undef, rhs_ty, span, origin_span);
                    }
                }
            }

            (TypeData::LiteralStr(_), TypeData::Object { fields, .. }) => {
                for (name, rhs_ty) in fields {
                    if let Some(member_ty) = self.builtin_prim_member(crate::Prim::String, &name) {
                        self.constrain(member_ty, rhs_ty, span);
                    } else {
                        let undef = self.arena.undefined();
                        self.constrain_with_origin(undef, rhs_ty, span, origin_span);
                    }
                }
            }

            (TypeData::LiteralBool(_), TypeData::Object { fields, .. }) => {
                for (name, rhs_ty) in fields {
                    if let Some(member_ty) = self.builtin_prim_member(crate::Prim::Boolean, &name) {
                        self.constrain(member_ty, rhs_ty, span);
                    } else {
                        let undef = self.arena.undefined();
                        self.constrain_with_origin(undef, rhs_ty, span, origin_span);
                    }
                }
            }

            (TypeData::LiteralNum(_), TypeData::Object { fields, .. }) => {
                for (name, rhs_ty) in fields {
                    if let Some(member_ty) = self.builtin_prim_member(crate::Prim::Number, &name) {
                        self.constrain(member_ty, rhs_ty, span);
                    } else {
                        let undef = self.arena.undefined();
                        self.constrain_with_origin(undef, rhs_ty, span, origin_span);
                    }
                }
            }

            // Any other concrete mismatch.
            _ => {
                self.conflicts.push(TypeConflict {
                    lhs,
                    rhs,
                    span,
                    origin_span,
                    source_var: None,
                    reason: ConflictReason::IncompatibleTypes,
                });
            }
        }
    }

    /// Instantiate a polymorphic [`TypeScheme`] at `at_level`, cloning every generalized
    /// type variable (`var.level > scheme.level`) into fresh independent variables and
    /// cloning any deferred constraints attached to those variables.
    ///
    /// Cycle-safe via `copies: HashMap<VarId, TypeId>`.
    pub fn instantiate(&mut self, scheme: TypeScheme, at_level: u32) -> TypeId {
        let mut copies = HashMap::new();
        let mut ty_cache = HashMap::new();
        let instantiated = self.instantiate_rec(
            scheme.body,
            scheme.level,
            at_level,
            &mut copies,
            &mut ty_cache,
        );

        // Clone any deferred constraints transitively attached to variables instantiated in this scheme.
        let mut cloned_deferred = HashSet::new();
        loop {
            if self.deferred.len() >= MAX_DEFERRED_CONSTRAINTS {
                break;
            }
            let mut next_indices = Vec::new();
            for orig_var in copies.keys() {
                if let Some(idxs) = self.var_watchers.get(orig_var) {
                    for &idx in idxs {
                        if !cloned_deferred.contains(&idx) && !next_indices.contains(&idx) {
                            next_indices.push(idx);
                        }
                    }
                }
            }
            if next_indices.is_empty() {
                break;
            }
            next_indices.sort_unstable();
            for idx in next_indices {
                if self.deferred.len() >= MAX_DEFERRED_CONSTRAINTS {
                    break;
                }
                cloned_deferred.insert(idx);
                if let Some(c) = self.deferred.get(idx).cloned() {
                    match c {
                        DeferredConstraint::Add {
                            lhs,
                            rhs,
                            out,
                            span,
                        } => {
                            let new_lhs = self.instantiate_rec(
                                lhs,
                                scheme.level,
                                at_level,
                                &mut copies,
                                &mut ty_cache,
                            );
                            let new_rhs = self.instantiate_rec(
                                rhs,
                                scheme.level,
                                at_level,
                                &mut copies,
                                &mut ty_cache,
                            );
                            let new_out = self.instantiate_rec(
                                out,
                                scheme.level,
                                at_level,
                                &mut copies,
                                &mut ty_cache,
                            );
                            self.add_deferred_add(new_lhs, new_rhs, new_out, span);
                        }
                        DeferredConstraint::GetProp {
                            base,
                            key,
                            out,
                            span,
                        } => {
                            let new_base = self.instantiate_rec(
                                base,
                                scheme.level,
                                at_level,
                                &mut copies,
                                &mut ty_cache,
                            );
                            let new_key = self.instantiate_rec(
                                key,
                                scheme.level,
                                at_level,
                                &mut copies,
                                &mut ty_cache,
                            );
                            let new_out = self.instantiate_rec(
                                out,
                                scheme.level,
                                at_level,
                                &mut copies,
                                &mut ty_cache,
                            );
                            self.add_deferred_get_prop(new_base, new_key, new_out, span);
                        }
                        DeferredConstraint::CorrelatedCall {
                            table,
                            source,
                            key_prop,
                            val_prop,
                            out,
                            span,
                        } => {
                            let new_table = self.instantiate_rec(
                                table,
                                scheme.level,
                                at_level,
                                &mut copies,
                                &mut ty_cache,
                            );
                            let new_source = self.instantiate_rec(
                                source,
                                scheme.level,
                                at_level,
                                &mut copies,
                                &mut ty_cache,
                            );
                            let new_out = self.instantiate_rec(
                                out,
                                scheme.level,
                                at_level,
                                &mut copies,
                                &mut ty_cache,
                            );
                            self.add_deferred_correlated_call(
                                new_table, new_source, key_prop, val_prop, new_out, span,
                            );
                        }
                        DeferredConstraint::WriteProp {
                            base,
                            prop,
                            value,
                            span,
                        } => {
                            let new_base = self.instantiate_rec(
                                base,
                                scheme.level,
                                at_level,
                                &mut copies,
                                &mut ty_cache,
                            );
                            let new_val = self.instantiate_rec(
                                value,
                                scheme.level,
                                at_level,
                                &mut copies,
                                &mut ty_cache,
                            );
                            self.add_deferred_write_prop(new_base, prop, new_val, span);
                        }
                        DeferredConstraint::ArrayPush { array, elem, span } => {
                            let new_arr = self.instantiate_rec(
                                array,
                                scheme.level,
                                at_level,
                                &mut copies,
                                &mut ty_cache,
                            );
                            let new_elem = self.instantiate_rec(
                                elem,
                                scheme.level,
                                at_level,
                                &mut copies,
                                &mut ty_cache,
                            );
                            self.add_deferred_array_push(new_arr, new_elem, span);
                        }
                        DeferredConstraint::DefaultParam {
                            src,
                            default,
                            out,
                            span,
                        } => {
                            let new_src = self.instantiate_rec(
                                src,
                                scheme.level,
                                at_level,
                                &mut copies,
                                &mut ty_cache,
                            );
                            let new_default = self.instantiate_rec(
                                default,
                                scheme.level,
                                at_level,
                                &mut copies,
                                &mut ty_cache,
                            );
                            let new_out = self.instantiate_rec(
                                out,
                                scheme.level,
                                at_level,
                                &mut copies,
                                &mut ty_cache,
                            );
                            self.add_deferred_default_param(new_src, new_default, new_out, span);
                        }
                        DeferredConstraint::GuardFilter {
                            src,
                            guard,
                            out,
                            span,
                        } => {
                            let new_src = self.instantiate_rec(
                                src,
                                scheme.level,
                                at_level,
                                &mut copies,
                                &mut ty_cache,
                            );
                            let new_out = self.instantiate_rec(
                                out,
                                scheme.level,
                                at_level,
                                &mut copies,
                                &mut ty_cache,
                            );
                            self.add_deferred_guard_filter(new_src, guard, new_out, span);
                        }
                        DeferredConstraint::ConditionalFlow {
                            scrutinee,
                            guard,
                            then_ty,
                            else_ty,
                            out,
                            span,
                        } => {
                            let new_scrutinee = self.instantiate_rec(
                                scrutinee,
                                scheme.level,
                                at_level,
                                &mut copies,
                                &mut ty_cache,
                            );
                            let new_then = self.instantiate_rec(
                                then_ty,
                                scheme.level,
                                at_level,
                                &mut copies,
                                &mut ty_cache,
                            );
                            let new_else = self.instantiate_rec(
                                else_ty,
                                scheme.level,
                                at_level,
                                &mut copies,
                                &mut ty_cache,
                            );
                            let new_out = self.instantiate_rec(
                                out,
                                scheme.level,
                                at_level,
                                &mut copies,
                                &mut ty_cache,
                            );
                            self.add_deferred_conditional_flow(
                                new_scrutinee,
                                guard,
                                new_then,
                                new_else,
                                new_out,
                                span,
                            );
                        }
                        DeferredConstraint::ConditionalFlowMulti {
                            guards,
                            then_ty,
                            else_ty,
                            out,
                            span,
                        } => {
                            let new_guards: Vec<(TypeId, GuardKind)> = guards
                                .iter()
                                .map(|&(sc, ref g)| {
                                    (
                                        self.instantiate_rec(
                                            sc,
                                            scheme.level,
                                            at_level,
                                            &mut copies,
                                            &mut ty_cache,
                                        ),
                                        g.clone(),
                                    )
                                })
                                .collect();
                            let new_then = self.instantiate_rec(
                                then_ty,
                                scheme.level,
                                at_level,
                                &mut copies,
                                &mut ty_cache,
                            );
                            let new_else = self.instantiate_rec(
                                else_ty,
                                scheme.level,
                                at_level,
                                &mut copies,
                                &mut ty_cache,
                            );
                            let new_out = self.instantiate_rec(
                                out,
                                scheme.level,
                                at_level,
                                &mut copies,
                                &mut ty_cache,
                            );
                            self.add_deferred_conditional_flow_multi(
                                new_guards, new_then, new_else, new_out, span,
                            );
                        }
                    }
                }
            }
        }

        instantiated
    }

    fn instantiate_rec(
        &mut self,
        ty: TypeId,
        scheme_level: u32,
        at_level: u32,
        copies: &mut HashMap<VarId, TypeId>,
        ty_cache: &mut HashMap<TypeId, TypeId>,
    ) -> TypeId {
        if let Some(&cached) = ty_cache.get(&ty) {
            return cached;
        }
        let result = match self.arena.get(ty).clone() {
            TypeData::Var(v) => {
                if self.arena.var(v).level <= scheme_level {
                    ty
                } else if let Some(&existing) = copies.get(&v) {
                    existing
                } else if copies.len() >= MAX_INSTANTIATE_VARS
                    || self.arena.len() >= MAX_SOLVER_ARENA_NODES
                {
                    ty
                } else {
                    let origin = self.arena.var(v).origin;
                    let (new_var, new_ty) = self.arena.fresh_var(at_level, origin);
                    copies.insert(v, new_ty);
                    ty_cache.insert(ty, new_ty);

                    let lowers = self.arena.var(v).lower_bounds.clone();
                    let lower_origins = self.arena.var(v).lower_origins.clone();
                    let uppers = self.arena.var(v).upper_bounds.clone();

                    let new_lowers: Vec<TypeId> = lowers
                        .into_iter()
                        .map(|lb| {
                            self.instantiate_rec(lb, scheme_level, at_level, copies, ty_cache)
                        })
                        .collect();
                    let new_uppers: Vec<TypeId> = uppers
                        .into_iter()
                        .map(|ub| {
                            self.instantiate_rec(ub, scheme_level, at_level, copies, ty_cache)
                        })
                        .collect();

                    for &ub in &new_uppers {
                        if let TypeData::Var(ub_v) = *self.arena.get(ub) {
                            self.record_var_incoming(new_var, ub_v);
                        }
                    }

                    let state = self.arena.var_mut(new_var);
                    state.lower_bounds = new_lowers;
                    state.lower_origins = lower_origins;
                    state.upper_bounds = new_uppers;
                    return new_ty;
                }
            }
            TypeData::Promise(inner) => {
                let new_inner =
                    self.instantiate_rec(inner, scheme_level, at_level, copies, ty_cache);
                if new_inner == inner {
                    ty
                } else {
                    self.arena.promise(new_inner)
                }
            }
            TypeData::Array(elem) => {
                let new_elem = self.instantiate_rec(elem, scheme_level, at_level, copies, ty_cache);
                if new_elem == elem {
                    ty
                } else {
                    self.arena.array(new_elem)
                }
            }
            TypeData::Object {
                fields,
                open,
                class_id,
            } => {
                let mut changed = false;
                let mut new_fields = BTreeMap::new();
                for (k, v) in fields {
                    let nv = self.instantiate_rec(v, scheme_level, at_level, copies, ty_cache);
                    if nv != v {
                        changed = true;
                    }
                    new_fields.insert(k, nv);
                }
                if changed {
                    self.arena.alloc(TypeData::Object {
                        fields: new_fields,
                        open,
                        class_id,
                    })
                } else {
                    ty
                }
            }
            TypeData::Func {
                this_ty,
                params,
                rest,
                ret,
            } => {
                let mut changed = false;
                let new_this = this_ty.map(|t| {
                    let nt = self.instantiate_rec(t, scheme_level, at_level, copies, ty_cache);
                    if nt != t {
                        changed = true;
                    }
                    nt
                });
                let new_params: Vec<TypeId> = params
                    .into_iter()
                    .map(|p| {
                        let np = self.instantiate_rec(p, scheme_level, at_level, copies, ty_cache);
                        if np != p {
                            changed = true;
                        }
                        np
                    })
                    .collect();
                let new_rest = rest.map(|r| {
                    let nr = self.instantiate_rec(r, scheme_level, at_level, copies, ty_cache);
                    if nr != r {
                        changed = true;
                    }
                    nr
                });
                let new_ret = self.instantiate_rec(ret, scheme_level, at_level, copies, ty_cache);
                if changed || new_ret != ret {
                    self.arena
                        .func_full(new_this, new_params, new_rest, new_ret)
                } else {
                    ty
                }
            }
            TypeData::Union(ms) => {
                let mut changed = false;
                let new_ms: Vec<TypeId> = ms
                    .into_iter()
                    .map(|m| {
                        let nm = self.instantiate_rec(m, scheme_level, at_level, copies, ty_cache);
                        if nm != m {
                            changed = true;
                        }
                        nm
                    })
                    .collect();
                if changed {
                    self.arena.union(new_ms)
                } else {
                    ty
                }
            }
            TypeData::Inter(ms) => {
                let mut changed = false;
                let new_ms: Vec<TypeId> = ms
                    .into_iter()
                    .map(|m| {
                        let nm = self.instantiate_rec(m, scheme_level, at_level, copies, ty_cache);
                        if nm != m {
                            changed = true;
                        }
                        nm
                    })
                    .collect();
                if changed {
                    self.arena.inter(new_ms)
                } else {
                    ty
                }
            }
            TypeData::Prim(_)
            | TypeData::LiteralStr(_)
            | TypeData::LiteralBool(_)
            | TypeData::LiteralNum(_)
            | TypeData::Unknown
            | TypeData::Dynamic
            | TypeData::Never
            | TypeData::Error => ty,
        };
        ty_cache.insert(ty, result);
        result
    }

    /// Extrude a type to `target_level` following Simple-sub (Parreaux, ICFP 2020, §3.3),
    /// ensuring inner-level polymorphic variables never escape into outer-level bounds.
    ///
    /// Memoizes `(TypeId, Polarity)` so shared DAG nodes are visited at most once (O(V+E)).
    fn extrude(
        &mut self,
        ty: TypeId,
        pol: Polarity,
        target_level: u32,
        cache: &mut HashMap<(TypeId, Polarity), TypeId>,
    ) -> TypeId {
        if let Some(&existing) = cache.get(&(ty, pol)) {
            return existing;
        }
        if self.arena.len() >= MAX_SOLVER_ARENA_NODES {
            return ty;
        }

        let result = match self.arena.get(ty).clone() {
            TypeData::Var(v) => {
                if self.arena.var(v).level <= target_level {
                    ty
                } else {
                    let origin = self.arena.var(v).origin;
                    let (new_var, new_ty) = self.arena.fresh_var(target_level, origin);
                    cache.insert((ty, pol), new_ty);

                    match pol {
                        Polarity::Positive => {
                            self.arena.var_mut(v).upper_bounds.push(new_ty);
                            let lowers = self.arena.var(v).lower_bounds.clone();
                            let lower_origins = self.arena.var(v).lower_origins.clone();
                            let extruded_lowers: Vec<TypeId> = lowers
                                .into_iter()
                                .map(|lb| self.extrude(lb, pol, target_level, cache))
                                .collect();
                            let state = self.arena.var_mut(new_var);
                            state.lower_bounds = extruded_lowers;
                            state.lower_origins = lower_origins;
                        }
                        Polarity::Negative => {
                            let state = self.arena.var_mut(v);
                            state.lower_bounds.push(new_ty);
                            state.lower_origins.push(origin);
                            let uppers = self.arena.var(v).upper_bounds.clone();
                            let extruded_uppers: Vec<TypeId> = uppers
                                .into_iter()
                                .map(|ub| self.extrude(ub, pol, target_level, cache))
                                .collect();
                            self.arena.var_mut(new_var).upper_bounds = extruded_uppers;
                            self.wake_watchers(v);
                        }
                    }
                    return new_ty;
                }
            }
            TypeData::Promise(inner) => {
                let new_inner = self.extrude(inner, pol, target_level, cache);
                if new_inner == inner {
                    ty
                } else {
                    self.arena.promise(new_inner)
                }
            }
            TypeData::Array(elem) => {
                let new_elem = self.extrude(elem, pol, target_level, cache);
                if new_elem == elem {
                    ty
                } else {
                    self.arena.array(new_elem)
                }
            }
            TypeData::Object {
                fields,
                open,
                class_id,
            } => {
                let mut changed = false;
                let mut new_fields = BTreeMap::new();
                for (k, v) in fields {
                    let nv = self.extrude(v, pol, target_level, cache);
                    if nv != v {
                        changed = true;
                    }
                    new_fields.insert(k, nv);
                }
                if changed {
                    self.arena.alloc(TypeData::Object {
                        fields: new_fields,
                        open,
                        class_id,
                    })
                } else {
                    ty
                }
            }
            TypeData::Func {
                this_ty,
                params,
                rest,
                ret,
            } => {
                let mut changed = false;
                let new_this = this_ty.map(|t| {
                    let nt = self.extrude(t, pol.flip(), target_level, cache);
                    if nt != t {
                        changed = true;
                    }
                    nt
                });
                let new_params: Vec<TypeId> = params
                    .into_iter()
                    .map(|p| {
                        let np = self.extrude(p, pol.flip(), target_level, cache);
                        if np != p {
                            changed = true;
                        }
                        np
                    })
                    .collect();
                let new_rest = rest.map(|r| {
                    let nr = self.extrude(r, pol.flip(), target_level, cache);
                    if nr != r {
                        changed = true;
                    }
                    nr
                });
                let new_ret = self.extrude(ret, pol, target_level, cache);
                if changed || new_ret != ret {
                    self.arena
                        .func_full(new_this, new_params, new_rest, new_ret)
                } else {
                    ty
                }
            }
            TypeData::Union(ms) => {
                let mut changed = false;
                let new_ms: Vec<TypeId> = ms
                    .into_iter()
                    .map(|m| {
                        let nm = self.extrude(m, pol, target_level, cache);
                        if nm != m {
                            changed = true;
                        }
                        nm
                    })
                    .collect();
                if changed {
                    self.arena.union(new_ms)
                } else {
                    ty
                }
            }
            TypeData::Inter(ms) => {
                let mut changed = false;
                let new_ms: Vec<TypeId> = ms
                    .into_iter()
                    .map(|m| {
                        let nm = self.extrude(m, pol, target_level, cache);
                        if nm != m {
                            changed = true;
                        }
                        nm
                    })
                    .collect();
                if changed {
                    self.arena.inter(new_ms)
                } else {
                    ty
                }
            }
            TypeData::Prim(_)
            | TypeData::LiteralStr(_)
            | TypeData::LiteralBool(_)
            | TypeData::LiteralNum(_)
            | TypeData::Unknown
            | TypeData::Dynamic
            | TypeData::Never
            | TypeData::Error => ty,
        };
        cache.insert((ty, pol), result);
        result
    }

    fn builtin_prim_member(&mut self, prim: crate::Prim, name: &str) -> Option<TypeId> {
        use crate::Prim;
        let unknown = self.arena.unknown();
        match prim {
            Prim::String => match name {
                "length" => Some(self.arena.number()),
                "toUpperCase" | "toLowerCase" | "toLocaleUpperCase" | "toLocaleLowerCase"
                | "trim" | "trimStart" | "trimEnd" | "trimLeft" | "trimRight" | "slice"
                | "substring" | "substr" | "replace" | "replaceAll" | "concat" | "repeat"
                | "padStart" | "padEnd" | "charAt" | "normalize" | "toWellFormed" | "toString"
                | "valueOf" => {
                    let s = self.arena.string();
                    Some(self.arena.func_with_rest(vec![], Some(unknown), s))
                }
                "at" => {
                    let s = self.arena.string();
                    let u = self.arena.undefined();
                    let res = self.arena.union(vec![s, u]);
                    Some(self.arena.func_with_rest(vec![], Some(unknown), res))
                }
                "split" => {
                    let s = self.arena.string();
                    let arr = self.arena.array(s);
                    Some(self.arena.func_with_rest(vec![], Some(unknown), arr))
                }
                "match" => {
                    let s = self.arena.string();
                    let arr = self.arena.array(s);
                    let null_ty = self.arena.null();
                    let res = self.arena.union(vec![arr, null_ty]);
                    Some(self.arena.func_with_rest(vec![], Some(unknown), res))
                }
                "matchAll" => {
                    let s = self.arena.string();
                    let arr = self.arena.array(s);
                    let arr2 = self.arena.array(arr);
                    Some(self.arena.func_with_rest(vec![], Some(unknown), arr2))
                }
                "includes" | "startsWith" | "endsWith" | "isWellFormed" => {
                    let b = self.arena.boolean();
                    Some(self.arena.func_with_rest(vec![], Some(unknown), b))
                }
                "indexOf" | "lastIndexOf" | "search" | "charCodeAt" | "codePointAt"
                | "localeCompare" => {
                    let n = self.arena.number();
                    Some(self.arena.func_with_rest(vec![], Some(unknown), n))
                }
                _ => None,
            },
            Prim::Number => match name {
                "toFixed" | "toExponential" | "toPrecision" | "toString" | "toLocaleString" => {
                    let s = self.arena.string();
                    Some(self.arena.func_with_rest(vec![], Some(unknown), s))
                }
                "valueOf" => {
                    let n = self.arena.number();
                    Some(self.arena.func(vec![], n))
                }
                _ => None,
            },
            Prim::Boolean => match name {
                "toString" => {
                    let s = self.arena.string();
                    Some(self.arena.func(vec![], s))
                }
                "valueOf" => {
                    let b = self.arena.boolean();
                    Some(self.arena.func(vec![], b))
                }
                _ => None,
            },
            Prim::BigInt => match name {
                "toString" | "toLocaleString" => {
                    let s = self.arena.string();
                    Some(self.arena.func_with_rest(vec![], Some(unknown), s))
                }
                "valueOf" => {
                    let bi = self.arena.bigint();
                    Some(self.arena.func(vec![], bi))
                }
                _ => None,
            },
            Prim::Symbol => match name {
                "description" => {
                    let s = self.arena.string();
                    let u = self.arena.undefined();
                    Some(self.arena.union(vec![s, u]))
                }
                "toString" => {
                    let s = self.arena.string();
                    Some(self.arena.func(vec![], s))
                }
                _ => None,
            },
            // `null` and `undefined` NEVER have properties — guaranteed TypeError in JS!
            Prim::Null | Prim::Undefined => None,
        }
    }

    fn builtin_promise_member(
        &mut self,
        inner: TypeId,
        name: &str,
        rhs_ty: TypeId,
        span: Span,
    ) -> Option<TypeId> {
        let unknown = self.arena.unknown();
        let undef = self.arena.undefined();
        let null_ty = self.arena.null();
        let level = self.arena.type_level(rhs_ty);
        match name {
            "then" => {
                let (_, next_val) = self.arena.fresh_var(level, span);
                let on_fulfilled_fn = self.arena.func(vec![inner], next_val);
                let on_fulfilled = self.arena.union(vec![on_fulfilled_fn, undef, null_ty]);
                let on_rejected_fn = self.arena.func(vec![unknown], next_val);
                let on_rejected = self.arena.union(vec![on_rejected_fn, undef, null_ty]);
                let out_promise = self.arena.promise(next_val);
                Some(
                    self.arena
                        .func(vec![on_fulfilled, on_rejected], out_promise),
                )
            }
            "catch" => {
                let (_, fallback) = self.arena.fresh_var(level, span);
                let on_rejected_fn = self.arena.func(vec![unknown], fallback);
                let on_rejected = self.arena.union(vec![on_rejected_fn, undef, null_ty]);
                let merged = self.arena.union(vec![inner, fallback]);
                let out_promise = self.arena.promise(merged);
                Some(self.arena.func(vec![on_rejected], out_promise))
            }
            "finally" => {
                let cb_fn = self.arena.func(vec![], unknown);
                let cb = self.arena.union(vec![cb_fn, undef, null_ty]);
                let out_promise = self.arena.promise(inner);
                Some(self.arena.func(vec![cb], out_promise))
            }
            _ => None,
        }
    }

    fn builtin_array_member(
        &mut self,
        elem: TypeId,
        name: &str,
        rhs_ty: TypeId,
        span: Span,
    ) -> Option<TypeId> {
        let unknown = self.arena.unknown();
        let num = self.arena.number();
        let arr_self = self.arena.array(elem);
        let level = self.arena.type_level(rhs_ty);
        match name {
            "length" => Some(num),
            "join" | "toString" | "toLocaleString" => {
                let s = self.arena.string();
                Some(self.arena.func_with_rest(vec![], Some(unknown), s))
            }
            "includes" => {
                let b = self.arena.boolean();
                Some(self.arena.func_with_rest(vec![], Some(unknown), b))
            }
            "indexOf" | "lastIndexOf" | "push" | "unshift" => {
                Some(self.arena.func_with_rest(vec![], Some(unknown), num))
            }
            "pop" | "shift" => {
                let u = self.arena.undefined();
                let res = self.arena.union(vec![elem, u]);
                Some(self.arena.func(vec![], res))
            }
            "at" => {
                let u = self.arena.undefined();
                let res = self.arena.union(vec![elem, u]);
                Some(self.arena.func_with_rest(vec![], Some(unknown), res))
            }
            "slice" | "splice" | "concat" | "reverse" | "sort" | "fill" | "copyWithin"
            | "toReversed" | "toSorted" | "toSpliced" | "with" => {
                Some(self.arena.func_with_rest(vec![], Some(unknown), arr_self))
            }
            "flat" => {
                let flat_arr = self.arena.array(unknown);
                Some(self.arena.func_with_rest(vec![], Some(unknown), flat_arr))
            }
            "flatMap" => {
                let cb = self.arena.func(vec![elem, num, arr_self], unknown);
                let out_arr = self.arena.array(unknown);
                Some(self.arena.func(vec![cb], out_arr))
            }
            "reduce" | "reduceRight" => {
                Some(self.arena.func_with_rest(vec![], Some(unknown), unknown))
            }
            "map" => {
                let (_, mapped_elem) = self.arena.fresh_var(level, span);
                let cb = self.arena.func(vec![elem, num, arr_self], mapped_elem);
                let out_arr = self.arena.array(mapped_elem);
                Some(self.arena.func(vec![cb], out_arr))
            }
            "filter" => {
                let cb = self.arena.func(vec![elem, num, arr_self], unknown);
                Some(self.arena.func(vec![cb], arr_self))
            }
            "find" | "findLast" => {
                let cb = self.arena.func(vec![elem, num, arr_self], unknown);
                let u = self.arena.undefined();
                let res = self.arena.union(vec![elem, u]);
                Some(self.arena.func(vec![cb], res))
            }
            "findIndex" | "findLastIndex" => {
                let cb = self.arena.func(vec![elem, num, arr_self], unknown);
                Some(self.arena.func(vec![cb], num))
            }
            "forEach" => {
                let cb = self.arena.func(vec![elem, num, arr_self], unknown);
                let u = self.arena.undefined();
                Some(self.arena.func(vec![cb], u))
            }
            "some" | "every" => {
                let cb = self.arena.func(vec![elem, num, arr_self], unknown);
                let b = self.arena.boolean();
                Some(self.arena.func(vec![cb], b))
            }
            "keys" => {
                let num_arr = self.arena.array(num);
                Some(self.arena.func(vec![], num_arr))
            }
            "values" => Some(self.arena.func(vec![], arr_self)),
            "entries" => {
                let pair_elem = self.arena.union(vec![num, elem]);
                let pair_arr = self.arena.array(pair_elem);
                let out = self.arena.array(pair_arr);
                Some(self.arena.func(vec![], out))
            }
            "constructor" => Some(self.arena.func_with_rest(vec![], Some(unknown), arr_self)),
            _ => None,
        }
    }

    fn is_member_compatible_with_consumer(&self, lhs: TypeId, rhs: TypeId) -> bool {
        let mut visited = Vec::new();
        self.is_member_compatible_rec(lhs, rhs, &mut visited)
    }

    fn is_member_compatible_rec(
        &self,
        lhs: TypeId,
        rhs: TypeId,
        visited: &mut Vec<TypeId>,
    ) -> bool {
        if visited.contains(&lhs) {
            return true;
        }
        visited.push(lhs);
        match (self.arena.get(lhs), self.arena.get(rhs)) {
            (TypeData::Unknown | TypeData::Dynamic | TypeData::Error, _) => true,
            (TypeData::Never, _) => false,
            (TypeData::Var(v), _) => {
                let lowers = &self.arena.var(*v).lower_bounds;
                lowers.is_empty()
                    || lowers
                        .iter()
                        .any(|&lb| self.is_member_compatible_rec(lb, rhs, visited))
            }
            (TypeData::Union(ms), _) => ms
                .iter()
                .any(|&m| self.is_member_compatible_rec(m, rhs, visited)),
            (TypeData::Func { .. }, TypeData::Func { .. }) => true,
            (_, TypeData::Func { .. }) => false,
            (
                TypeData::Object { .. } | TypeData::Array(_) | TypeData::Promise(_),
                TypeData::Object { .. },
            ) => true,
            (TypeData::Prim(prim), TypeData::Object { fields, .. }) => fields
                .keys()
                .all(|k| self.has_builtin_prim_member(*prim, k)),
            (TypeData::LiteralStr(_), TypeData::Object { fields, .. }) => fields
                .keys()
                .all(|k| self.has_builtin_prim_member(crate::Prim::String, k)),
            (TypeData::LiteralBool(_), TypeData::Object { fields, .. }) => fields
                .keys()
                .all(|k| self.has_builtin_prim_member(crate::Prim::Boolean, k)),
            (TypeData::LiteralNum(_), TypeData::Object { fields, .. }) => fields
                .keys()
                .all(|k| self.has_builtin_prim_member(crate::Prim::Number, k)),
            _ => self.is_structurally_compatible(lhs, rhs),
        }
    }

    fn object_proto_method_type(&mut self, prop: &str) -> Option<TypeId> {
        let unk = self.arena.unknown();
        match prop {
            "toString" | "toLocaleString" => {
                let str_ty = self.arena.string();
                Some(self.arena.func(vec![], str_ty))
            }
            "hasOwnProperty" | "isPrototypeOf" | "propertyIsEnumerable" => {
                let bool_ty = self.arena.boolean();
                Some(self.arena.func(vec![unk], bool_ty))
            }
            "valueOf" => Some(self.arena.func(vec![], unk)),
            "constructor" => Some(self.arena.func_with_rest(vec![], Some(unk), unk)),
            _ => None,
        }
    }

    fn has_builtin_prim_member(&self, prim: crate::Prim, name: &str) -> bool {
        use crate::Prim;
        match prim {
            Prim::String => matches!(
                name,
                "length"
                    | "toUpperCase"
                    | "toLowerCase"
                    | "toLocaleUpperCase"
                    | "toLocaleLowerCase"
                    | "trim"
                    | "trimStart"
                    | "trimEnd"
                    | "trimLeft"
                    | "trimRight"
                    | "slice"
                    | "substring"
                    | "substr"
                    | "replace"
                    | "replaceAll"
                    | "concat"
                    | "repeat"
                    | "padStart"
                    | "padEnd"
                    | "charAt"
                    | "at"
                    | "normalize"
                    | "toWellFormed"
                    | "isWellFormed"
                    | "toString"
                    | "valueOf"
                    | "split"
                    | "match"
                    | "matchAll"
                    | "search"
                    | "includes"
                    | "startsWith"
                    | "endsWith"
                    | "indexOf"
                    | "lastIndexOf"
                    | "charCodeAt"
                    | "codePointAt"
                    | "localeCompare"
            ),
            Prim::Number => matches!(
                name,
                "toFixed"
                    | "toExponential"
                    | "toPrecision"
                    | "toString"
                    | "toLocaleString"
                    | "valueOf"
            ),
            Prim::Boolean => matches!(name, "toString" | "valueOf"),
            Prim::BigInt => matches!(name, "toString" | "toLocaleString" | "valueOf"),
            Prim::Symbol => matches!(name, "description" | "toString"),
            Prim::Null | Prim::Undefined => false,
        }
    }

    fn is_structurally_compatible(&self, lhs: TypeId, rhs: TypeId) -> bool {
        if lhs == rhs {
            return true;
        }
        match (self.arena.get(lhs), self.arena.get(rhs)) {
            (TypeData::Var(_), _)
            | (_, TypeData::Var(_))
            | (TypeData::Never, _)
            | (_, TypeData::Unknown)
            | (TypeData::Dynamic, _)
            | (_, TypeData::Dynamic)
            | (TypeData::Error, _)
            | (_, TypeData::Error)
            | (TypeData::Unknown, _) => true,
            (TypeData::Prim(a), TypeData::Prim(b)) => a == b,
            (TypeData::LiteralStr(a), TypeData::LiteralStr(b)) => a == b,
            (TypeData::LiteralStr(_), TypeData::Prim(crate::Prim::String)) => true,
            (TypeData::LiteralBool(a), TypeData::LiteralBool(b)) => a == b,
            (TypeData::LiteralBool(_), TypeData::Prim(crate::Prim::Boolean)) => true,
            (TypeData::LiteralNum(a), TypeData::LiteralNum(b)) => a == b,
            (TypeData::LiteralNum(_), TypeData::Prim(crate::Prim::Number)) => true,
            (TypeData::Array(_), TypeData::Array(_)) => true,
            (TypeData::Promise(_), TypeData::Promise(_)) => true,
            (TypeData::Object { .. }, TypeData::Object { .. }) => true,
            (TypeData::Func { .. }, TypeData::Func { .. }) => true,
            _ => false,
        }
    }
}

fn eval_guard_on_proto_func(guard: &GuardKind) -> GuardOutcome {
    match guard {
        GuardKind::Truthy
        | GuardKind::NonNullish
        | GuardKind::NotNull
        | GuardKind::NotUndefined => GuardOutcome::AlwaysTrue,
        GuardKind::Falsy | GuardKind::IsArray => GuardOutcome::AlwaysFalse,
        GuardKind::Typeof { tag, positive } => {
            let m = tag == "function";
            if if *positive { m } else { !m } {
                GuardOutcome::AlwaysTrue
            } else {
                GuardOutcome::AlwaysFalse
            }
        }
        GuardKind::EqualsStr { positive, .. } | GuardKind::EqualsBool { positive, .. } => {
            if *positive {
                GuardOutcome::AlwaysFalse
            } else {
                GuardOutcome::AlwaysTrue
            }
        }
        GuardKind::Not(inner) => eval_guard_on_proto_func(inner).negate(),
        GuardKind::And(a, b) => eval_guard_on_proto_func(a).and(eval_guard_on_proto_func(b)),
        GuardKind::HasProp(_) | GuardKind::Prop { .. } | GuardKind::InstanceOf(_) => {
            GuardOutcome::Either
        }
    }
}

fn is_object_proto_method(prop: &str) -> bool {
    matches!(
        prop,
        "toString"
            | "valueOf"
            | "hasOwnProperty"
            | "isPrototypeOf"
            | "propertyIsEnumerable"
            | "toLocaleString"
            | "constructor"
    )
}

fn is_builtin_array_prop(prop: &str) -> bool {
    matches!(
        prop,
        "length"
            | "push"
            | "pop"
            | "shift"
            | "unshift"
            | "map"
            | "filter"
            | "find"
            | "findLast"
            | "findIndex"
            | "findLastIndex"
            | "forEach"
            | "some"
            | "every"
            | "includes"
            | "indexOf"
            | "lastIndexOf"
            | "join"
            | "toString"
            | "toLocaleString"
            | "slice"
            | "concat"
            | "reduce"
            | "reduceRight"
            | "flat"
            | "flatMap"
            | "sort"
            | "reverse"
            | "splice"
            | "fill"
            | "copyWithin"
            | "toReversed"
            | "toSorted"
            | "toSpliced"
            | "with"
            | "keys"
            | "values"
            | "entries"
            | "at"
            | "constructor"
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Prim;

    #[test]
    fn polymorphic_wrap_isolates_call_sites() {
        let mut solver = Solver::new();
        let span = Span::new(0, 1);

        // `function wrap(x) { return [x]; }` at level 1, generalized at level 0.
        let (_, x_ty) = solver.arena.fresh_var(1, span);
        let arr_x = solver.arena.array(x_ty);
        let wrap_fn = solver.arena.func(vec![x_ty], arr_x);
        let wrap_scheme = TypeScheme {
            level: 0,
            body: wrap_fn,
        };

        // Call site A: wrap("hello")
        let inst_a = solver.instantiate(wrap_scheme, 0);
        let (ret_a_var, ret_a_ty) = solver.arena.fresh_var(0, span);
        let call_a = solver.arena.func(vec![solver.arena.string()], ret_a_ty);
        solver.constrain(inst_a, call_a, span);

        // Call site B: wrap(42)
        let inst_b = solver.instantiate(wrap_scheme, 0);
        let (ret_b_var, ret_b_ty) = solver.arena.fresh_var(0, span);
        let call_b = solver.arena.func(vec![solver.arena.number()], ret_b_ty);
        solver.constrain(inst_b, call_b, span);

        assert!(solver.conflicts().is_empty());

        // Inspect lower bounds: `ret_a` must ONLY see `Array(var_a)` with `String` lower bound,
        // completely unpolluted by `Number` from call site B.
        let ret_a_arr = solver.arena.var(ret_a_var).lower_bounds[0];
        let TypeData::Array(elem_a) = *solver.arena.get(ret_a_arr) else {
            panic!("expected Array for ret_a");
        };
        let TypeData::Var(elem_a_var) = *solver.arena.get(elem_a) else {
            panic!("expected Var inside Array for ret_a");
        };
        assert_eq!(
            solver.arena.var(elem_a_var).lower_bounds,
            vec![solver.arena.string()]
        );

        let ret_b_arr = solver.arena.var(ret_b_var).lower_bounds[0];
        let TypeData::Array(elem_b) = *solver.arena.get(ret_b_arr) else {
            panic!("expected Array for ret_b");
        };
        let TypeData::Var(elem_b_var) = *solver.arena.get(elem_b) else {
            panic!("expected Var inside Array for ret_b");
        };
        assert_eq!(
            solver.arena.var(elem_b_var).lower_bounds,
            vec![solver.arena.number()]
        );
    }

    #[test]
    fn terminates_on_cyclic_self_application_types() {
        let mut solver = Solver::new();
        let span = Span::new(0, 1);

        // Model `x => x(x)` where `x <: (x) => ret`.
        let (_, x_ty) = solver.arena.fresh_var(1, span);
        let (_, ret_ty) = solver.arena.fresh_var(1, span);
        let call_x = solver.arena.func(vec![x_ty], ret_ty);
        solver.constrain(x_ty, call_x, span);

        // Now apply `self` to itself: must terminate without stack overflow!
        let self_fn = solver.arena.func(vec![x_ty], ret_ty);
        let (_, out_ty) = solver.arena.fresh_var(0, span);
        let apply_self = solver.arena.func(vec![self_fn], out_ty);
        solver.constrain(self_fn, apply_self, span);

        assert!(solver.conflicts().is_empty());
    }

    #[test]
    fn records_conflict_when_calling_number() {
        let mut solver = Solver::new();
        let span = Span::new(10, 15);

        let (_, ret_ty) = solver.arena.fresh_var(0, span);
        let call_expect = solver.arena.func(vec![], ret_ty);
        solver.constrain(solver.arena.number(), call_expect, span);

        assert_eq!(solver.conflicts().len(), 1);
        assert_eq!(solver.conflicts()[0].reason, ConflictReason::NotCallable);
        assert_eq!(solver.conflicts()[0].span, span);
    }

    #[test]
    fn closed_object_missing_field_flows_undefined_and_catches_crash() {
        let mut solver = Solver::new();
        let span = Span::new(0, 5);

        // Consumer: `user => user.name.toUpperCase()`
        let (_, user_ty) = solver.arena.fresh_var(1, span);
        let (_, name_ty) = solver.arena.fresh_var(1, span);
        let (_, method_ty) = solver.arena.fresh_var(1, span);
        let (_, ret_ty) = solver.arena.fresh_var(1, span);

        let mut req_user = BTreeMap::new();
        req_user.insert("name".to_string(), name_ty);
        let open_user = solver.arena.object(req_user, true);
        solver.constrain(user_ty, open_user, span);

        let mut req_name = BTreeMap::new();
        req_name.insert("toUpperCase".to_string(), method_ty);
        let open_name = solver.arena.object(req_name, true);
        solver.constrain(name_ty, open_name, span);

        let call_method = solver.arena.func(vec![], ret_ty);
        solver.constrain(method_ty, call_method, span);

        // Passing closed `{}` flows `undefined` into `name_ty`, which conflicts with `.toUpperCase`.
        let empty_obj = solver.arena.object(BTreeMap::new(), false);
        solver.constrain(empty_obj, user_ty, span);

        assert_eq!(solver.conflicts().len(), 1);
        assert_eq!(
            solver.conflicts()[0].reason,
            ConflictReason::InvalidPropertyAccess {
                property: "toUpperCase".to_string()
            }
        );
        assert_eq!(
            solver.arena.get(solver.conflicts()[0].lhs),
            &TypeData::Prim(Prim::Undefined)
        );
    }

    #[test]
    fn extrusion_prevents_inner_variable_from_escaping_to_outer_level() {
        let mut solver = Solver::new();
        let span = Span::new(0, 1);

        let (outer_v, outer_ty) = solver.arena.fresh_var(0, span);
        let (_, inner_ty) = solver.arena.fresh_var(2, span);
        let inner_arr = solver.arena.array(inner_ty);

        solver.constrain(inner_arr, outer_ty, span);

        // Every lower bound recorded on `outer_v` must have level <= 0.
        for &lb in &solver.arena.var(outer_v).lower_bounds {
            assert_eq!(solver.arena.type_level(lb), 0);
        }
    }

    #[test]
    fn grafts_polymorphic_and_deferred_subgraph_losslessly_into_fresh_solver() {
        let mut src = Solver::new();
        let span = Span::new(5, 10);

        // Polymorphic `add(a, b) = a + b` with deferred `Add` constraint.
        let (_, a) = src.arena.fresh_var(1, span);
        let (_, b) = src.arena.fresh_var(1, span);
        let (_, out) = src.arena.fresh_var(1, span);
        src.add_deferred_add(a, b, out, span);
        let add_fn = src.arena.func(vec![a, b], out);

        // Cyclic self-referential variable to verify cycle safety during grafting.
        let (_, cyc) = src.arena.fresh_var(1, span);
        let cyc_arr = src.arena.array(cyc);
        src.constrain(cyc_arr, cyc, span);

        // Graft both into a clean destination solver (clearing cross-file origins).
        let mut dst = Solver::new();
        let mut map = GraftMap::new();
        let dst_add = dst.graft_type(&src, add_fn, &mut map, true);
        let dst_cyc = dst.graft_type(&src, cyc, &mut map, true);
        dst.finish_graft(&src, &mut map, true);

        // Verify `dst_add` instantiates independently for numbers and strings!
        let scheme = TypeScheme {
            level: 0,
            body: dst_add,
        };
        let inst1 = dst.instantiate(scheme, 0);
        let (_, r1) = dst.arena.fresh_var(0, Span::default());
        let call1 = dst
            .arena
            .func(vec![dst.arena.number(), dst.arena.number()], r1);
        dst.constrain(inst1, call1, Span::default());
        assert_eq!(crate::format_type(&dst.arena, r1), "number");

        let inst2 = dst.instantiate(scheme, 0);
        let (_, r2) = dst.arena.fresh_var(0, Span::default());
        let call2 = dst
            .arena
            .func(vec![dst.arena.string(), dst.arena.number()], r2);
        dst.constrain(inst2, call2, Span::default());
        assert_eq!(crate::format_type(&dst.arena, r2), "string");

        // Cyclic type renders cleanly without hanging.
        let rendered_cyc = crate::format_type(&dst.arena, dst_cyc);
        assert!(!rendered_cyc.is_empty());
    }

    #[test]
    fn deferred_budget_exhaustion_still_applies_weak_property_writes() {
        let mut solver = Solver::new();
        let span = Span::new(0, 12);

        // Object field cell initially narrowed to `null`.
        let (_, field) = solver.arena.fresh_var(0, span);
        solver.constrain(solver.arena.null(), field, span);
        let mut props = BTreeMap::new();
        props.insert("value".to_string(), field);
        let obj = solver.arena.object(props, false);

        // Exhaust the deferred-registration budget with inert constraints.
        let lhs = solver.arena.number();
        let rhs = solver.arena.number();
        for _ in 0..MAX_DEFERRED_CONSTRAINTS {
            let (_, out) = solver.arena.fresh_var(0, span);
            solver.add_deferred_add(lhs, rhs, out, span);
        }

        solver.add_deferred_write_prop(obj, "value".to_string(), solver.arena.string(), span);

        let rendered = crate::format_type(&solver.arena, field);
        assert!(
            rendered.contains("null") && rendered.contains("string"),
            "expected widened field, got `{rendered}`"
        );
    }

    #[test]
    fn deferred_budget_exhaustion_still_applies_array_pushes() {
        let mut solver = Solver::new();
        let span = Span::new(0, 12);

        // Array element cell initially narrowed to `number`.
        let (_, elem_cell) = solver.arena.fresh_var(0, span);
        solver.constrain(solver.arena.number(), elem_cell, span);
        let arr = solver.arena.array(elem_cell);

        // Exhaust the deferred-registration budget with inert constraints.
        let lhs = solver.arena.number();
        let rhs = solver.arena.number();
        for _ in 0..MAX_DEFERRED_CONSTRAINTS {
            let (_, out) = solver.arena.fresh_var(0, span);
            solver.add_deferred_add(lhs, rhs, out, span);
        }

        solver.add_deferred_array_push(arr, solver.arena.string(), span);

        let rendered = crate::format_type(&solver.arena, elem_cell);
        assert!(
            rendered.contains("number") && rendered.contains("string"),
            "expected widened element, got `{rendered}`"
        );
    }

    #[test]
    fn default_param_deferred_constraint_only_fires_on_undefined() {
        let mut solver = Solver::new();
        let span = Span::new(0, 12);

        // `function withDefault(x = 0) { return x; }`
        let (_, x) = solver.arena.fresh_var(1, span);
        let (_, ret) = solver.arena.fresh_var(1, span);
        solver.add_deferred_guard_filter(x, GuardKind::NotUndefined, ret, span);
        solver.add_deferred_default_param(x, solver.arena.number(), ret, span);
        let scheme = TypeScheme {
            level: 0,
            body: solver.arena.func(vec![x], ret),
        };

        let call_with = |solver: &mut Solver, args: Vec<TypeId>| {
            let inst = solver.instantiate(scheme, 0);
            let (_, out) = solver.arena.fresh_var(0, span);
            let call = solver.arena.func(args, out);
            solver.constrain(inst, call, span);
            crate::format_type(&solver.arena, out)
        };

        // A provably non-`undefined` argument never triggers the default, per call site.
        let string_arg = solver.arena.string();
        assert_eq!(call_with(&mut solver, vec![string_arg]), "string");
        // `null` is not `undefined`, so the default does not apply either.
        let null_arg = solver.arena.null();
        assert_eq!(call_with(&mut solver, vec![null_arg]), "null");
        // Explicit `undefined` and a missing argument trigger the default.
        let undef_arg = solver.arena.undefined();
        assert_eq!(call_with(&mut solver, vec![undef_arg]), "number");
        assert_eq!(call_with(&mut solver, vec![]), "number");
        // A union containing `undefined` may trigger it.
        let union = solver
            .arena
            .union(vec![solver.arena.string(), solver.arena.undefined()]);
        assert_eq!(call_with(&mut solver, vec![union]), "number | string");

        // An opaque `unknown` argument stays open: no invented nullish/numeric default flow.
        let unknown_arg = solver.arena.unknown();
        assert_eq!(call_with(&mut solver, vec![unknown_arg]), "unknown");
    }

    #[test]
    fn conditional_flow_prunes_dead_branches_polymorphically_and_across_grafts() {
        let mut src = Solver::new();
        let span = Span::new(0, 10);

        // Model `function maybeReturn(o) { if (o.doSomething) return o.doSomething(); else return null; }`
        let (_, o_ty) = src.arena.fresh_var(1, span);
        let (_, o_then) = src.arena.fresh_var(1, span);
        let (_, fn_prop) = src.arena.fresh_var(1, span);
        let (_, call_res) = src.arena.fresh_var(1, span);
        let (_, ret_ty) = src.arena.fresh_var(1, span);

        src.add_deferred_guard_filter(
            o_ty,
            GuardKind::prop("doSomething", GuardKind::Truthy),
            o_then,
            span,
        );
        let mut req_fields = BTreeMap::new();
        req_fields.insert("doSomething".to_string(), fn_prop);
        let req_obj = src.arena.object(req_fields, true);
        src.constrain(o_then, req_obj, span);
        let call_expect = src.arena.func(vec![], call_res);
        src.constrain(fn_prop, call_expect, span);

        src.add_deferred_conditional_flow(
            o_ty,
            GuardKind::prop("doSomething", GuardKind::Truthy),
            call_res,
            src.arena.null(),
            ret_ty,
            span,
        );
        let maybe_fn = src.arena.func(vec![o_ty], ret_ty);

        // Graft into a fresh solver (simulating cross-file `ModuleSummary`).
        let mut dst = Solver::new();
        let mut map = GraftMap::new();
        let dst_fn = dst.graft_type(&src, maybe_fn, &mut map, true);
        dst.finish_graft(&src, &mut map, true);
        let scheme = TypeScheme {
            level: 0,
            body: dst_fn,
        };

        // Call 1: `{ doSomething: () => number }` -> `number` (no `null`!)
        let inst1 = dst.instantiate(scheme, 0);
        let (_, r1) = dst.arena.fresh_var(0, span);
        let mut f1 = BTreeMap::new();
        f1.insert(
            "doSomething".to_string(),
            dst.arena.func(vec![], dst.arena.number()),
        );
        let arg1 = dst.arena.object(f1, false);
        let call1 = dst.arena.func(vec![arg1], r1);
        dst.constrain(inst1, call1, span);
        assert_eq!(crate::format_type(&dst.arena, r1), "number");

        // Call 2: `{}` (closed empty object) -> `null` (zero conflicts!)
        let inst2 = dst.instantiate(scheme, 0);
        let (_, r2) = dst.arena.fresh_var(0, span);
        let arg2 = dst.arena.object(BTreeMap::new(), false);
        let call2 = dst.arena.func(vec![arg2], r2);
        dst.constrain(inst2, call2, span);
        assert_eq!(crate::format_type(&dst.arena, r2), "null");
        assert!(dst.conflicts().is_empty());

        // Call 3: `{ doSomething: (() => number) | null }` -> `number | null`!
        let inst3 = dst.instantiate(scheme, 0);
        let (_, r3) = dst.arena.fresh_var(0, span);
        let num_ty = dst.arena.number();
        let cb_fn = dst.arena.func(vec![], num_ty);
        let null_ty = dst.arena.null();
        let maybe_cb = dst.arena.union(vec![cb_fn, null_ty]);
        let mut f3 = BTreeMap::new();
        f3.insert("doSomething".to_string(), maybe_cb);
        let arg3 = dst.arena.object(f3, false);
        let call3 = dst.arena.func(vec![arg3], r3);
        dst.constrain(inst3, call3, span);
        assert_eq!(crate::format_type(&dst.arena, r3), "number | null");
    }

    fn literal_num_union(solver: &mut Solver, values: &[f64]) -> TypeId {
        let members: Vec<TypeId> = values
            .iter()
            .map(|&v| solver.arena.literal_num(v))
            .collect();
        solver.arena.union(members)
    }

    #[test]
    fn has_undefined_lower_bound_finds_undefined_beyond_64_leaves_and_in_cycles() {
        let mut solver = Solver::new();
        let span = Span::new(0, 12);
        // 64 distinct truthy literals then `undefined`, in either order.
        let vals: Vec<f64> = (1..=64).map(|n| n as f64).collect();
        let mut members = vals
            .iter()
            .map(|&v| solver.arena.literal_num(v))
            .collect::<Vec<_>>();
        members.push(solver.arena.undefined());
        let union_fwd = solver.arena.union(members);
        assert!(solver.has_undefined_lower_bound(union_fwd));
        let mut members_rev = vec![solver.arena.undefined()];
        members_rev.extend((1..=64).map(|n| solver.arena.literal_num(n as f64)));
        let union_rev = solver.arena.union(members_rev);
        assert!(solver.has_undefined_lower_bound(union_rev));
        // Exactly 64 truthy leaves (complete): no undefined.
        let vals64: Vec<f64> = (1..=64).map(|n| n as f64).collect();
        let union64 = literal_num_union(&mut solver, &vals64);
        assert!(!solver.has_undefined_lower_bound(union64));
        // 65 truthy leaves, none undefined: still false (no blind default).
        let vals65: Vec<f64> = (1..=65).map(|n| n as f64).collect();
        let union65 = literal_num_union(&mut solver, &vals65);
        assert!(!solver.has_undefined_lower_bound(union65));
        // Opaque / unbound do not count as undefined.
        assert!(!solver.has_undefined_lower_bound(solver.arena.unknown()));
        assert!(!solver.has_undefined_lower_bound(solver.arena.dynamic()));
        // Real cycle built only with `var_mut`: `cyc` lists itself as
        // its FIRST lower bound, then the 64-leaf union, then
        // `undefined`. The walk must visit (and skip) the cycle before
        // reaching `undefined`, not short-circuit past it.
        let leaf64: Vec<TypeId> = (1..=64u32)
            .map(|n| solver.arena.literal_num(n as f64))
            .collect();
        let cyc_union = solver.arena.union(leaf64);
        let undef = solver.arena.undefined();
        let (cyc_id, cyc) = solver.arena.fresh_var(0, span);
        {
            let state = solver.arena.var_mut(cyc_id);
            for lb in [cyc, cyc_union, undef] {
                state.lower_bounds.push(lb);
                state.lower_origins.push(span);
            }
        }
        assert!(solver.has_undefined_lower_bound(cyc));
        // Negative: same shape but no `undefined` — the cycle alone
        // must not make the query spuriously true.
        let (neg_id, neg) = solver.arena.fresh_var(0, span);
        {
            let state = solver.arena.var_mut(neg_id);
            for lb in [neg, cyc_union] {
                state.lower_bounds.push(lb);
                state.lower_origins.push(span);
            }
        }
        assert!(!solver.has_undefined_lower_bound(neg));
        // Actual deep chain (200 vars linked only via `var_mut`
        // lower bounds, no `constrain` flattening) ending in `undefined`.
        let mut chain: Vec<(VarId, TypeId)> = Vec::with_capacity(200);
        for _ in 0..200 {
            chain.push(solver.arena.fresh_var(0, span));
        }
        for (i, (vid, _)) in chain.iter().enumerate() {
            let next = if i + 1 < chain.len() {
                chain[i + 1].1
            } else {
                undef
            };
            let state = solver.arena.var_mut(*vid);
            state.lower_bounds.push(next);
            state.lower_origins.push(span);
        }
        let head = chain[0].1;
        assert!(solver.has_undefined_lower_bound(head));
        // `collect_leaves` on the same deep chain: single leaf, not truncated.
        let collected = solver.collect_leaves(LeafKind::Concrete, head);
        assert!(!collected.truncated);
        assert_eq!(collected.leaves.len(), 1);
        assert!(matches!(
            solver.arena.get(collected.leaves[0]),
            TypeData::Prim(crate::Prim::Undefined)
        ));
    }

    #[test]
    fn truncated_conditional_flow_keeps_both_branches_but_64_prunes() {
        let mut solver = Solver::new();
        let span = Span::new(0, 12);
        // Complete: 63 truthy literals -> then branch only.
        let vals63: Vec<f64> = (1..=63).map(|n| n as f64).collect();
        let union63 = literal_num_union(&mut solver, &vals63);
        let (_, out63) = solver.arena.fresh_var(0, span);
        solver.add_deferred_conditional_flow(
            union63,
            GuardKind::Truthy,
            solver.arena.number(),
            solver.arena.null(),
            out63,
            span,
        );
        assert_eq!(crate::format_type(&solver.arena, out63), "number");
        // Exactly 64 truthy literals -> still complete, then only.
        let vals64: Vec<f64> = (1..=64).map(|n| n as f64).collect();
        let union64 = literal_num_union(&mut solver, &vals64);
        let (_, out64) = solver.arena.fresh_var(0, span);
        solver.add_deferred_conditional_flow(
            union64,
            GuardKind::Truthy,
            solver.arena.number(),
            solver.arena.null(),
            out64,
            span,
        );
        assert_eq!(crate::format_type(&solver.arena, out64), "number");
        // 65 leaves: 64 truthy then `0` (falsy, unseen) -> both branches.
        let mut vals65: Vec<f64> = (1..=64).map(|n| n as f64).collect();
        vals65.push(0.0);
        let union65 = literal_num_union(&mut solver, &vals65);
        let (_, out65) = solver.arena.fresh_var(0, span);
        solver.add_deferred_conditional_flow(
            union65,
            GuardKind::Truthy,
            solver.arena.number(),
            solver.arena.null(),
            out65,
            span,
        );
        let rendered = crate::format_type(&solver.arena, out65);
        assert!(
            rendered.contains("number") && rendered.contains("null"),
            "expected both branches, got `{rendered}`"
        );
        // Late bound: register first, then add a falsy bound after the leaf
        // bound was already passed by an earlier firing.
        let (_, scrut) = solver.arena.fresh_var(0, span);
        let (_, late_out) = solver.arena.fresh_var(0, span);
        solver.add_deferred_conditional_flow(
            scrut,
            GuardKind::Truthy,
            solver.arena.number(),
            solver.arena.null(),
            late_out,
            span,
        );
        let scrut_union = literal_num_union(&mut solver, &vals64);
        solver.constrain(scrut_union, scrut, span);
        // A later bound arrives via the watcher; the deferred constraint
        // re-fires and must not have permanently pruned `else`.
        let zero_ty = solver.arena.literal_num(0.0);
        solver.constrain(zero_ty, scrut, span);
        let late = crate::format_type(&solver.arena, late_out);
        assert!(
            late.contains("number") && late.contains("null"),
            "late falsy bound must restore else branch, got `{late}`"
        );
    }

    #[test]
    fn guard_filter_forwards_all_leaves_beyond_64_with_origins() {
        let mut solver = Solver::new();
        let span = Span::new(0, 12);
        // 64 truthy literals, then falsy `0`, then a callback as the 66th
        // lower bound: forwarding is uncapped, so the callback must reach
        // `out` (with its origin) and `0` must be filtered out.
        let callback = solver.arena.func(vec![], solver.arena.undefined());
        let truthy: Vec<TypeId> = (1..=64u32)
            .map(|n| solver.arena.literal_num(n as f64))
            .collect();
        let zero = solver.arena.literal_num(0.0);
        let (src_id, src) = solver.arena.fresh_var(0, span);
        {
            let state = solver.arena.var_mut(src_id);
            for (n, &leaf) in truthy.iter().enumerate() {
                state.lower_bounds.push(leaf);
                state
                    .lower_origins
                    .push(Span::new((n + 2) as u32, (n + 3) as u32));
            }
            state.lower_bounds.push(zero);
            state.lower_origins.push(Span::new(65, 66));
            state.lower_bounds.push(callback);
            state.lower_origins.push(Span::new(66, 67));
        }
        let leaves = solver.collect_concrete_leaves_with_origins(src);
        assert_eq!(leaves.len(), 66);
        assert_eq!(leaves[0].1, Some(Span::new(2, 3)));
        assert_eq!(leaves.last().unwrap(), &(callback, Some(Span::new(66, 67))));
        let (out_id, out) = solver.arena.fresh_var(0, span);
        solver.add_deferred_guard_filter(src, GuardKind::Truthy, out, span);
        let out_state = solver.arena.var(out_id);
        assert!(
            out_state.lower_bounds.contains(&callback),
            "65th+ passing leaf must be forwarded, got lowers {:?}",
            out_state.lower_bounds
        );
        assert_eq!(out_state.lower_bounds.len(), 65);
        assert!(!out_state.lower_bounds.contains(&zero));
        assert_eq!(out_state.lower_origins.last(), Some(&Span::new(66, 67)));
        assert!(
            !crate::format_type(&solver.arena, out).contains("Dynamic"),
            "precise forwarding must not fall back to Dynamic"
        );
        // Prop guard: field union of 64 truthy literals then falsy `0`;
        // evaluation must be Either, not AlwaysTrue.
        let mut field_members: Vec<TypeId> = (1..=64)
            .map(|n| solver.arena.literal_num(n as f64))
            .collect();
        field_members.push(solver.arena.literal_num(0.0));
        let mut fields = BTreeMap::new();
        fields.insert("flag".to_string(), solver.arena.union(field_members));
        let obj = solver.arena.object(fields, false);
        let mut visited = HashSet::new();
        assert_eq!(
            solver.eval_guard_on_leaf(
                obj,
                &GuardKind::prop("flag", GuardKind::Truthy),
                &mut visited
            ),
            GuardOutcome::Either
        );
    }

    #[test]
    fn origins_collector_is_exhaustive_and_dedups() {
        let mut solver = Solver::new();
        let span = Span::new(0, 12);
        // 65 direct `Var` lower bounds: the exhaustive walk returns all
        // of them, in discovery order, with their edge origins.
        let leaf65: Vec<TypeId> = (1..=65u32)
            .map(|n| solver.arena.literal_num(n as f64))
            .collect();
        let (vid, vty) = solver.arena.fresh_var(0, span);
        {
            let state = solver.arena.var_mut(vid);
            for (n, &leaf) in leaf65.iter().enumerate() {
                state.lower_bounds.push(leaf);
                state
                    .lower_origins
                    .push(Span::new((n + 1) as u32, (n + 2) as u32));
            }
        }
        let leaves = solver.collect_concrete_leaves_with_origins(vty);
        assert_eq!(leaves.len(), 65);
        assert_eq!(leaves[0].1, Some(Span::new(1, 2)));
        assert_eq!(leaves.last().unwrap().1, Some(Span::new(65, 66)));
        // 64 distinct lowers + a duplicate of the first + `Never`: the
        // duplicate and `Never` must not exhaust the cap.
        let leaf64: Vec<TypeId> = (1..=64u32)
            .map(|n| solver.arena.literal_num(n as f64))
            .collect();
        let dup = leaf64[0]; // same node reachable via a second edge
        let never = solver.arena.never();
        let (vid2, vty2) = solver.arena.fresh_var(0, span);
        {
            let state = solver.arena.var_mut(vid2);
            for &leaf in &leaf64 {
                state.lower_bounds.push(leaf);
                state.lower_origins.push(span);
            }
            state.lower_bounds.push(dup);
            state.lower_origins.push(span);
            state.lower_bounds.push(never);
            state.lower_origins.push(span);
        }
        let leaves2 = solver.collect_concrete_leaves_with_origins(vty2);
        assert_eq!(leaves2.len(), 64, "duplicate + Never add no new leaves");
        // Shared walk: 64 truthy leaves followed by duplicates and `Never`
        // stay complete, so a conditional still prunes to the then branch.
        let mut members: Vec<TypeId> = (1..=64)
            .map(|n| solver.arena.literal_num(n as f64))
            .collect();
        members.push(members[0]); // same node, second occurrence
        members.push(solver.arena.never());
        let scrut = solver.arena.union(members);
        let then_ty = solver.arena.number();
        let else_ty = solver.arena.null();
        let (_, out) = solver.arena.fresh_var(0, span);
        solver.add_deferred_conditional_flow(scrut, GuardKind::Truthy, then_ty, else_ty, out, span);
        assert_eq!(crate::format_type(&solver.arena, out), "number");
    }
}
