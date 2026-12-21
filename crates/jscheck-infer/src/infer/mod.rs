//! AST constraint generation driving the `jscheck-types` Simple-sub solver.
//!
//! # Attribution
//! - Constraint generation and level-based let-polymorphism follow Hindley–Milner
//!   (Damas & Milner, POPL 1982) and Simple-sub (Parreaux, ICFP 2020).
//! - Flow-sensitive branch splitting, reachability (`Never`), and SSA-style phi merges follow
//!   Cytron et al. (TOPLAS 1991) and Abstract Interpretation (Cousot & Cousot, POPL 1977).
//!
//! See `docs/REFERENCES.md`.

mod expr;
mod pattern;
mod stmt;
#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use jscheck_types::{
    ClassId, ConflictReason, GraftMap, GuardKind, Polarity, Prim, Solver, Span, TypeConflict,
    TypeData, TypeId, TypeMember, TypeScheme, VarId, collect_type_members, format_type,
    format_type_with_polarity,
};
use oxc_ast::ast::{
    BindingPattern, Expression, FormalParameters, Function, ModuleExportName, Program, PropertyKey,
};
use oxc_semantic::{Scoping, SymbolId};
use oxc_span::GetSpan;

use crate::frontend::AnalyzeOptions;
use crate::jsdoc::{JsdocBlock, JsdocIndex};
use crate::module::ModuleSummary;
use crate::{BindingInfo, Diagnostic, ImportLink};

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub(crate) enum BindingEntry {
    Mono(TypeId),
    Poly(TypeScheme),
}

/// Identifies an ES5 constructor target for `.prototype` method attachments
/// (`Fn.prototype.method = ...` or `NS.Fn.prototype.method = ...`).
#[derive(Clone, Eq, PartialEq, Hash, Debug)]
pub(super) enum ProtoKey {
    Sym(SymbolId),
    Member(SymbolId, String),
}

/// Metadata recorded for a class declaration to support `extends`, `super()`, and `instanceof`.
#[derive(Clone, Debug)]
pub(crate) struct ClassMeta {
    pub(crate) ctor_scheme: TypeScheme,
    pub(crate) proto_fields: BTreeMap<String, TypeId>,
    pub(crate) open: bool,
}

/// Shared solver and document-level global bindings across sequential classic `<script>` blocks.
#[derive(Default)]
pub(crate) struct ScriptEnv {
    pub(crate) solver: Solver,
    pub(crate) globals: HashMap<String, BindingEntry>,
    pub(crate) global_classes: HashMap<String, ClassId>,
    pub(crate) class_meta: HashMap<ClassId, ClassMeta>,
}

pub(super) struct ReturnFrame {
    pub(super) ret_ty: TypeId,
    pub(super) saw_return: bool,
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub(super) enum Undefinedness {
    Always,
    Never,
    Maybe,
}

/// Result of running type inference over a parsed JS AST slice.
pub struct InferredSlice {
    pub bindings: Vec<BindingInfo>,
    pub hover_entries: Vec<(Span, String)>,
    pub member_entries: Vec<(Span, Vec<TypeMember>)>,
    pub import_links: Vec<ImportLink>,
    pub global_completions: Vec<(String, String)>,
    pub diagnostics: Vec<Diagnostic>,
    pub type_conflicts: Vec<TypeConflict>,
    pub summary: ModuleSummary,
}

impl ScriptEnv {
    pub(crate) fn with_builtins(include_dom: bool) -> Self {
        let mut env = Self::default();
        crate::builtins::populate_builtins(
            &mut env.solver,
            &mut env.globals,
            &mut env.global_classes,
        );
        if include_dom {
            env.inject_classic_script_summary(crate::builtins::dom_lib_summary());
        }
        env
    }

    /// Inject top-level globals and classes from an external classic `<script src="...">`
    /// summary into this shared document environment.
    pub(crate) fn inject_classic_script_summary(&mut self, summary: &ModuleSummary) {
        let mut map = GraftMap::new();
        for (name, &entry) in &summary.globals {
            let grafted = graft_binding_entry(&mut self.solver, &summary.solver, entry, &mut map);
            self.globals.insert(name.clone(), grafted);
        }
        for (name, &cid) in &summary.classes {
            let mapped_cid = self.solver.graft_class(&summary.solver, cid, &mut map);
            self.global_classes.insert(name.clone(), mapped_cid);
            if let Some(meta) = summary.class_meta.get(&cid) {
                let ctor_body =
                    self.solver
                        .graft_type(&summary.solver, meta.ctor_scheme.body, &mut map, true);
                let mut proto_fields = BTreeMap::new();
                for (fk, &fv) in &meta.proto_fields {
                    proto_fields.insert(
                        fk.clone(),
                        self.solver.graft_type(&summary.solver, fv, &mut map, true),
                    );
                }
                self.class_meta.insert(
                    mapped_cid,
                    ClassMeta {
                        ctor_scheme: TypeScheme {
                            level: meta.ctor_scheme.level,
                            body: ctor_body,
                        },
                        proto_fields,
                        open: meta.open,
                    },
                );
            }
        }
        self.solver.finish_graft(&summary.solver, &mut map, true);
        for cls_name in &summary.open_proto_classes {
            self.solver.mark_class_proto_open(cls_name.clone());
        }
    }
}

pub(crate) fn graft_binding_entry(
    dst: &mut Solver,
    src: &Solver,
    entry: BindingEntry,
    map: &mut GraftMap,
) -> BindingEntry {
    match entry {
        BindingEntry::Mono(ty) => BindingEntry::Mono(dst.graft_type(src, ty, map, true)),
        BindingEntry::Poly(scheme) => BindingEntry::Poly(TypeScheme {
            level: scheme.level,
            body: dst.graft_type(src, scheme.body, map, true),
        }),
    }
}

/// Infer types for `program` using a shared [`ScriptEnv`] (used to chain classic HTML `<script>` tags
/// while keeping `<script type="module">` bindings isolated) and resolved module summaries.
#[allow(clippy::too_many_arguments)]
pub(crate) fn infer_program_with_env<'a, 'm>(
    program: &'a Program<'a>,
    scoping: &'a Scoping,
    base_offset: u32,
    env: &mut ScriptEnv,
    read_globals: bool,
    write_globals: bool,
    module_imports: &'m HashMap<String, &'m ModuleSummary>,
    jsdoc: &'a JsdocIndex,
    options: AnalyzeOptions,
) -> InferredSlice {
    let conflict_start = env.solver.conflicts().len();
    let mut ctx = InferCtx {
        solver: &mut env.solver,
        conflict_start,
        globals: &mut env.globals,
        global_classes: &mut env.global_classes,
        class_meta: &mut env.class_meta,
        module_imports,
        jsdoc,
        jsdoc_aliases: BTreeMap::new(),
        jsdoc_param_hints: HashMap::new(),
        read_globals,
        write_globals,
        scoping,
        base_offset,
        level: 0,
        symbols: HashMap::new(),
        declared_symbols: HashMap::new(),
        hoisted_schemes: HashMap::new(),
        param_symbols: HashMap::new(),
        symbol_levels: HashMap::new(),
        escaped_symbols: HashSet::new(),
        mutable_cells: HashMap::new(),
        closure_written_symbols: HashSet::new(),
        class_ids: HashMap::new(),
        typeof_aliases: HashMap::new(),
        fn_predicates: HashMap::new(),
        pending_functions: HashMap::new(),
        pending_fn_jsdoc_starts: HashMap::new(),
        in_progress_functions: HashMap::new(),
        return_stack: Vec::new(),
        this_stack: Vec::new(),
        narrowed_this_props: HashMap::new(),
        loop_depth: 0,
        ctor_this_fields: None,
        ctor_this_open: false,
        super_ctor_scheme: None,
        class_method_this_writes: None,
        active_fn_this_props: None,
        es5_ctor_this_props: HashMap::new(),
        es5_prototypes: HashMap::new(),
        terminated: false,
        hover_types: Vec::new(),
        exported_named: BTreeMap::new(),
        exported_default: None,
        cjs_named: BTreeMap::new(),
        exported_classes: BTreeMap::new(),
        default_class: None,
        exported_predicates: BTreeMap::new(),
        open_proto_classes: BTreeSet::new(),
        user_globals: BTreeMap::new(),
        user_classes: BTreeMap::new(),
        export_spans: BTreeMap::new(),
        global_spans: BTreeMap::new(),
        import_links: Vec::new(),
    };

    // Propagate dynamically extended prototype classes from all imported modules (including
    // side-effect imports like `import './TSLCore.js'` and re-export barrels).
    for summary in module_imports.values() {
        for cls_name in &summary.open_proto_classes {
            ctx.mark_open_proto_class(cls_name.clone());
        }
    }

    ctx.init_jsdoc_typedefs();
    ctx.infer_statements(&program.body);
    ctx.finish(options)
}

pub(super) struct InferCtx<'a, 'e> {
    pub(super) solver: &'e mut Solver,
    pub(super) conflict_start: usize,
    pub(super) globals: &'e mut HashMap<String, BindingEntry>,
    pub(super) global_classes: &'e mut HashMap<String, ClassId>,
    pub(super) class_meta: &'e mut HashMap<ClassId, ClassMeta>,
    pub(super) module_imports: &'e HashMap<String, &'e ModuleSummary>,
    pub(super) jsdoc: &'a JsdocIndex,
    /// Pre-lowered `@typedef` aliases in this source slice.
    pub(super) jsdoc_aliases: BTreeMap<String, TypeId>,
    /// Advisory JSDoc `@param {T}` hints per parameter `SymbolId` (used for hover & completion
    /// without injecting synthetic `upper_bounds` that could trigger false errors on stale JSDoc).
    pub(super) jsdoc_param_hints: HashMap<SymbolId, TypeId>,
    pub(super) read_globals: bool,
    pub(super) write_globals: bool,
    pub(super) scoping: &'a Scoping,
    pub(super) base_offset: u32,
    pub(super) level: u32,
    pub(super) symbols: HashMap<SymbolId, BindingEntry>,
    /// Preserves inferred types for bindings declared inside branch-local blocks (`then`/`else`/`case`).
    pub(super) declared_symbols: HashMap<SymbolId, BindingEntry>,
    /// Finalized hoisted function schemes (persists across branch snapshots when inferred on demand).
    pub(super) hoisted_schemes: HashMap<SymbolId, BindingEntry>,
    pub(super) param_symbols: HashMap<SymbolId, bool>,
    /// Generalization level at which each binding was declared (used for closure escape detection).
    pub(super) symbol_levels: HashMap<SymbolId, u32>,
    /// Bindings whose underlying object/array has escaped or been aliased (requires weak updates).
    pub(super) escaped_symbols: HashSet<SymbolId>,
    /// Shared lifetime cell `(VarId, TypeId)` for writable `let`/`var` bindings so closures
    /// capturing an outer mutable variable observe writes from sibling functions (e.g. `init()`).
    pub(super) mutable_cells: HashMap<SymbolId, (VarId, TypeId)>,
    /// Writable `let`/`var` bindings that have at least one write inside a nested scope/function.
    pub(super) closure_written_symbols: HashSet<SymbolId>,
    /// Maps local class declaration symbols to their arena [`ClassId`].
    pub(super) class_ids: HashMap<SymbolId, ClassId>,
    /// `const t = typeof o.prop` aliases mapping `t` -> `(base_sym, prop_path)`.
    pub(super) typeof_aliases: HashMap<SymbolId, (SymbolId, Vec<String>)>,
    /// Auto-inferred type-guard predicate functions mapping `fn_sym` -> `(param_idx, guard)`.
    pub(super) fn_predicates: HashMap<SymbolId, (usize, GuardKind)>,
    /// Hoisted function declarations in enclosing blocks not yet inferred (demand-driven hoisting).
    pub(super) pending_functions: HashMap<SymbolId, (&'a Function<'a>, u32)>,
    /// Optional outer `export` statement start offset for JSDoc attached to exported functions.
    pub(super) pending_fn_jsdoc_starts: HashMap<SymbolId, u32>,
    /// Hoisted functions currently being inferred (mapped to their recursion placeholder `TypeId`).
    pub(super) in_progress_functions: HashMap<SymbolId, TypeId>,
    pub(super) return_stack: Vec<ReturnFrame>,
    /// Stack of `this` type variables for enclosing non-arrow functions/methods.
    pub(super) this_stack: Vec<TypeId>,
    /// Flow-sensitively narrowed `this.<prop>` types active in the current branch
    /// (e.g. `this.referenceNode ? this.referenceNode.mergeable : ...`).
    pub(super) narrowed_this_props: HashMap<String, TypeId>,
    /// Current nesting depth of enclosing loops (bounds fixed-point widening to prevent 2^k blowup).
    pub(super) loop_depth: u32,
    /// Instance fields accumulated by `this.prop = val` and `super(...)` inside a class constructor.
    pub(super) ctor_this_fields: Option<BTreeMap<String, TypeId>>,
    /// True if the current constructor dynamically defines properties on `this`
    /// (`Object.defineProperty(this, ...)`, `Object.assign(this, ...)`, or unresolved `super()`).
    pub(super) ctor_this_open: bool,
    /// Superclass constructor scheme when currently inferring a subclass constructor.
    pub(super) super_ctor_scheme: Option<TypeScheme>,
    /// `this.prop = val` writes recorded inside non-static class methods so they flow back into
    /// the class's instance field cells (handling post-init callbacks initialized to `null` in `constructor`).
    pub(super) class_method_this_writes: Option<BTreeMap<String, Vec<(TypeId, Span)>>>,
    /// Property names written via `this.prop = ...` inside the currently inferred regular function
    /// (used for ES5 constructor instantiation via `new Fn(...)`).
    pub(super) active_fn_this_props: Option<BTreeSet<String>>,
    /// Maps a regular function's `TypeId` to the property names written to `this` inside its body.
    pub(super) es5_ctor_this_props: HashMap<TypeId, BTreeSet<String>>,
    /// ES5 `.prototype` methods/fields attached via `Fn.prototype.m = ...`, `Fn.prototype = { ... }`,
    /// or `Object.assign(Fn.prototype, { ... })`.
    pub(super) es5_prototypes: HashMap<ProtoKey, BTreeMap<String, TypeScheme>>,
    /// True once control flow in the current path has unconditionally returned or thrown.
    pub(super) terminated: bool,
    pub(super) hover_types: Vec<(Span, TypeId, Polarity)>,
    /// ESM named exports collected during inference.
    pub(super) exported_named: BTreeMap<String, BindingEntry>,
    /// ESM `export default` or CJS `module.exports = ...` collected during inference.
    pub(super) exported_default: Option<BindingEntry>,
    /// CJS `exports.foo = ...` / `module.exports.foo = ...` collected during inference.
    pub(super) cjs_named: BTreeMap<String, BindingEntry>,
    /// Exported nominal classes (ESM named exports).
    pub(super) exported_classes: BTreeMap<String, ClassId>,
    /// Optional nominal class ID for default export.
    pub(super) default_class: Option<ClassId>,
    /// Exported auto-inferred type-guard predicate functions.
    pub(super) exported_predicates: BTreeMap<String, (usize, GuardKind)>,
    /// Class names whose `.prototype` was dynamically mutated in this module or an imported module.
    pub(super) open_proto_classes: BTreeSet<String>,
    /// Top-level bindings declared by THIS file (for classic `<script src="...">` summaries).
    pub(super) user_globals: BTreeMap<String, BindingEntry>,
    /// Top-level classes declared by THIS file.
    pub(super) user_classes: BTreeMap<String, ClassId>,
    /// Declaration byte spans for exported symbols (including `"default"`).
    pub(super) export_spans: BTreeMap<String, Span>,
    /// Declaration byte spans for top-level classic script globals.
    pub(super) global_spans: BTreeMap<String, Span>,
    /// Import links for cross-file go-to-definition.
    pub(super) import_links: Vec<ImportLink>,
}

impl<'a, 'e> InferCtx<'a, 'e> {
    pub(super) fn mark_open_proto_class(&mut self, class_name: String) {
        self.solver.mark_class_proto_open(class_name.clone());
        self.open_proto_classes.insert(class_name);
    }

    pub(super) fn apply_this_prop_guards(&mut self, guards: &[(String, GuardKind)], span: Span) {
        if guards.is_empty() {
            return;
        }
        let Some(&this_ty) = self.this_stack.last() else {
            return;
        };
        for (prop_name, guard) in guards {
            let raw_ty = self
                .narrowed_this_props
                .get(prop_name)
                .copied()
                .or_else(|| {
                    self.ctor_this_fields
                        .as_ref()
                        .and_then(|f| f.get(prop_name).copied())
                })
                .unwrap_or_else(|| self.constrain_property_read(this_ty, prop_name.clone(), span));
            let (_, filtered) = self.solver.arena.fresh_var(self.level, span);
            self.solver
                .add_deferred_guard_filter(raw_ty, guard.clone(), filtered, span);
            self.narrowed_this_props.insert(prop_name.clone(), filtered);
        }
    }

    pub(super) fn record_symbol(&mut self, sym_id: SymbolId, entry: BindingEntry) {
        self.symbols.insert(sym_id, entry);
        self.declared_symbols.insert(sym_id, entry);
        self.symbol_levels.entry(sym_id).or_insert(self.level);
        if let Some(&(_, cell_ty)) = self.mutable_cells.get(&sym_id) {
            let val_ty = match entry {
                BindingEntry::Mono(t) => t,
                BindingEntry::Poly(s) => s.body,
            };
            if val_ty != cell_ty {
                let span = self.shift_raw_span(self.scoping.symbol_span(sym_id));
                self.solver.constrain(val_ty, cell_ty, span);
            }
        }
        if self.scoping.symbol_scope_id(sym_id) == self.scoping.root_scope_id() {
            let name = self.scoping.symbol_name(sym_id).to_string();
            let decl_span = self.shift_raw_span(self.scoping.symbol_span(sym_id));
            self.user_globals.insert(name.clone(), entry);
            self.global_spans.entry(name.clone()).or_insert(decl_span);
            if self.write_globals {
                self.globals.insert(name, entry);
            }
        }
    }

    /// Graft a nominal class and its constructor/prototype metadata from `summary` into `self`.
    pub(super) fn graft_summary_class(
        &mut self,
        summary: &ModuleSummary,
        src_cid: ClassId,
        map: &mut GraftMap,
    ) -> ClassId {
        let mapped_cid = self.solver.graft_class(&summary.solver, src_cid, map);
        if !self.class_meta.contains_key(&mapped_cid)
            && let Some(meta) = summary.class_meta.get(&src_cid)
        {
            let ctor_body =
                self.solver
                    .graft_type(&summary.solver, meta.ctor_scheme.body, map, true);
            let mut proto_fields = BTreeMap::new();
            for (fk, &fv) in &meta.proto_fields {
                proto_fields.insert(
                    fk.clone(),
                    self.solver.graft_type(&summary.solver, fv, map, true),
                );
            }
            self.class_meta.insert(
                mapped_cid,
                ClassMeta {
                    ctor_scheme: TypeScheme {
                        level: meta.ctor_scheme.level,
                        body: ctor_body,
                    },
                    proto_fields,
                    open: meta.open,
                },
            );
        }
        mapped_cid
    }

    /// Build a polymorphic or monomorphic `BindingEntry` representing a CommonJS `require(spec)`
    /// module object from `summary`.
    pub(super) fn graft_cjs_module_entry(
        &mut self,
        summary: &ModuleSummary,
        map: &mut GraftMap,
    ) -> (BindingEntry, Option<ClassId>) {
        if let Some(def) = summary.default {
            let grafted = graft_binding_entry(self.solver, &summary.solver, def, map);
            let cls = summary
                .default_class
                .map(|cid| self.graft_summary_class(summary, cid, map));
            return (grafted, cls);
        }

        let source_map = if !summary.cjs_named.is_empty() {
            &summary.cjs_named
        } else {
            &summary.named
        };

        if source_map.is_empty() {
            return (BindingEntry::Mono(self.solver.arena.dynamic()), None);
        }

        let mut fields = BTreeMap::new();
        let mut has_poly = false;
        for (k, &entry) in source_map {
            let grafted = graft_binding_entry(self.solver, &summary.solver, entry, map);
            match grafted {
                BindingEntry::Mono(ty) => {
                    fields.insert(k.clone(), ty);
                }
                BindingEntry::Poly(scheme) => {
                    has_poly = true;
                    fields.insert(k.clone(), scheme.body);
                }
            }
        }
        let obj = self.solver.arena.object(fields, false);
        let entry = if has_poly {
            BindingEntry::Poly(TypeScheme {
                level: 0,
                body: obj,
            })
        } else {
            BindingEntry::Mono(obj)
        };
        (entry, None)
    }

    /// Mark an identifier expression's binding as escaped/aliased so subsequent property
    /// mutations downgrade from strong updates to monotonic weak updates.
    pub(super) fn mark_expr_escaped(&mut self, expr: &Expression<'_>) {
        match expr {
            Expression::Identifier(ident) => {
                if let Some(sym_id) = self.scoping.get_reference(ident.reference_id()).symbol_id() {
                    self.escaped_symbols.insert(sym_id);
                }
            }
            Expression::ParenthesizedExpression(p) => self.mark_expr_escaped(&p.expression),
            _ => {}
        }
    }

    pub(super) fn span_of<T: GetSpan>(&self, node: &T) -> Span {
        let raw = node.span();
        Span::new(
            raw.start.saturating_add(self.base_offset),
            raw.end.saturating_add(self.base_offset),
        )
    }

    pub(super) fn shift_raw_span(&self, raw: oxc_span::Span) -> Span {
        Span::new(
            raw.start.saturating_add(self.base_offset),
            raw.end.saturating_add(self.base_offset),
        )
    }

    pub(super) fn lookup_symbol(&mut self, sym_id: SymbolId) -> TypeId {
        // Capturing an outer binding from inside a nested closure escapes it.
        if let Some(&decl_level) = self.symbol_levels.get(&sym_id)
            && self.level > decl_level
        {
            self.escaped_symbols.insert(sym_id);
            // If this outer `let`/`var` is mutated anywhere in its enclosing scope (including
            // self-referential init like `if (!e) { e = { fn() { e.x } }; }`), read its shared
            // lifetime cell unless it was locally narrowed/assigned inside this closure.
            if let Some(&(_, cell_ty)) = self.mutable_cells.get(&sym_id)
                && !self.is_locally_narrowed_or_assigned(sym_id)
            {
                return cell_ty;
            }
        }
        if let Some(&placeholder) = self.in_progress_functions.get(&sym_id) {
            return placeholder;
        }
        if let Some(&(func, _)) = self.pending_functions.get(&sym_id) {
            self.infer_hoisted_function_decl(func);
        }
        match self
            .symbols
            .get(&sym_id)
            .or_else(|| self.hoisted_schemes.get(&sym_id))
            .copied()
        {
            Some(entry) => self.resolve_entry(entry),
            None => self.solver.arena.unknown(),
        }
    }

    fn is_locally_narrowed_or_assigned(&self, sym_id: SymbolId) -> bool {
        // Only treat a binding as having an explicit local refinement inside a closure if it
        // was narrowed/reassigned away from its initial null/undefined literal.
        matches!(
            self.symbols.get(&sym_id),
            Some(BindingEntry::Mono(ty))
                if !matches!(
                    self.solver.arena.get(*ty),
                    jscheck_types::TypeData::Prim(
                        jscheck_types::Prim::Null | jscheck_types::Prim::Undefined
                    )
                )
        )
    }

    pub(super) fn resolve_entry(&mut self, entry: BindingEntry) -> TypeId {
        match entry {
            BindingEntry::Mono(ty) => ty,
            BindingEntry::Poly(scheme) => self.solver.instantiate(scheme, self.level),
        }
    }

    /// Pre-lower all `@typedef` blocks in the current slice into `self.jsdoc_aliases`.
    fn init_jsdoc_typedefs(&mut self) {
        if self.jsdoc.typedefs().is_empty() {
            return;
        }
        let typedefs: Vec<_> = self.jsdoc.typedefs().to_vec();
        for td in typedefs {
            if !td.properties.is_empty() {
                let mut fields = BTreeMap::new();
                if let Some(base) = &td.base_ty
                    && !is_vague_jsdoc_type(base)
                    && let Some(base_ty) = self.resolve_jsdoc_type(base)
                    && let TypeData::Object {
                        fields: base_fields,
                        ..
                    } = self.solver.arena.get(base_ty).clone()
                {
                    fields.extend(base_fields);
                }
                for prop in &td.properties {
                    let mut fty = prop
                        .ty
                        .as_deref()
                        .and_then(|s| self.resolve_jsdoc_type_allowing_dynamic(s))
                        .unwrap_or_else(|| self.solver.arena.unknown());
                    if prop.optional {
                        let undef = self.solver.arena.undefined();
                        fty = self.solver.arena.union(vec![fty, undef]);
                    }
                    fields.insert(prop.name.clone(), fty);
                }
                let obj = self.solver.arena.object(fields, false);
                self.jsdoc_aliases.insert(td.name, obj);
            } else if let Some(base) = &td.base_ty
                && let Some(ty) = self.resolve_jsdoc_type_allowing_dynamic(base)
            {
                self.jsdoc_aliases.insert(td.name, ty);
            }
        }
    }

    /// Resolve a JSDoc `{TypeExpr}` into a `TypeId`, rejecting vague types (`*`, `any`, `Object`,
    /// `Function`, `unknown`) so they never degrade sharper inferred polymorphism.
    pub(super) fn resolve_jsdoc_type(&mut self, raw: &str) -> Option<TypeId> {
        if is_vague_jsdoc_type(raw) {
            return None;
        }
        self.resolve_jsdoc_type_allowing_dynamic(raw)
    }

    fn resolve_jsdoc_type_allowing_dynamic(&mut self, raw: &str) -> Option<TypeId> {
        let mut aliases = self.jsdoc_aliases.clone();
        let mut classes = self.global_classes.clone();
        for (&sym_id, &cid) in &self.class_ids {
            let name = self.scoping.symbol_name(sym_id).to_string();
            classes.insert(name, cid);
        }

        // Expose instance shapes of known global & local classes (e.g. `HTMLCanvasElement`,
        // `URL`, `Response`, local `class Foo`) so `/** @type {HTMLCanvasElement} */` gets
        // full structural properties and methods!
        for (name, &cid) in &classes {
            if aliases.contains_key(name) {
                continue;
            }
            if let Some(meta) = self.class_meta.get(&cid)
                && let TypeData::Func { ret, .. } = self.solver.arena.get(meta.ctor_scheme.body)
            {
                aliases.insert(name.clone(), *ret);
                continue;
            }
            if let Some(&entry) = self.globals.get(name) {
                let gty = match entry {
                    BindingEntry::Mono(t) => t,
                    BindingEntry::Poly(s) => s.body,
                };
                if let Some(inst) = extract_ctor_return(&self.solver.arena, gty) {
                    aliases.insert(name.clone(), inst);
                }
            }
        }

        let lowered =
            crate::dts::lower_ts_type_str(self.solver, raw, self.level, &aliases, &classes)?;
        Some(self.open_jsdoc_object_shape(lowered))
    }

    /// Keep JSDoc-supplied object/class shapes `open: true` so refining `Dynamic`/`Proxy`
    /// boundaries (e.g. Three.js TSL `@type {AttributeNode<vec3>}`) gives exact hover,
    /// completion, and known-field crash checking without false missing-property errors.
    fn open_jsdoc_object_shape(&mut self, ty: TypeId) -> TypeId {
        match self.solver.arena.get(ty).clone() {
            TypeData::Object {
                fields,
                open: false,
                class_id,
            } => {
                if let Some(cid) = class_id {
                    self.solver.arena.class_instance_open(fields, cid, true)
                } else {
                    self.solver.arena.object(fields, true)
                }
            }
            TypeData::Union(ms) => {
                let opened: Vec<TypeId> = ms
                    .into_iter()
                    .map(|m| self.open_jsdoc_object_shape(m))
                    .collect();
                self.solver.arena.union(opened)
            }
            _ => ty,
        }
    }

    /// Returns `true` if `ty` represents an opaque/unrefined runtime boundary where a JSDoc
    /// `@type` or `@returns` hint adds concrete precision without overriding real runtime values.
    pub(super) fn is_refinable_boundary(&self, ty: TypeId) -> bool {
        let mut visited = HashSet::new();
        self.is_refinable_boundary_rec(ty, &mut visited)
    }

    fn is_refinable_boundary_rec(&self, ty: TypeId, visited: &mut HashSet<TypeId>) -> bool {
        if !visited.insert(ty) {
            return false;
        }
        match self.solver.arena.get(ty) {
            TypeData::Dynamic
            | TypeData::Unknown
            | TypeData::Prim(Prim::Null | Prim::Undefined) => true,
            TypeData::Array(elem) => self.is_refinable_boundary_rec(*elem, visited),
            TypeData::Promise(inner) => self.is_refinable_boundary_rec(*inner, visited),
            TypeData::Object {
                fields,
                open,
                class_id,
            } => fields.is_empty() || (*open && class_id.is_some()),
            TypeData::Union(ms) => {
                !ms.is_empty()
                    && ms
                        .iter()
                        .all(|&m| self.is_refinable_boundary_rec(m, visited))
            }
            TypeData::Var(v) => {
                let lowers = &self.solver.arena.var(*v).lower_bounds;
                lowers.is_empty()
                    || lowers
                        .iter()
                        .all(|&lb| self.is_refinable_boundary_rec(lb, visited))
            }
            _ => false,
        }
    }

    /// Record concrete non-vague JSDoc `@param {T} name` hints as advisory IDE metadata (for
    /// hover & dot-completion) without pushing synthetic `upper_bounds` into the solver so stale
    /// JSDoc comments never cause false-positive hard errors when callers pass `null`/`undefined`.
    pub(super) fn apply_jsdoc_param_hints(
        &mut self,
        params: &'a FormalParameters<'a>,
        _param_tys: &[TypeId],
        block: &JsdocBlock,
    ) {
        if block.params.is_empty() {
            return;
        }
        for item in &params.items {
            let BindingPattern::BindingIdentifier(id) = &item.pattern else {
                continue;
            };
            let Some(sym_id) = id.symbol_id.get() else {
                continue;
            };
            let pname = id.name.as_str();
            let Some(tag) = block.params.iter().find(|p| p.name == pname) else {
                continue;
            };
            let Some(ty_str) = tag.ty.as_deref() else {
                continue;
            };
            let Some(hint_ty) = self.resolve_jsdoc_type(ty_str) else {
                continue;
            };
            self.jsdoc_param_hints.insert(sym_id, hint_ty);
        }
    }

    /// Refine an opaque/dynamic function return type using a concrete JSDoc `@returns {T}` hint.
    pub(super) fn refine_return_with_jsdoc(
        &mut self,
        ret_ty: TypeId,
        is_async: bool,
        block: &JsdocBlock,
    ) -> TypeId {
        let Some((Some(ty_str), _)) = &block.returns else {
            return if is_async {
                self.solver.arena.promise(ret_ty)
            } else {
                ret_ty
            };
        };
        if self.is_refinable_boundary(ret_ty)
            && let Some(hint_ty) = self.resolve_jsdoc_type(ty_str)
        {
            if is_async {
                return match self.solver.arena.get(hint_ty) {
                    TypeData::Promise(_) => hint_ty,
                    _ => self.solver.arena.promise(hint_ty),
                };
            }
            return hint_ty;
        }
        if is_async {
            self.solver.arena.promise(ret_ty)
        } else {
            ret_ty
        }
    }

    fn finish(self, options: AnalyzeOptions) -> InferredSlice {
        let mut bindings = Vec::new();
        let mut hover_entries = Vec::new();
        let mut member_entries = Vec::new();

        let need_symbols =
            options.collect_hovers || options.collect_bindings || options.collect_members;
        if need_symbols {
            for symbol_id in self.scoping.symbol_ids() {
                let name = self.scoping.symbol_name(symbol_id).to_string();
                let span = self.shift_raw_span(self.scoping.symbol_span(symbol_id));
                let scope_id = self.scoping.symbol_scope_id(symbol_id).index() as u32;
                let is_param = self.param_symbols.get(&symbol_id).copied().unwrap_or(false);
                let polarity = if is_param {
                    Polarity::Negative
                } else {
                    Polarity::Positive
                };

                let entry_opt = self
                    .symbols
                    .get(&symbol_id)
                    .or_else(|| self.declared_symbols.get(&symbol_id))
                    .copied();

                let param_hint = self.jsdoc_param_hints.get(&symbol_id).copied();
                let inferred_type = match entry_opt {
                    Some(BindingEntry::Mono(ty)) => {
                        if options.collect_members && options.member_offset.is_none() {
                            let mut members = collect_type_members(&self.solver.arena, ty);
                            if members.is_empty()
                                && let Some(ht) = param_hint
                            {
                                members = collect_type_members(&self.solver.arena, ht);
                            }
                            if !members.is_empty() {
                                member_entries.push((span, members));
                            }
                        }
                        if options.collect_hovers || options.collect_bindings {
                            let rendered =
                                format_type_with_polarity(&self.solver.arena, ty, polarity);
                            if rendered == "unknown"
                                && let Some(ht) = param_hint
                            {
                                format_type_with_polarity(
                                    &self.solver.arena,
                                    ht,
                                    Polarity::Positive,
                                )
                            } else {
                                rendered
                            }
                        } else {
                            String::new()
                        }
                    }
                    Some(BindingEntry::Poly(scheme)) => {
                        if options.collect_members && options.member_offset.is_none() {
                            let members = collect_type_members(&self.solver.arena, scheme.body);
                            if !members.is_empty() {
                                member_entries.push((span, members));
                            }
                        }
                        if options.collect_hovers || options.collect_bindings {
                            format_type_with_polarity(
                                &self.solver.arena,
                                scheme.body,
                                Polarity::Positive,
                            )
                        } else {
                            String::new()
                        }
                    }
                    None => "unknown".to_string(),
                };

                if options.collect_hovers {
                    hover_entries.push((span, inferred_type.clone()));
                }
                if options.collect_hovers || options.collect_bindings {
                    bindings.push(BindingInfo {
                        name,
                        span,
                        scope_id,
                        inferred_type,
                        doc: None,
                    });
                }
            }
        }

        if let Some(target_offset) = options.member_offset {
            // Targeted dot-completion: only inspect the handful of spans covering `target_offset`,
            // sorted narrowest-first, stopping at the first non-empty structural member list.
            let mut candidates: Vec<(Span, TypeId)> = Vec::new();
            for symbol_id in self.scoping.symbol_ids() {
                let span = self.shift_raw_span(self.scoping.symbol_span(symbol_id));
                if span.start <= target_offset && target_offset < span.end {
                    let entry_opt = self
                        .symbols
                        .get(&symbol_id)
                        .or_else(|| self.declared_symbols.get(&symbol_id))
                        .copied();
                    if let Some(entry) = entry_opt {
                        let ty = match entry {
                            BindingEntry::Mono(ty) => ty,
                            BindingEntry::Poly(scheme) => scheme.body,
                        };
                        candidates.push((span, ty));
                    }
                    if let Some(&hint_ty) = self.jsdoc_param_hints.get(&symbol_id) {
                        candidates.push((span, hint_ty));
                    }
                }
            }
            for &(span, ty, _) in &self.hover_types {
                if span.start <= target_offset && target_offset < span.end {
                    candidates.push((span, ty));
                }
            }
            candidates.sort_by_key(|(span, _)| {
                (span.end.saturating_sub(span.start), span.start, span.end)
            });
            for (span, ty) in candidates {
                let members = collect_type_members(&self.solver.arena, ty);
                if !members.is_empty() {
                    member_entries.push((span, members));
                    break;
                }
            }
        }

        if options.collect_hovers || (options.collect_members && options.member_offset.is_none()) {
            for (span, ty, pol) in self.hover_types {
                if options.collect_hovers {
                    let rendered = format_type_with_polarity(&self.solver.arena, ty, pol);
                    hover_entries.push((span, rendered));
                }
                if options.collect_members && options.member_offset.is_none() {
                    let members = collect_type_members(&self.solver.arena, ty);
                    if !members.is_empty() {
                        member_entries.push((span, members));
                    }
                }
            }
        }

        let mut global_comp_map: BTreeMap<String, String> = BTreeMap::new();
        if (options.collect_globals || options.collect_members) && self.read_globals {
            for (name, &entry) in self.globals.iter() {
                let ty = match entry {
                    BindingEntry::Mono(t) => t,
                    BindingEntry::Poly(s) => s.body,
                };
                global_comp_map.insert(
                    name.clone(),
                    format_type_with_polarity(&self.solver.arena, ty, Polarity::Positive),
                );
            }
        }
        let global_completions: Vec<(String, String)> = global_comp_map.into_iter().collect();

        let (diagnostics, type_conflicts) = if options.collect_summary || options.collect_hovers {
            let type_conflicts = self.solver.conflicts()[self.conflict_start..].to_vec();
            let diagnostics = conflicts_to_diagnostics(self.solver, &type_conflicts);
            (diagnostics, type_conflicts)
        } else {
            (Vec::new(), Vec::new())
        };

        let summary = if options.collect_summary {
            let mut all_classes = self.user_classes;
            for (k, v) in self.exported_classes {
                all_classes.insert(k, v);
            }
            ModuleSummary::compact_from(
                self.solver,
                &self.exported_named,
                self.exported_default,
                &self.cjs_named,
                &self.user_globals,
                &all_classes,
                self.default_class,
                self.class_meta,
                &self.exported_predicates,
                self.open_proto_classes,
                self.export_spans,
                self.global_spans,
            )
        } else {
            ModuleSummary::default()
        };

        InferredSlice {
            bindings,
            hover_entries,
            member_entries,
            import_links: self.import_links,
            global_completions,
            diagnostics,
            type_conflicts,
            summary,
        }
    }
}

/// Convert provable solver conflicts into Success-Typing diagnostics with secondary provenance labels.
///
/// Only guaranteed runtime failures (`NotCallable`, `InvalidPropertyAccess`) produce hard errors
/// (Lindahl & Sagonas, PPDP 2006).
fn conflicts_to_diagnostics(solver: &Solver, conflicts: &[TypeConflict]) -> Vec<Diagnostic> {
    let arena = &solver.arena;
    let mut seen = HashSet::new();
    let mut diagnostics = Vec::new();

    for conflict in conflicts {
        // Never attribute a zero-span conflict originating inside a grafted cross-file summary
        // to line 1:1 of the importing file.
        if conflict.span == Span::default() {
            continue;
        }
        // Success Typing finish-time re-check for mutable cells (closure-captured `let`/`var`,
        // class `this._field` cells, and mutated object properties like circular linked lists):
        // if a compatible value (or unconstrained parameter) flowed into the cell anywhere in its
        // lifetime, this access is NOT a guaranteed runtime crash.
        if let Some(src_var) = conflict.source_var
            && solver.var_has_compatible_lower_bound(src_var, conflict.rhs)
        {
            continue;
        }
        let lhs_str = format_type(arena, conflict.lhs);
        let message = match &conflict.reason {
            ConflictReason::NotCallable => format!("cannot call value of type `{lhs_str}`"),
            ConflictReason::InvalidPropertyAccess { property } => {
                if lhs_str == "null" || lhs_str == "undefined" {
                    format!("cannot read property `{property}` of `{lhs_str}`")
                } else {
                    format!("property `{property}` does not exist on `{lhs_str}`")
                }
            }
            ConflictReason::IncompatibleTypes => continue,
        };

        if !seen.insert((conflict.span, message.clone())) {
            continue;
        }

        let mut diag = Diagnostic::error(conflict.span, message);
        if let Some(origin) = conflict.origin_span
            && origin != conflict.span
            && origin != Span::default()
        {
            diag = diag.with_label(origin, format!("value of type `{lhs_str}` originated here"));
        }
        diagnostics.push(diag);
    }

    diagnostics
}

pub(super) fn static_property_key(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str().to_string()),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(str::to_string),
        PropertyKey::NumericLiteral(n) => Some(n.value.to_string()),
        _ => None,
    }
}

pub(super) fn static_string_key(expr: &Expression<'_>) -> Option<String> {
    match expr {
        Expression::StringLiteral(s) => s.value.as_str().map(str::to_string),
        _ => None,
    }
}

pub(super) fn module_export_name_str(name: &ModuleExportName<'_>) -> Option<String> {
    match name {
        ModuleExportName::IdentifierName(id) => Some(id.name.as_str().to_string()),
        ModuleExportName::IdentifierReference(id) => Some(id.name.as_str().to_string()),
        ModuleExportName::StringLiteral(s) => s.value.as_str().map(str::to_string),
    }
}

fn is_vague_jsdoc_type(raw: &str) -> bool {
    matches!(
        raw.trim(),
        "" | "*" | "any" | "unknown" | "Object" | "object" | "Function" | "function" | "{}"
    )
}

fn extract_ctor_return(arena: &jscheck_types::TypeArena, ty: TypeId) -> Option<TypeId> {
    match arena.get(ty) {
        TypeData::Func { ret, .. } => Some(*ret),
        TypeData::Inter(ms) => ms.iter().find_map(|&m| extract_ctor_return(arena, m)),
        _ => None,
    }
}
