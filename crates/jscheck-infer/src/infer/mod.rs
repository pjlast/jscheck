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

use std::collections::{BTreeMap, HashMap, HashSet};

use jscheck_types::{
    ClassId, ConflictReason, Polarity, Solver, Span, TypeConflict, TypeId, TypeScheme, format_type,
    format_type_with_polarity,
};
use oxc_ast::ast::{Expression, Function, Program, PropertyKey};
use oxc_semantic::{Scoping, SymbolId};
use oxc_span::GetSpan;

use crate::{BindingInfo, Diagnostic};

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub(crate) enum BindingEntry {
    Mono(TypeId),
    Poly(TypeScheme),
}

/// Metadata recorded for a class declaration to support `extends`, `super()`, and `instanceof`.
#[derive(Clone, Debug)]
pub(crate) struct ClassMeta {
    pub(crate) ctor_scheme: TypeScheme,
    pub(crate) proto_fields: BTreeMap<String, TypeId>,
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
    pub diagnostics: Vec<Diagnostic>,
    pub type_conflicts: Vec<TypeConflict>,
}

impl ScriptEnv {
    pub(crate) fn with_builtins(include_dom: bool) -> Self {
        let mut env = Self::default();
        crate::builtins::populate_builtins(
            &mut env.solver,
            &mut env.globals,
            &mut env.global_classes,
            include_dom,
        );
        env
    }
}

/// Infer types for all statements and bindings in a standalone `program`, shifting spans by `base_offset`.
pub fn infer_program<'a>(
    program: &'a Program<'a>,
    scoping: &'a Scoping,
    base_offset: u32,
) -> InferredSlice {
    let mut env = ScriptEnv::with_builtins(false);
    infer_program_with_env(program, scoping, base_offset, &mut env, true, false)
}

/// Infer types for `program` using a shared [`ScriptEnv`] (used to chain classic HTML `<script>` tags
/// while keeping `<script type="module">` bindings isolated).
pub(crate) fn infer_program_with_env<'a>(
    program: &'a Program<'a>,
    scoping: &'a Scoping,
    base_offset: u32,
    env: &mut ScriptEnv,
    read_globals: bool,
    write_globals: bool,
) -> InferredSlice {
    let mut ctx = InferCtx {
        solver: &mut env.solver,
        globals: &mut env.globals,
        global_classes: &mut env.global_classes,
        class_meta: &mut env.class_meta,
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
        class_ids: HashMap::new(),
        pending_functions: HashMap::new(),
        in_progress_functions: HashMap::new(),
        return_stack: Vec::new(),
        this_stack: Vec::new(),
        ctor_this_fields: None,
        super_ctor_scheme: None,
        terminated: false,
        hover_types: Vec::new(),
    };

    ctx.infer_statements(&program.body);
    ctx.finish()
}

pub(super) struct InferCtx<'a, 'e> {
    pub(super) solver: &'e mut Solver,
    pub(super) globals: &'e mut HashMap<String, BindingEntry>,
    pub(super) global_classes: &'e mut HashMap<String, ClassId>,
    pub(super) class_meta: &'e mut HashMap<ClassId, ClassMeta>,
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
    /// Maps local class declaration symbols to their arena [`ClassId`].
    pub(super) class_ids: HashMap<SymbolId, ClassId>,
    /// Hoisted function declarations in enclosing blocks not yet inferred (demand-driven hoisting).
    pub(super) pending_functions: HashMap<SymbolId, (&'a Function<'a>, u32)>,
    /// Hoisted functions currently being inferred (mapped to their recursion placeholder `TypeId`).
    pub(super) in_progress_functions: HashMap<SymbolId, TypeId>,
    pub(super) return_stack: Vec<ReturnFrame>,
    /// Stack of `this` type variables for enclosing non-arrow functions/methods.
    pub(super) this_stack: Vec<TypeId>,
    /// Instance fields accumulated by `this.prop = val` and `super(...)` inside a class constructor.
    pub(super) ctor_this_fields: Option<BTreeMap<String, TypeId>>,
    /// Superclass constructor scheme when currently inferring a subclass constructor.
    pub(super) super_ctor_scheme: Option<TypeScheme>,
    /// True once control flow in the current path has unconditionally returned or thrown.
    pub(super) terminated: bool,
    pub(super) hover_types: Vec<(Span, TypeId, Polarity)>,
}

impl<'a, 'e> InferCtx<'a, 'e> {
    pub(super) fn record_symbol(&mut self, sym_id: SymbolId, entry: BindingEntry) {
        self.symbols.insert(sym_id, entry);
        self.declared_symbols.insert(sym_id, entry);
        self.symbol_levels.entry(sym_id).or_insert(self.level);
        if self.write_globals
            && self.scoping.symbol_scope_id(sym_id) == self.scoping.root_scope_id()
        {
            let name = self.scoping.symbol_name(sym_id).to_string();
            self.globals.insert(name, entry);
        }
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

    pub(super) fn resolve_entry(&mut self, entry: BindingEntry) -> TypeId {
        match entry {
            BindingEntry::Mono(ty) => ty,
            BindingEntry::Poly(scheme) => self.solver.instantiate(scheme, self.level),
        }
    }

    fn finish(self) -> InferredSlice {
        let mut bindings = Vec::new();
        let mut hover_entries = Vec::new();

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

            let inferred_type = match self
                .symbols
                .get(&symbol_id)
                .or_else(|| self.declared_symbols.get(&symbol_id))
                .copied()
            {
                Some(BindingEntry::Mono(ty)) => {
                    format_type_with_polarity(&self.solver.arena, ty, polarity)
                }
                Some(BindingEntry::Poly(scheme)) => {
                    format_type_with_polarity(&self.solver.arena, scheme.body, Polarity::Positive)
                }
                None => "unknown".to_string(),
            };

            hover_entries.push((span, inferred_type.clone()));
            bindings.push(BindingInfo {
                name,
                span,
                scope_id,
                inferred_type,
            });
        }

        for (span, ty, pol) in self.hover_types {
            let rendered = format_type_with_polarity(&self.solver.arena, ty, pol);
            hover_entries.push((span, rendered));
        }

        let type_conflicts = self.solver.conflicts().to_vec();
        let diagnostics = conflicts_to_diagnostics(&self.solver.arena, &type_conflicts);

        InferredSlice {
            bindings,
            hover_entries,
            diagnostics,
            type_conflicts,
        }
    }
}

/// Convert provable solver conflicts into Success-Typing diagnostics with secondary provenance labels.
///
/// Only guaranteed runtime failures (`NotCallable`, `InvalidPropertyAccess`) produce hard errors
/// (Lindahl & Sagonas, PPDP 2006).
fn conflicts_to_diagnostics(
    arena: &jscheck_types::TypeArena,
    conflicts: &[TypeConflict],
) -> Vec<Diagnostic> {
    let mut seen = HashSet::new();
    let mut diagnostics = Vec::new();

    for conflict in conflicts {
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
