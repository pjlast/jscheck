//! Parameter binding, destructuring patterns, default values, and nullishness helpers.
//!
//! Default initializers defer their default lower bound until a concrete `undefined` is
//! observable in the incoming argument (explicit `undefined`, a missing argument, or a union
//! containing `undefined`). A provably non-`undefined` argument never triggers the default,
//! matching `if (x === undefined) { x = default; }`. Opaque `Unknown`/`Dynamic` boundaries
//! must not invent a concrete nullish flow that was never observed. This is a project-specific
//! Success-Typing extension; see `docs/REFERENCES.md` §5.

use std::collections::BTreeMap;

use jscheck_types::{GuardKind, Polarity, Span, TypeData, TypeId, TypeScheme};
use oxc_ast::ast::{BindingPattern, FormalParameters};

use super::{BindingEntry, InferCtx, Undefinedness, static_property_key};

impl<'a, 'e> InferCtx<'a, 'e> {
    pub(super) fn bind_parameters(
        &mut self,
        params: &'a FormalParameters<'a>,
    ) -> (Vec<TypeId>, Option<TypeId>) {
        let mut param_tys = Vec::with_capacity(params.items.len());
        let level = self.level;
        for param in &params.items {
            let span = self.shift_raw_span(param.span);
            let (_, param_ty) = self.solver.arena.fresh_var(level, span);
            let bound_ty = if let Some(init_expr) = &param.initializer {
                let default_ty = self.infer_expression(init_expr);
                self.combine_with_default(param_ty, default_ty, span)
            } else {
                param_ty
            };
            self.bind_pattern(&param.pattern, bound_ty, true, level);
            param_tys.push(param_ty);
        }

        let rest_elem_ty = params.rest.as_ref().map(|rest| {
            let span = self.shift_raw_span(rest.span);
            let (_, elem_ty) = self.solver.arena.fresh_var(level, span);
            let arr_ty = self.solver.arena.array(elem_ty);
            self.bind_pattern(&rest.rest.argument, arr_ty, true, level);
            elem_ty
        });

        (param_tys, rest_elem_ty)
    }

    pub(super) fn bind_pattern(
        &mut self,
        pattern: &'a BindingPattern<'a>,
        val_ty: TypeId,
        is_param: bool,
        generalize_level: u32,
    ) {
        match pattern {
            BindingPattern::BindingIdentifier(ident) => {
                let span = self.shift_raw_span(ident.span);
                let pol = if is_param {
                    Polarity::Negative
                } else {
                    Polarity::Positive
                };
                if let Some(sym_id) = ident.symbol_id.get() {
                    if is_param {
                        self.symbols.insert(sym_id, BindingEntry::Mono(val_ty));
                        self.param_symbols.insert(sym_id, true);
                    } else {
                        let entry = if self.solver.arena.type_level(val_ty) > generalize_level
                            && is_generalizable_value(&self.solver.arena, val_ty, &mut Vec::new())
                        {
                            BindingEntry::Poly(TypeScheme {
                                level: generalize_level,
                                body: val_ty,
                            })
                        } else {
                            BindingEntry::Mono(val_ty)
                        };
                        self.record_symbol(sym_id, entry);
                    }
                }
                self.hover_types.push((span, val_ty, pol));
            }
            BindingPattern::AssignmentPattern(assign) => {
                let span = self.shift_raw_span(assign.span);
                let default_ty = self.infer_expression(&assign.right);
                let combined = self.combine_with_default(val_ty, default_ty, span);
                self.bind_pattern(&assign.left, combined, is_param, generalize_level);
            }
            BindingPattern::ObjectPattern(obj_pat) => {
                let mut seen_keys = Vec::new();
                for prop in &obj_pat.properties {
                    let prop_span = self.shift_raw_span(prop.span);
                    let prop_ty = if let Some(key_name) = static_property_key(&prop.key) {
                        seen_keys.push(key_name.clone());
                        self.constrain_property_read(val_ty, key_name, prop_span)
                    } else {
                        self.solver.arena.unknown()
                    };
                    self.bind_pattern(&prop.value, prop_ty, is_param, generalize_level);
                }
                if let Some(rest) = &obj_pat.rest {
                    let rest_ty = match self.solver.arena.get(val_ty).clone() {
                        TypeData::Object {
                            mut fields, open, ..
                        } => {
                            for k in &seen_keys {
                                fields.remove(k);
                            }
                            self.solver.arena.object(fields, open)
                        }
                        _ => self.solver.arena.object(BTreeMap::new(), true),
                    };
                    self.bind_pattern(&rest.argument, rest_ty, is_param, generalize_level);
                }
            }
            BindingPattern::ArrayPattern(arr_pat) => {
                let span = self.shift_raw_span(arr_pat.span);
                let (_, elem_ty) = self.solver.arena.fresh_var(self.level, span);
                let arr_req = self.solver.arena.array(elem_ty);
                self.solver.constrain(val_ty, arr_req, span);
                for elem in &arr_pat.elements {
                    if let Some(pat) = elem.as_binding_pattern() {
                        self.bind_pattern(pat, elem_ty, is_param, generalize_level);
                    }
                }
                if let Some(rest) = &arr_pat.rest {
                    let rest_arr = self.solver.arena.array(elem_ty);
                    self.bind_pattern(&rest.argument, rest_arr, is_param, generalize_level);
                }
            }
        }
    }

    fn combine_with_default(&mut self, val_ty: TypeId, default_ty: TypeId, span: Span) -> TypeId {
        let mut visited = Vec::new();
        match self.classify_undefinedness(val_ty, &mut visited) {
            Undefinedness::Always => default_ty,
            Undefinedness::Never => val_ty,
            Undefinedness::Maybe => {
                // In JS, default initializers (`x = defaultVal`) trigger whenever `x === undefined`,
                // so `undefined` from the incoming argument never reaches the bound parameter.
                let (_, combined) = self.solver.arena.fresh_var(self.level, span);
                self.solver.add_deferred_guard_filter(
                    val_ty,
                    GuardKind::NotUndefined,
                    combined,
                    span,
                );
                // The default is only a lower bound once inference sees a concrete `undefined`
                // (explicit, missing, or inside a union). A provably non-`undefined` argument
                // (e.g. `"hi"`) never triggers it, and an unconstrained `unknown` argument from
                // an unresolved call/member must stay open instead of acquiring a provable
                // nullish flow.
                self.solver
                    .add_deferred_default_param(val_ty, default_ty, combined, span);
                combined
            }
        }
    }

    fn classify_undefinedness(&self, ty: TypeId, visited: &mut Vec<TypeId>) -> Undefinedness {
        if visited.contains(&ty) {
            return Undefinedness::Maybe;
        }
        visited.push(ty);
        match self.solver.arena.get(ty) {
            TypeData::Prim(jscheck_types::Prim::Undefined) => Undefinedness::Always,
            TypeData::Prim(_)
            | TypeData::LiteralStr(_)
            | TypeData::LiteralBool(_)
            | TypeData::LiteralNum(_)
            | TypeData::Array(_)
            | TypeData::Object { .. }
            | TypeData::Func { .. } => Undefinedness::Never,
            TypeData::Var(v) => {
                let lowers = &self.solver.arena.var(*v).lower_bounds;
                if lowers.is_empty() {
                    return Undefinedness::Maybe;
                }
                let mut saw_undef = false;
                let mut saw_non_undef = false;
                for &lb in lowers {
                    match self.classify_undefinedness(lb, visited) {
                        Undefinedness::Always => saw_undef = true,
                        Undefinedness::Never => saw_non_undef = true,
                        Undefinedness::Maybe => return Undefinedness::Maybe,
                    }
                }
                match (saw_undef, saw_non_undef) {
                    (true, false) => Undefinedness::Always,
                    (false, true) => Undefinedness::Never,
                    _ => Undefinedness::Maybe,
                }
            }
            _ => Undefinedness::Maybe,
        }
    }

    pub(super) fn classify_nullishness(
        &self,
        ty: TypeId,
        visited: &mut Vec<TypeId>,
    ) -> Undefinedness {
        if visited.contains(&ty) {
            return Undefinedness::Maybe;
        }
        visited.push(ty);
        match self.solver.arena.get(ty) {
            TypeData::Prim(jscheck_types::Prim::Null | jscheck_types::Prim::Undefined) => {
                Undefinedness::Always
            }
            TypeData::Prim(_)
            | TypeData::LiteralStr(_)
            | TypeData::LiteralBool(_)
            | TypeData::LiteralNum(_)
            | TypeData::Array(_)
            | TypeData::Object { .. }
            | TypeData::Func { .. } => Undefinedness::Never,
            TypeData::Union(ms) => {
                let mut saw_nullish = false;
                let mut saw_non_nullish = false;
                for &m in ms {
                    match self.classify_nullishness(m, visited) {
                        Undefinedness::Always => saw_nullish = true,
                        Undefinedness::Never => saw_non_nullish = true,
                        Undefinedness::Maybe => return Undefinedness::Maybe,
                    }
                }
                match (saw_nullish, saw_non_nullish) {
                    (true, false) => Undefinedness::Always,
                    (false, true) => Undefinedness::Never,
                    _ => Undefinedness::Maybe,
                }
            }
            TypeData::Var(v) => {
                let lowers = &self.solver.arena.var(*v).lower_bounds;
                if lowers.is_empty() {
                    return Undefinedness::Maybe;
                }
                let mut saw_nullish = false;
                let mut saw_non_nullish = false;
                for &lb in lowers {
                    match self.classify_nullishness(lb, visited) {
                        Undefinedness::Always => saw_nullish = true,
                        Undefinedness::Never => saw_non_nullish = true,
                        Undefinedness::Maybe => return Undefinedness::Maybe,
                    }
                }
                match (saw_nullish, saw_non_nullish) {
                    (true, false) => Undefinedness::Always,
                    (false, true) => Undefinedness::Never,
                    _ => Undefinedness::Maybe,
                }
            }
            _ => Undefinedness::Maybe,
        }
    }

    pub(super) fn strip_nullish(&mut self, ty: TypeId) -> TypeId {
        match self.solver.arena.get(ty).clone() {
            TypeData::Prim(jscheck_types::Prim::Null | jscheck_types::Prim::Undefined) => {
                self.solver.arena.never()
            }
            TypeData::Union(ms) => {
                let kept: Vec<TypeId> = ms.into_iter().map(|m| self.strip_nullish(m)).collect();
                self.solver.arena.union(kept)
            }
            _ => ty,
        }
    }
}

/// Value Restriction (Wright, 1995): only generalize function values (or variables whose lower
/// bounds are functions) into polymorphic `TypeScheme`s. Mutable objects and arrays returned from
/// factory calls (e.g. `const p = createNode(...)`) must stay monomorphic so subsequent field
/// mutations (`p.prev = p; p.next = p;`) update the actual allocation cell rather than throwaway
/// instantiated copies.
fn is_generalizable_value(
    arena: &jscheck_types::TypeArena,
    ty: TypeId,
    visited: &mut Vec<TypeId>,
) -> bool {
    if visited.contains(&ty) {
        return false;
    }
    visited.push(ty);
    match arena.get(ty) {
        TypeData::Func { .. } => true,
        TypeData::Var(v) => {
            let lowers = &arena.var(*v).lower_bounds;
            !lowers.is_empty()
                && lowers
                    .iter()
                    .all(|&lb| is_generalizable_value(arena, lb, visited))
        }
        TypeData::Union(ms) | TypeData::Inter(ms) => {
            !ms.is_empty()
                && ms
                    .iter()
                    .all(|&m| is_generalizable_value(arena, m, visited))
        }
        _ => false,
    }
}
