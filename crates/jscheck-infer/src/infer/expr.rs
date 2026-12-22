//! Expression inference: literals, functions, calls, operators, arrays, objects, and assignments.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use jscheck_types::{
    GraftMap, GuardKind, GuardOutcome, Polarity, Span, TypeData, TypeId, TypeScheme,
};
use oxc_ast::ast::{
    Argument, ArrayExpression, ArrayExpressionElement, ArrowFunctionBody, ArrowFunctionExpression,
    AssignmentExpression, AssignmentOperator, AssignmentTarget, BinaryExpression, BinaryOperator,
    CallExpression, ChainElement, ChainExpression, ConditionalExpression, Expression,
    FormalParameters, FunctionBody, LogicalExpression, LogicalOperator, NewExpression,
    ObjectExpression, ObjectPropertyKind, UnaryExpression, UnaryOperator,
};

use crate::jsdoc::JsdocBlock;
use crate::narrow::{extract_facts, extract_this_prop_guards, negate_guard};

use super::{
    BindingEntry, InferCtx, ProtoKey, ReturnFrame, Undefinedness, static_property_key,
    static_string_key,
};

impl<'a, 'e> InferCtx<'a, 'e> {
    pub(super) fn infer_expression(&mut self, expr: &'a Expression<'a>) -> TypeId {
        let span = self.span_of(expr);
        let ty = match expr {
            Expression::StringLiteral(s) => s
                .value
                .as_str()
                .map(|val| self.solver.arena.literal_str(val))
                .unwrap_or_else(|| self.solver.arena.string()),
            Expression::TemplateLiteral(tpl) => {
                for sub_expr in &tpl.expressions {
                    self.infer_expression(sub_expr);
                }
                self.solver.arena.string()
            }
            Expression::NumericLiteral(n) => {
                if n.value.is_finite() {
                    self.solver.arena.literal_num(n.value)
                } else {
                    self.solver.arena.number()
                }
            }
            Expression::BooleanLiteral(b) => self.solver.arena.literal_bool(b.value),
            Expression::NullLiteral(_) => self.solver.arena.null(),
            Expression::BigIntLiteral(_) => self.solver.arena.bigint(),
            Expression::ThisExpression(_) => self
                .this_stack
                .last()
                .copied()
                .unwrap_or_else(|| self.solver.arena.undefined()),
            Expression::ParenthesizedExpression(paren) => {
                let inner = self.infer_expression(&paren.expression);
                if let Some(block) = self.jsdoc.block_at(paren.span.start)
                    && let Some(ty_str) = block.type_tag.as_deref()
                    && self.is_refinable_boundary(inner)
                    && let Some(hint_ty) = self.resolve_jsdoc_type(ty_str)
                {
                    hint_ty
                } else {
                    inner
                }
            }
            Expression::Identifier(ident) => {
                let ref_id = ident.reference_id();
                if let Some(sym_id) = self.scoping.get_reference(ref_id).symbol_id() {
                    if let Some(&hint_ty) = self.jsdoc_param_hints.get(&sym_id) {
                        self.hover_types.push((span, hint_ty, Polarity::Positive));
                    }
                    self.lookup_symbol(sym_id)
                } else if ident.name.as_str() == "undefined" {
                    self.solver.arena.undefined()
                } else if self.read_globals
                    && let Some(&entry) = self.globals.get(ident.name.as_str())
                {
                    self.resolve_entry(entry)
                } else {
                    self.solver.arena.unknown()
                }
            }
            Expression::ArrayExpression(arr) => self.infer_array_expression(arr, span),
            Expression::ObjectExpression(obj) => self.infer_object_expression(obj),
            Expression::StaticMemberExpression(member) => {
                // Inside a branch narrowed on `this.prop` (e.g. `this.ref ? this.ref.x : ...`),
                // use the GuardFilter-narrowed property type directly.
                if matches!(member.object, Expression::ThisExpression(_))
                    && let Some(&narrowed_ty) =
                        self.narrowed_this_props.get(member.property.name.as_str())
                {
                    let prop_span = self.shift_raw_span(member.property.span);
                    self.hover_types
                        .push((prop_span, narrowed_ty, Polarity::Positive));
                    narrowed_ty
                } else if matches!(member.object, Expression::ThisExpression(_))
                    && let Some(ctor_fields) = &self.ctor_this_fields
                    && let Some(&field_ty) = ctor_fields.get(member.property.name.as_str())
                {
                    let prop_span = self.shift_raw_span(member.property.span);
                    self.hover_types
                        .push((prop_span, field_ty, Polarity::Positive));
                    field_ty
                } else {
                    let obj_ty = self.infer_expression(&member.object);
                    let prop_name = member.property.name.as_str().to_string();
                    let prop_span = self.shift_raw_span(member.property.span);
                    let prop_ty = self.constrain_property_read(obj_ty, prop_name, span);
                    self.hover_types
                        .push((prop_span, prop_ty, Polarity::Positive));
                    prop_ty
                }
            }
            Expression::ComputedMemberExpression(member) => {
                let obj_ty = self.infer_expression(&member.object);
                let key_ty = self.infer_expression(&member.expression);
                if let Some(prop_name) = static_string_key(&member.expression) {
                    self.constrain_property_read(obj_ty, prop_name, span)
                } else if matches!(
                    self.solver.arena.get(key_ty),
                    TypeData::Prim(jscheck_types::Prim::Number)
                ) && matches!(self.solver.arena.get(obj_ty), TypeData::Array(_))
                {
                    let (_, elem_ty) = self.solver.arena.fresh_var(self.level, span);
                    let arr_req = self.solver.arena.array(elem_ty);
                    self.solver.constrain(obj_ty, arr_req, span);
                    elem_ty
                } else {
                    let (_, out) = self.solver.arena.fresh_var(self.level, span);
                    self.solver.add_deferred_get_prop(obj_ty, key_ty, out, span);
                    out
                }
            }
            Expression::FunctionExpression(func) => {
                let block = self.jsdoc.block_at(func.span.start);
                self.infer_function_expr_with_jsdoc(func, block)
            }
            Expression::ArrowFunctionExpression(arrow) => {
                let block = self.jsdoc.block_at(arrow.span.start);
                self.infer_arrow_function_with_jsdoc(arrow, block)
            }
            Expression::ClassExpression(class) => self.infer_class(class.as_ref()),
            Expression::CallExpression(call) => self.infer_call_expression(call, span),
            Expression::ChainExpression(chain) => self.infer_chain_expression(chain, span),
            Expression::NewExpression(new_expr) => self.infer_new_expression(new_expr, span),
            Expression::AwaitExpression(await_expr) => {
                let inner = self.infer_expression(&await_expr.argument);
                self.unwrap_promise_type(inner)
            }
            Expression::BinaryExpression(bin) => self.infer_binary_expression(bin, span),
            Expression::UnaryExpression(unary) => self.infer_unary_expression(unary),
            Expression::LogicalExpression(logical) => self.infer_logical_expression(logical, span),
            Expression::ConditionalExpression(cond) => {
                self.infer_conditional_expression(cond, span)
            }
            Expression::AssignmentExpression(assign) => {
                self.infer_assignment_expression(assign, span)
            }
            Expression::UpdateExpression(_) => self.solver.arena.number(),
            _ => self.solver.arena.unknown(),
        };

        self.hover_types.push((span, ty, Polarity::Positive));
        ty
    }

    pub(super) fn infer_function_expr_with_jsdoc(
        &mut self,
        func: &'a oxc_ast::ast::Function<'a>,
        jsdoc_block: Option<&'a JsdocBlock>,
    ) -> TypeId {
        let outer_level = self.level;
        self.level += 1;
        let prev_method_writes = self.class_method_this_writes.take();
        let self_pre = func.id.as_ref().and_then(|id| {
            let sym_id = id.symbol_id.get()?;
            let (_, placeholder) = self
                .solver
                .arena
                .fresh_var(self.level, self.shift_raw_span(id.span));
            self.symbols.insert(sym_id, BindingEntry::Mono(placeholder));
            Some((sym_id, placeholder, self.shift_raw_span(id.span)))
        });
        let fn_ty = self.infer_function_parts_with_jsdoc(
            &func.params,
            func.body.as_deref(),
            func.r#async,
            jsdoc_block,
        );
        self.class_method_this_writes = prev_method_writes;
        if let Some((sym_id, placeholder, id_span)) = self_pre {
            self.solver.constrain(fn_ty, placeholder, id_span);
            self.symbols.insert(sym_id, BindingEntry::Mono(fn_ty));
        }
        self.level = outer_level;
        fn_ty
    }

    pub(super) fn infer_arrow_function_with_jsdoc(
        &mut self,
        arrow: &'a ArrowFunctionExpression<'a>,
        jsdoc_block: Option<&'a JsdocBlock>,
    ) -> TypeId {
        let outer_level = self.level;
        self.level += 1;
        let (param_tys, rest_ty) = self.bind_parameters(&arrow.params);
        if let Some(block) = jsdoc_block {
            self.apply_jsdoc_param_hints(&arrow.params, &param_tys, block);
        }
        let (_, ret_ty) = self
            .solver
            .arena
            .fresh_var(self.level, self.shift_raw_span(arrow.span));

        let prev_terminated = self.terminated;
        self.terminated = false;
        match &arrow.body {
            ArrowFunctionBody::FunctionBody(body) => {
                self.return_stack.push(ReturnFrame {
                    ret_ty,
                    saw_return: false,
                });
                self.infer_statements_with_tail(&body.statements, true);
                let frame = self.return_stack.pop().expect("return frame balanced");
                let body_span = self.shift_raw_span(arrow.span);
                self.finalize_function_return(frame, body_span);
            }
            _ => {
                if let Some(expr) = arrow.body.as_expression() {
                    let body_ty = self.infer_expression(expr);
                    self.solver.constrain(body_ty, ret_ty, self.span_of(expr));
                }
            }
        }
        self.terminated = prev_terminated;

        self.level = outer_level;
        let final_ret = if let Some(block) = jsdoc_block {
            self.refine_return_with_jsdoc(ret_ty, arrow.r#async, block)
        } else if arrow.r#async {
            self.solver.arena.promise(ret_ty)
        } else {
            ret_ty
        };
        self.solver
            .arena
            .func_with_rest(param_tys, rest_ty, final_ret)
    }

    pub(super) fn infer_function_parts(
        &mut self,
        params: &'a FormalParameters<'a>,
        body: Option<&'a FunctionBody<'a>>,
        is_async: bool,
    ) -> TypeId {
        self.infer_function_parts_with_jsdoc(params, body, is_async, None)
    }

    pub(super) fn infer_function_parts_with_jsdoc(
        &mut self,
        params: &'a FormalParameters<'a>,
        body: Option<&'a FunctionBody<'a>>,
        is_async: bool,
        jsdoc_block: Option<&'a JsdocBlock>,
    ) -> TypeId {
        let body_span = body
            .map(|b| self.shift_raw_span(b.span))
            .unwrap_or_else(|| self.shift_raw_span(params.span));
        let (_, this_ty) = self.solver.arena.fresh_var(self.level, body_span);
        self.this_stack.push(this_ty);
        let prev_narrowed_this_props = std::mem::take(&mut self.narrowed_this_props);

        let (param_tys, rest_ty) = self.bind_parameters(params);
        if let Some(block) = jsdoc_block {
            self.apply_jsdoc_param_hints(params, &param_tys, block);
        }
        let (_, ret_ty) = self.solver.arena.fresh_var(self.level, body_span);

        let prev_terminated = self.terminated;
        self.terminated = false;
        let prev_fn_this_props = if self.ctor_this_fields.is_none() {
            self.active_fn_this_props.replace(BTreeSet::new())
        } else {
            None
        };
        if let Some(body) = body {
            self.return_stack.push(ReturnFrame {
                ret_ty,
                saw_return: false,
            });
            self.infer_statements_with_tail(&body.statements, true);
            let frame = self.return_stack.pop().expect("return frame balanced");
            self.finalize_function_return(frame, body_span);
        } else {
            let undef = self.solver.arena.undefined();
            self.solver.constrain(undef, ret_ty, body_span);
        }
        let collected_this_props = if self.ctor_this_fields.is_none() {
            std::mem::replace(&mut self.active_fn_this_props, prev_fn_this_props)
        } else {
            None
        };
        self.terminated = prev_terminated;
        self.narrowed_this_props = prev_narrowed_this_props;
        self.this_stack.pop();

        let final_ret = if let Some(block) = jsdoc_block {
            self.refine_return_with_jsdoc(ret_ty, is_async, block)
        } else if is_async {
            self.solver.arena.promise(ret_ty)
        } else {
            ret_ty
        };
        let fn_ty = self
            .solver
            .arena
            .func_full(Some(this_ty), param_tys, rest_ty, final_ret);
        if let Some(props) = collected_this_props
            && !props.is_empty()
        {
            self.es5_ctor_this_props.insert(fn_ty, props);
        }
        fn_ty
    }

    fn unwrap_promise_type(&mut self, ty: TypeId) -> TypeId {
        let mut leaves = Vec::new();
        let mut visited = Vec::new();
        self.collect_iterable_leaves(ty, &mut leaves, &mut visited);
        if leaves.is_empty() {
            return ty;
        }
        let mut unwrapped = Vec::new();
        for leaf in leaves {
            match *self.solver.arena.get(leaf) {
                TypeData::Promise(inner) => unwrapped.push(inner),
                _ => unwrapped.push(leaf),
            }
        }
        self.solver.arena.union(unwrapped)
    }

    fn finalize_function_return(&mut self, frame: ReturnFrame, span: Span) {
        if !self.terminated {
            // Execution can fall off the end of the function body → implicit `undefined`.
            let undef = self.solver.arena.undefined();
            self.solver.constrain(undef, frame.ret_ty, span);
        } else if !frame.saw_return {
            // Function terminated unconditionally without returning (e.g. `throw`).
            let never = self.solver.arena.never();
            self.solver.constrain(never, frame.ret_ty, span);
        }
    }

    fn infer_call_expression(&mut self, call: &'a CallExpression<'a>, span: Span) -> TypeId {
        // Handle `super(...)` inside a subclass constructor.
        if matches!(call.callee, Expression::Super(_)) {
            return self.infer_super_call(call, span);
        }

        // Detect `Object.defineProperty(this, ...)` / `Object.defineProperties(this, ...)` /
        // `Object.assign(this, ...)` inside a class constructor -> mark instance shape open.
        if self.ctor_this_fields.is_some()
            && let Expression::StaticMemberExpression(member) = &call.callee
            && matches!(
                member.property.name.as_str(),
                "defineProperty" | "defineProperties" | "assign"
            )
            && matches!(&member.object, Expression::Identifier(id) if id.name.as_str() == "Object")
            && call
                .arguments
                .first()
                .and_then(|a| a.as_expression())
                .is_some_and(|e| matches!(e, Expression::ThisExpression(_)))
        {
            self.ctor_this_open = true;
        }

        // Detect `Object.setPrototypeOf(Cls.prototype, ...)`, `Object.defineProperty(Cls.prototype, ...)`,
        // and `Object.defineProperties(Cls.prototype, ...)` -> mark `Cls` (and its subclasses) open.
        if let Expression::StaticMemberExpression(member) = &call.callee
            && matches!(
                member.property.name.as_str(),
                "setPrototypeOf" | "defineProperty" | "defineProperties"
            )
            && matches!(&member.object, Expression::Identifier(id) if id.name.as_str() == "Object")
            && let Some(first_expr) = call.arguments.first().and_then(|a| a.as_expression())
            && let Expression::StaticMemberExpression(proto_mem) = first_expr
            && proto_mem.property.name.as_str() == "prototype"
            && let Some(cls_name) = self.resolve_proto_class_name(&proto_mem.object)
        {
            self.mark_open_proto_class(cls_name);
        }

        // Detect `Object.assign(Fn.prototype, src1, ...)` for ES5 prototype method attachment
        // (and mark `Cls` open when a non-literal dynamic mixin is assigned to `Cls.prototype`).
        if let Expression::StaticMemberExpression(member) = &call.callee
            && member.property.name.as_str() == "assign"
            && matches!(&member.object, Expression::Identifier(id) if id.name.as_str() == "Object")
            && let Some(first_expr) = call.arguments.first().and_then(|a| a.as_expression())
            && let Expression::StaticMemberExpression(proto_mem) = first_expr
            && proto_mem.property.name.as_str() == "prototype"
            && let Some(proto_key) = self.resolve_proto_key(&proto_mem.object)
        {
            let target_ty = self.infer_expression(first_expr);
            let mut has_dynamic_mixin = false;
            for arg in call.arguments.iter().skip(1) {
                if let Some(src_expr) = arg.as_expression() {
                    if !matches!(src_expr, Expression::ObjectExpression(_)) {
                        has_dynamic_mixin = true;
                    }
                    let src_ty = self.infer_expression(src_expr);
                    self.record_es5_prototype_object(proto_key.clone(), src_ty);
                }
            }
            if has_dynamic_mixin
                && let Some(cls_name) = self.resolve_proto_class_name(&proto_mem.object)
            {
                self.mark_open_proto_class(cls_name);
            }
            return target_ty;
        }

        // Handle CommonJS `require("...")` calls.
        if let Expression::Identifier(ident) = &call.callee
            && ident.name.as_str() == "require"
            && self
                .scoping
                .get_reference(ident.reference_id())
                .symbol_id()
                .is_none()
        {
            if let Some(arg) = call.arguments.first().and_then(|a| a.as_expression())
                && let Expression::StringLiteral(lit) = arg
                && let Some(spec) = lit.value.as_str()
                && let Some(&summary) = self.module_imports.get(spec)
            {
                let mut map = GraftMap::new();
                let (entry, _) = self.graft_cjs_module_entry(summary, &mut map);
                self.solver.finish_graft(&summary.solver, &mut map, true);
                return self.resolve_entry(entry);
            }
            return self.solver.arena.dynamic();
        }

        // Detect correlated union dispatch: `table[src.key](src.val)`.
        if let Some(ret_ty) = self.try_infer_correlated_dispatch(call, span) {
            return ret_ty;
        }

        // Detect mutable array element methods: `arr.push(x)` / `arr.unshift(x)`.
        if let Some(ret_ty) = self.try_infer_array_push(call, span) {
            return ret_ty;
        }

        // Detect `fn.call(thisArg, ...args)` explicit `this` invocation.
        if let Some(ret_ty) = self.try_infer_explicit_this_call(call, span) {
            return ret_ty;
        }

        // Determine receiver (`this_ty`) and callee type.
        // Method calls `obj.method(...)` bind `this = obj`; bare calls bind `this = undefined`.
        let (callee_ty, call_this_ty) = match &call.callee {
            Expression::StaticMemberExpression(member) => {
                let obj_ty = self.infer_expression(&member.object);
                let prop_name = member.property.name.as_str().to_string();
                let prop_span = self.shift_raw_span(member.property.span);
                let member_span = self.shift_raw_span(member.span);
                let prop_ty = self.constrain_property_read(obj_ty, prop_name, member_span);
                self.hover_types
                    .push((prop_span, prop_ty, Polarity::Positive));
                self.hover_types
                    .push((member_span, prop_ty, Polarity::Positive));
                (prop_ty, Some(obj_ty))
            }
            Expression::ComputedMemberExpression(member) => {
                let obj_ty = self.infer_expression(&member.object);
                let key_ty = self.infer_expression(&member.expression);
                let member_span = self.shift_raw_span(member.span);
                let prop_ty = if let Some(prop_name) = static_string_key(&member.expression) {
                    self.constrain_property_read(obj_ty, prop_name, member_span)
                } else {
                    let (_, out) = self.solver.arena.fresh_var(self.level, member_span);
                    self.solver
                        .add_deferred_get_prop(obj_ty, key_ty, out, member_span);
                    out
                };
                self.hover_types
                    .push((member_span, prop_ty, Polarity::Positive));
                (prop_ty, Some(obj_ty))
            }
            _ => (
                self.infer_expression(&call.callee),
                Some(self.solver.arena.undefined()),
            ),
        };

        self.constrain_call_with_args(callee_ty, call_this_ty, &call.arguments, span)
    }

    fn constrain_call_with_args(
        &mut self,
        callee_ty: TypeId,
        call_this_ty: Option<TypeId>,
        arguments: &'a [Argument<'a>],
        span: Span,
    ) -> TypeId {
        let mut arg_tys = Vec::with_capacity(arguments.len());
        let mut spread_elem: Option<TypeId> = None;
        for arg in arguments {
            match arg {
                Argument::SpreadElement(spread) => {
                    let spread_span = self.shift_raw_span(spread.span);
                    self.mark_expr_escaped(&spread.argument);
                    let spread_ty = self.infer_expression(&spread.argument);
                    let elem_ty = match spread_elem {
                        Some(existing) => existing,
                        None => {
                            let (_, fresh) = self.solver.arena.fresh_var(self.level, spread_span);
                            spread_elem = Some(fresh);
                            fresh
                        }
                    };
                    let req_arr = self.solver.arena.array(elem_ty);
                    self.solver.constrain(spread_ty, req_arr, spread_span);
                }
                _ => {
                    if let Some(expr) = arg.as_expression() {
                        // Passing a local object/array into another function escapes it.
                        self.mark_expr_escaped(expr);
                        let expr_ty = self.infer_expression(expr);
                        if let Some(elem_ty) = spread_elem {
                            self.solver.constrain(expr_ty, elem_ty, self.span_of(expr));
                        } else {
                            arg_tys.push(expr_ty);
                        }
                    } else if spread_elem.is_none() {
                        arg_tys.push(self.solver.arena.unknown());
                    }
                }
            }
        }

        let (_, ret_ty) = self.solver.arena.fresh_var(self.level, span);
        let call_expect = self
            .solver
            .arena
            .func_full(call_this_ty, arg_tys, spread_elem, ret_ty);
        self.solver.constrain(callee_ty, call_expect, span);

        // Any call at an enclosing scope (e.g. `init();`) may have mutated outer `let`/`var`
        // variables written inside nested functions: promote their live bindings to their shared
        // mutable cells while keeping pre-call synchronous reads exact.
        if !self.closure_written_symbols.is_empty() {
            for &sym_id in &self.closure_written_symbols {
                if let Some(&(_, cell_ty)) = self.mutable_cells.get(&sym_id)
                    && self
                        .symbol_levels
                        .get(&sym_id)
                        .is_some_and(|&lvl| lvl == self.level)
                {
                    self.symbols.insert(sym_id, BindingEntry::Mono(cell_ty));
                }
            }
        }

        ret_ty
    }

    /// Infer optional chaining (`a?.b`, `a?.b.c`, `a?.[k]`, `a.fn?.()`, `a?.b?.()`) with exact
    /// ECMAScript short-circuiting via `GuardFilter` + `ConditionalFlow`:
    /// non-nullish receivers preserve exact types (no spurious `| undefined`), while nullish
    /// receivers short-circuit cleanly to `undefined` with zero false errors.
    fn infer_chain_expression(&mut self, chain: &'a ChainExpression<'a>, span: Span) -> TypeId {
        let mut guards: Vec<TypeId> = Vec::new();
        let val_ty = self.infer_chain_element(&chain.expression, &mut guards);
        let undef = self.solver.arena.undefined();
        let mut result = val_ty;
        for g in guards.into_iter().rev() {
            if self.is_concrete_non_var(g) {
                let mut leaves = Vec::new();
                self.collect_concrete_non_var_leaves(g, &mut leaves);
                let mut can_true = false;
                let mut can_false = false;
                let mut visited = HashSet::new();
                for leaf in leaves {
                    match self
                        .solver
                        .eval_guard_on_leaf(leaf, &GuardKind::NonNullish, &mut visited)
                    {
                        GuardOutcome::AlwaysTrue => can_true = true,
                        GuardOutcome::AlwaysFalse => can_false = true,
                        GuardOutcome::Either => {
                            can_true = true;
                            can_false = true;
                        }
                    }
                }
                result = match (can_true, can_false) {
                    (true, false) => result,
                    (false, true) => undef,
                    (true, true) => self.solver.arena.union(vec![result, undef]),
                    (false, false) => self.solver.arena.never(),
                };
            } else {
                let (_, out) = self.solver.arena.fresh_var(self.level, span);
                self.solver.add_deferred_conditional_flow(
                    g,
                    GuardKind::NonNullish,
                    result,
                    undef,
                    out,
                    span,
                );
                result = out;
            }
        }
        result
    }

    fn infer_chain_element(
        &mut self,
        elem: &'a ChainElement<'a>,
        guards: &mut Vec<TypeId>,
    ) -> TypeId {
        match elem {
            ChainElement::StaticMemberExpression(member) => {
                self.infer_chain_static_member(member, guards)
            }
            ChainElement::ComputedMemberExpression(member) => {
                self.infer_chain_computed_member(member, guards)
            }
            ChainElement::CallExpression(call) => self.infer_chain_call(call, guards),
            ChainElement::TSNonNullExpression(nn) => self.infer_chain_expr(&nn.expression, guards),
            ChainElement::PrivateFieldExpression(_) => self.solver.arena.unknown(),
        }
    }

    fn infer_chain_expr(&mut self, expr: &'a Expression<'a>, guards: &mut Vec<TypeId>) -> TypeId {
        match expr {
            Expression::StaticMemberExpression(member) => {
                self.infer_chain_static_member(member, guards)
            }
            Expression::ComputedMemberExpression(member) => {
                self.infer_chain_computed_member(member, guards)
            }
            Expression::CallExpression(call) => self.infer_chain_call(call, guards),
            Expression::ParenthesizedExpression(p) => self.infer_expression(&p.expression),
            _ => self.infer_expression(expr),
        }
    }

    fn infer_chain_static_member(
        &mut self,
        member: &'a oxc_ast::ast::StaticMemberExpression<'a>,
        guards: &mut Vec<TypeId>,
    ) -> TypeId {
        let mspan = self.shift_raw_span(member.span);
        let mut obj_ty = self.infer_chain_expr(&member.object, guards);
        if member.optional {
            guards.push(obj_ty);
            let (_, non_null) = self.solver.arena.fresh_var(self.level, mspan);
            self.solver
                .add_deferred_guard_filter(obj_ty, GuardKind::NonNullish, non_null, mspan);
            obj_ty = non_null;
        }
        let prop_name = member.property.name.as_str().to_string();
        let prop_span = self.shift_raw_span(member.property.span);
        let prop_ty = self.constrain_property_read(obj_ty, prop_name, mspan);
        self.hover_types
            .push((prop_span, prop_ty, Polarity::Positive));
        self.hover_types.push((mspan, prop_ty, Polarity::Positive));
        prop_ty
    }

    fn infer_chain_computed_member(
        &mut self,
        member: &'a oxc_ast::ast::ComputedMemberExpression<'a>,
        guards: &mut Vec<TypeId>,
    ) -> TypeId {
        let mspan = self.shift_raw_span(member.span);
        let mut obj_ty = self.infer_chain_expr(&member.object, guards);
        let key_ty = self.infer_expression(&member.expression);
        if member.optional {
            guards.push(obj_ty);
            let (_, non_null) = self.solver.arena.fresh_var(self.level, mspan);
            self.solver
                .add_deferred_guard_filter(obj_ty, GuardKind::NonNullish, non_null, mspan);
            obj_ty = non_null;
        }
        let prop_ty = if let Some(prop_name) = static_string_key(&member.expression) {
            self.constrain_property_read(obj_ty, prop_name, mspan)
        } else {
            let (_, out) = self.solver.arena.fresh_var(self.level, mspan);
            self.solver
                .add_deferred_get_prop(obj_ty, key_ty, out, mspan);
            out
        };
        self.hover_types.push((mspan, prop_ty, Polarity::Positive));
        prop_ty
    }

    fn infer_chain_call(
        &mut self,
        call: &'a CallExpression<'a>,
        guards: &mut Vec<TypeId>,
    ) -> TypeId {
        let cspan = self.shift_raw_span(call.span);
        let (raw_callee_ty, call_this_ty) = match &call.callee {
            Expression::StaticMemberExpression(member) => {
                let mspan = self.shift_raw_span(member.span);
                let mut obj_ty = self.infer_chain_expr(&member.object, guards);
                if member.optional {
                    guards.push(obj_ty);
                    let (_, non_null) = self.solver.arena.fresh_var(self.level, mspan);
                    self.solver.add_deferred_guard_filter(
                        obj_ty,
                        GuardKind::NonNullish,
                        non_null,
                        mspan,
                    );
                    obj_ty = non_null;
                }
                let prop_name = member.property.name.as_str().to_string();
                let prop_span = self.shift_raw_span(member.property.span);
                let prop_ty = self.constrain_property_read(obj_ty, prop_name, mspan);
                self.hover_types
                    .push((prop_span, prop_ty, Polarity::Positive));
                self.hover_types.push((mspan, prop_ty, Polarity::Positive));
                (prop_ty, Some(obj_ty))
            }
            Expression::ComputedMemberExpression(member) => {
                let mspan = self.shift_raw_span(member.span);
                let mut obj_ty = self.infer_chain_expr(&member.object, guards);
                let key_ty = self.infer_expression(&member.expression);
                if member.optional {
                    guards.push(obj_ty);
                    let (_, non_null) = self.solver.arena.fresh_var(self.level, mspan);
                    self.solver.add_deferred_guard_filter(
                        obj_ty,
                        GuardKind::NonNullish,
                        non_null,
                        mspan,
                    );
                    obj_ty = non_null;
                }
                let prop_ty = if let Some(prop_name) = static_string_key(&member.expression) {
                    self.constrain_property_read(obj_ty, prop_name, mspan)
                } else {
                    let (_, out) = self.solver.arena.fresh_var(self.level, mspan);
                    self.solver
                        .add_deferred_get_prop(obj_ty, key_ty, out, mspan);
                    out
                };
                self.hover_types.push((mspan, prop_ty, Polarity::Positive));
                (prop_ty, Some(obj_ty))
            }
            _ => (
                self.infer_chain_expr(&call.callee, guards),
                Some(self.solver.arena.undefined()),
            ),
        };

        let callee_ty = if call.optional {
            guards.push(raw_callee_ty);
            let (_, non_null) = self.solver.arena.fresh_var(self.level, cspan);
            self.solver.add_deferred_guard_filter(
                raw_callee_ty,
                GuardKind::NonNullish,
                non_null,
                cspan,
            );
            non_null
        } else {
            raw_callee_ty
        };

        self.constrain_call_with_args(callee_ty, call_this_ty, &call.arguments, cspan)
    }

    fn try_infer_explicit_this_call(
        &mut self,
        call: &'a CallExpression<'a>,
        span: Span,
    ) -> Option<TypeId> {
        let Expression::StaticMemberExpression(member) = &call.callee else {
            return None;
        };
        if member.property.name.as_str() != "call" {
            return None;
        }
        let fn_ty = self.infer_expression(&member.object);
        if !matches!(self.solver.arena.get(fn_ty), TypeData::Func { .. }) {
            return None;
        }
        let this_arg = call
            .arguments
            .first()
            .and_then(|a| a.as_expression())
            .map(|e| self.infer_expression(e))
            .unwrap_or_else(|| self.solver.arena.undefined());
        let mut arg_tys = Vec::new();
        for arg in call.arguments.iter().skip(1) {
            if let Some(expr) = arg.as_expression() {
                arg_tys.push(self.infer_expression(expr));
            }
        }
        let (_, ret_ty) = self.solver.arena.fresh_var(self.level, span);
        let call_expect = self
            .solver
            .arena
            .func_full(Some(this_arg), arg_tys, None, ret_ty);
        self.solver.constrain(fn_ty, call_expect, span);
        Some(ret_ty)
    }

    fn infer_new_expression(&mut self, new_expr: &'a NewExpression<'a>, span: Span) -> TypeId {
        let callee_ty = self.infer_expression(&new_expr.callee);
        let mut arg_tys = Vec::with_capacity(new_expr.arguments.len());
        let mut spread_elem: Option<TypeId> = None;
        for arg in &new_expr.arguments {
            match arg {
                Argument::SpreadElement(spread) => {
                    let spread_span = self.shift_raw_span(spread.span);
                    self.mark_expr_escaped(&spread.argument);
                    let spread_ty = self.infer_expression(&spread.argument);
                    let elem_ty = match spread_elem {
                        Some(existing) => existing,
                        None => {
                            let (_, fresh) = self.solver.arena.fresh_var(self.level, spread_span);
                            spread_elem = Some(fresh);
                            fresh
                        }
                    };
                    let req_arr = self.solver.arena.array(elem_ty);
                    self.solver.constrain(spread_ty, req_arr, spread_span);
                }
                _ => {
                    if let Some(expr) = arg.as_expression() {
                        self.mark_expr_escaped(expr);
                        let expr_ty = self.infer_expression(expr);
                        if let Some(elem_ty) = spread_elem {
                            self.solver.constrain(expr_ty, elem_ty, self.span_of(expr));
                        } else {
                            arg_tys.push(expr_ty);
                        }
                    } else if spread_elem.is_none() {
                        arg_tys.push(self.solver.arena.unknown());
                    }
                }
            }
        }

        // Check whether `new Callee(...)` targets an ES5 constructor function (with `.prototype`
        // methods, `this.prop = ...` writes, or void return) rather than an ES6 class/builtin.
        let mut proto_fields = BTreeMap::new();
        let mut this_prop_names = BTreeSet::new();
        let mut has_es5_proto = false;

        if let Some(proto_key) = self.resolve_proto_key(&new_expr.callee)
            && let Some(proto_map) = self.es5_prototypes.get(&proto_key).cloned()
        {
            has_es5_proto = !proto_map.is_empty();
            for (k, scheme) in proto_map {
                let inst_m = self.solver.instantiate(scheme, self.level);
                proto_fields.insert(k, inst_m);
            }
        }
        let mut callee_proto_fields = BTreeMap::new();
        self.collect_type_prototype_fields(callee_ty, &mut callee_proto_fields);
        if !callee_proto_fields.is_empty() {
            has_es5_proto = true;
            for (k, v) in callee_proto_fields {
                proto_fields.entry(k).or_insert(v);
            }
        }
        self.collect_es5_this_props(&new_expr.callee, callee_ty, &mut this_prop_names);

        let is_void_fn = self.callee_always_returns_undefined(callee_ty);
        let result_ty = if has_es5_proto || !this_prop_names.is_empty() || is_void_fn {
            let mut inst_fields = BTreeMap::new();
            for prop_name in this_prop_names {
                let (_, cell_ty) = self.solver.arena.fresh_var(self.level, span);
                inst_fields.insert(prop_name, cell_ty);
            }
            for (k, v) in proto_fields {
                inst_fields.insert(k, v);
            }
            let inst_obj = self.solver.arena.object(inst_fields, true);
            let (_, ret_ty) = self.solver.arena.fresh_var(self.level, span);
            let call_expect =
                self.solver
                    .arena
                    .func_full(Some(inst_obj), arg_tys, spread_elem, ret_ty);
            self.solver.constrain(callee_ty, call_expect, span);

            let mut visited = Vec::new();
            match self.classify_nullishness(ret_ty, &mut visited) {
                Undefinedness::Never => ret_ty,
                Undefinedness::Always | Undefinedness::Maybe => inst_obj,
            }
        } else {
            let (_, ret_ty) = self.solver.arena.fresh_var(self.level, span);
            let call_expect = self
                .solver
                .arena
                .func_full(None, arg_tys, spread_elem, ret_ty);
            self.solver.constrain(callee_ty, call_expect, span);
            ret_ty
        };

        // Any call at an enclosing scope (e.g. `init();`) may have mutated outer `let`/`var`
        // variables written inside nested functions: promote their live bindings to their shared
        // mutable cells while keeping pre-call synchronous reads exact.
        if !self.closure_written_symbols.is_empty() {
            for &sym_id in &self.closure_written_symbols {
                if let Some(&(_, cell_ty)) = self.mutable_cells.get(&sym_id)
                    && self
                        .symbol_levels
                        .get(&sym_id)
                        .is_some_and(|&lvl| lvl == self.level)
                {
                    self.symbols.insert(sym_id, BindingEntry::Mono(cell_ty));
                }
            }
        }

        result_ty
    }

    fn resolve_proto_class_name(&self, expr: &Expression<'_>) -> Option<String> {
        match expr {
            Expression::Identifier(id) => {
                if let Some(sym_id) = self.scoping.get_reference(id.reference_id()).symbol_id()
                    && let Some(&cid) = self.class_ids.get(&sym_id)
                {
                    return Some(self.solver.arena.class_def(cid).name.clone());
                }
                Some(id.name.as_str().to_string())
            }
            Expression::StaticMemberExpression(mem) => Some(mem.property.name.as_str().to_string()),
            _ => None,
        }
    }

    fn resolve_proto_key(&self, expr: &Expression<'_>) -> Option<ProtoKey> {
        match expr {
            Expression::Identifier(id) => self
                .scoping
                .get_reference(id.reference_id())
                .symbol_id()
                .map(ProtoKey::Sym),
            Expression::StaticMemberExpression(mem) => {
                if let Expression::Identifier(ns_id) = &mem.object {
                    self.scoping
                        .get_reference(ns_id.reference_id())
                        .symbol_id()
                        .map(|sym| ProtoKey::Member(sym, mem.property.name.as_str().to_string()))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn record_es5_prototype_member(&mut self, key: ProtoKey, prop_name: String, val_ty: TypeId) {
        let scheme = TypeScheme {
            level: self.level,
            body: val_ty,
        };
        self.es5_prototypes
            .entry(key.clone())
            .or_default()
            .insert(prop_name, scheme);
        self.sync_es5_prototype_export(&key);
    }

    fn record_es5_prototype_object(&mut self, key: ProtoKey, obj_ty: TypeId) {
        let mut fields = BTreeMap::new();
        let mut visited = Vec::new();
        self.collect_object_fields_for_proto(obj_ty, &mut fields, &mut visited);
        if fields.is_empty() {
            return;
        }
        let entry = self.es5_prototypes.entry(key.clone()).or_default();
        for (k, v) in fields {
            entry.insert(
                k,
                TypeScheme {
                    level: self.level,
                    body: v,
                },
            );
        }
        self.sync_es5_prototype_export(&key);
    }

    /// Keep exported / global ES5 constructor bindings annotated with `{ prototype: { ... } }`
    /// so cross-file importers of ES5 constructors observe their `.prototype` methods!
    fn sync_es5_prototype_export(&mut self, key: &ProtoKey) {
        let ProtoKey::Sym(sym_id) = *key else {
            return;
        };
        let Some(proto_map) = self.es5_prototypes.get(key) else {
            return;
        };
        let mut proto_fields = BTreeMap::new();
        for (k, scheme) in proto_map {
            proto_fields.insert(k.clone(), scheme.body);
        }
        let proto_obj = self.solver.arena.object(proto_fields, true);
        let mut wrapper_fields = BTreeMap::new();
        wrapper_fields.insert("prototype".to_string(), proto_obj);
        let wrapper = self.solver.arena.object(wrapper_fields, true);

        let name = self.scoping.symbol_name(sym_id).to_string();
        let update_entry = |solver: &mut jscheck_types::Solver, entry: BindingEntry| match entry {
            BindingEntry::Mono(ty) => {
                let base = strip_prototype_wrapper(&solver.arena, ty);
                BindingEntry::Mono(solver.arena.inter(vec![base, wrapper]))
            }
            BindingEntry::Poly(scheme) => {
                let base = strip_prototype_wrapper(&solver.arena, scheme.body);
                BindingEntry::Poly(TypeScheme {
                    level: scheme.level,
                    body: solver.arena.inter(vec![base, wrapper]),
                })
            }
        };

        if let Some(&existing) = self.exported_named.get(&name) {
            let updated = update_entry(self.solver, existing);
            self.exported_named.insert(name.clone(), updated);
        }
        if let Some(&existing) = self.user_globals.get(&name) {
            let updated = update_entry(self.solver, existing);
            self.user_globals.insert(name.clone(), updated);
            if self.write_globals {
                self.globals.insert(name, updated);
            }
        }
    }

    fn collect_object_fields_for_proto(
        &self,
        ty: TypeId,
        out: &mut BTreeMap<String, TypeId>,
        visited: &mut Vec<TypeId>,
    ) {
        if visited.contains(&ty) {
            return;
        }
        visited.push(ty);
        match self.solver.arena.get(ty) {
            TypeData::Object { fields, .. } => {
                for (k, &v) in fields {
                    out.insert(k.clone(), v);
                }
            }
            TypeData::Var(v) => {
                for &lb in &self.solver.arena.var(*v).lower_bounds {
                    self.collect_object_fields_for_proto(lb, out, visited);
                }
            }
            TypeData::Inter(ms) => {
                for &m in ms {
                    self.collect_object_fields_for_proto(m, out, visited);
                }
            }
            _ => {}
        }
    }

    fn collect_type_prototype_fields(&self, callee_ty: TypeId, out: &mut BTreeMap<String, TypeId>) {
        let mut visited = Vec::new();
        self.collect_type_prototype_fields_rec(callee_ty, out, &mut visited);
    }

    fn collect_type_prototype_fields_rec(
        &self,
        ty: TypeId,
        out: &mut BTreeMap<String, TypeId>,
        visited: &mut Vec<TypeId>,
    ) {
        if visited.contains(&ty) {
            return;
        }
        visited.push(ty);
        match self.solver.arena.get(ty) {
            TypeData::Object { fields, .. } => {
                if let Some(&proto_ty) = fields.get("prototype") {
                    let mut inner_vis = Vec::new();
                    self.collect_object_fields_for_proto(proto_ty, out, &mut inner_vis);
                }
            }
            TypeData::Inter(ms) => {
                for &m in ms {
                    self.collect_type_prototype_fields_rec(m, out, visited);
                }
            }
            TypeData::Var(v) => {
                for &lb in &self.solver.arena.var(*v).lower_bounds {
                    self.collect_type_prototype_fields_rec(lb, out, visited);
                }
            }
            _ => {}
        }
    }

    fn collect_es5_this_props(
        &self,
        callee_expr: &Expression<'_>,
        callee_ty: TypeId,
        out: &mut BTreeSet<String>,
    ) {
        if let Some(props) = self.es5_ctor_this_props.get(&callee_ty) {
            out.extend(props.iter().cloned());
        }
        if let Expression::Identifier(id) = callee_expr
            && let Some(sym_id) = self.scoping.get_reference(id.reference_id()).symbol_id()
            && let Some(entry) = self
                .symbols
                .get(&sym_id)
                .or_else(|| self.hoisted_schemes.get(&sym_id))
        {
            let body_ty = match *entry {
                BindingEntry::Mono(t) => t,
                BindingEntry::Poly(s) => s.body,
            };
            if let Some(props) = self.es5_ctor_this_props.get(&body_ty) {
                out.extend(props.iter().cloned());
            }
        }
        if let TypeData::Var(v) = self.solver.arena.get(callee_ty) {
            for &lb in &self.solver.arena.var(*v).lower_bounds {
                if let Some(props) = self.es5_ctor_this_props.get(&lb) {
                    out.extend(props.iter().cloned());
                }
            }
        }
    }

    fn callee_always_returns_undefined(&self, callee_ty: TypeId) -> bool {
        match self.solver.arena.get(callee_ty) {
            TypeData::Func { ret, .. } => {
                let mut visited = Vec::new();
                self.classify_nullishness(*ret, &mut visited) == Undefinedness::Always
            }
            TypeData::Inter(ms) => ms.iter().any(|&m| self.callee_always_returns_undefined(m)),
            _ => false,
        }
    }

    fn infer_super_call(&mut self, call: &'a CallExpression<'a>, span: Span) -> TypeId {
        let mut arg_tys = Vec::with_capacity(call.arguments.len());
        for arg in &call.arguments {
            if let Some(expr) = arg.as_expression() {
                arg_tys.push(self.infer_expression(expr));
            }
        }
        let Some(super_scheme) = self.super_ctor_scheme else {
            self.ctor_this_open = true;
            return self.solver.arena.unknown();
        };
        let parent_ctor = self.solver.instantiate(super_scheme, self.level);
        let (_, ret_ty) = self.solver.arena.fresh_var(self.level, span);
        let call_expect = self.solver.arena.func_full(None, arg_tys, None, ret_ty);
        self.solver.constrain(parent_ctor, call_expect, span);

        // Merge fields initialized by parent constructor into current subclass `ctor_this_fields`.
        let mut parent_objs = Vec::new();
        let mut visited = Vec::new();
        self.collect_iterable_leaves(ret_ty, &mut parent_objs, &mut visited);
        let mut saw_concrete_obj = false;
        for obj in parent_objs {
            if let TypeData::Object { fields, open, .. } = self.solver.arena.get(obj).clone() {
                saw_concrete_obj = true;
                if open {
                    self.ctor_this_open = true;
                }
                if let Some(ctor_fields) = self.ctor_this_fields.as_mut() {
                    for (k, v) in fields {
                        ctor_fields.insert(k, v);
                    }
                }
            }
        }
        if !saw_concrete_obj {
            self.ctor_this_open = true;
        }
        ret_ty
    }

    fn try_infer_array_push(&mut self, call: &'a CallExpression<'a>, span: Span) -> Option<TypeId> {
        let Expression::StaticMemberExpression(member) = &call.callee else {
            return None;
        };
        let method = member.property.name.as_str();
        if method != "push" && method != "unshift" {
            return None;
        }
        let arr_ty = self.infer_expression(&member.object);
        // Only intercept when receiver is an Array or an unconstrained/array-bearing Var
        // (never hijack custom objects that define their own `push` method!).
        if !self.could_be_array_without_custom_method(arr_ty, method) {
            return None;
        }
        for arg in &call.arguments {
            match arg {
                Argument::SpreadElement(spread) => {
                    let spread_span = self.shift_raw_span(spread.span);
                    let spread_ty = self.infer_expression(&spread.argument);
                    let (_, elem_ty) = self.solver.arena.fresh_var(self.level, spread_span);
                    let req_arr = self.solver.arena.array(elem_ty);
                    self.solver.constrain(spread_ty, req_arr, spread_span);
                    self.solver.add_deferred_array_push(arr_ty, elem_ty, span);
                }
                _ => {
                    if let Some(expr) = arg.as_expression() {
                        self.mark_expr_escaped(expr);
                        let elem_ty = self.infer_expression(expr);
                        self.solver.add_deferred_array_push(arr_ty, elem_ty, span);
                    }
                }
            }
        }
        Some(self.solver.arena.number())
    }

    fn could_be_array_without_custom_method(&self, ty: TypeId, method: &str) -> bool {
        match self.solver.arena.get(ty) {
            TypeData::Array(_) => true,
            TypeData::Object { fields, .. } => !fields.contains_key(method) && false,
            TypeData::Var(v) => {
                let lowers = &self.solver.arena.var(*v).lower_bounds;
                if lowers.is_empty() {
                    true
                } else {
                    lowers
                        .iter()
                        .any(|&lb| matches!(self.solver.arena.get(lb), TypeData::Array(_)))
                }
            }
            _ => false,
        }
    }

    fn try_infer_correlated_dispatch(
        &mut self,
        call: &'a CallExpression<'a>,
        span: Span,
    ) -> Option<TypeId> {
        let Expression::ComputedMemberExpression(callee_member) = &call.callee else {
            return None;
        };
        let Expression::StaticMemberExpression(key_member) = &callee_member.expression else {
            return None;
        };
        let Expression::Identifier(src_key_ident) = &key_member.object else {
            return None;
        };
        if call.arguments.len() != 1 {
            return None;
        }
        let arg_expr = call.arguments[0].as_expression()?;
        let Expression::StaticMemberExpression(val_member) = arg_expr else {
            return None;
        };
        let Expression::Identifier(src_val_ident) = &val_member.object else {
            return None;
        };

        let key_sym = self
            .scoping
            .get_reference(src_key_ident.reference_id())
            .symbol_id()?;
        let val_sym = self
            .scoping
            .get_reference(src_val_ident.reference_id())
            .symbol_id()?;
        if key_sym != val_sym {
            return None;
        }

        let table_ty = self.infer_expression(&callee_member.object);
        let src_ty = self.lookup_symbol(key_sym);
        let (_, ret_ty) = self.solver.arena.fresh_var(self.level, span);
        self.solver.add_deferred_correlated_call(
            table_ty,
            src_ty,
            key_member.property.name.as_str().to_string(),
            val_member.property.name.as_str().to_string(),
            ret_ty,
            span,
        );
        Some(ret_ty)
    }

    fn infer_binary_expression(&mut self, bin: &'a BinaryExpression<'a>, span: Span) -> TypeId {
        let lhs = self.infer_expression(&bin.left);
        let rhs = self.infer_expression(&bin.right);
        match bin.operator {
            BinaryOperator::Addition => {
                let (_, out) = self.solver.arena.fresh_var(self.level, span);
                self.solver.add_deferred_add(lhs, rhs, out, span);
                out
            }
            BinaryOperator::Subtraction
            | BinaryOperator::Multiplication
            | BinaryOperator::Division
            | BinaryOperator::Remainder
            | BinaryOperator::Exponential
            | BinaryOperator::ShiftLeft
            | BinaryOperator::ShiftRight
            | BinaryOperator::ShiftRightZeroFill
            | BinaryOperator::BitwiseOR
            | BinaryOperator::BitwiseXOR
            | BinaryOperator::BitwiseAnd => {
                if matches!(
                    (self.solver.arena.get(lhs), self.solver.arena.get(rhs)),
                    (
                        TypeData::Prim(jscheck_types::Prim::BigInt),
                        TypeData::Prim(jscheck_types::Prim::BigInt)
                    )
                ) {
                    self.solver.arena.bigint()
                } else {
                    self.solver.arena.number()
                }
            }
            BinaryOperator::Equality
            | BinaryOperator::Inequality
            | BinaryOperator::StrictEquality
            | BinaryOperator::StrictInequality
            | BinaryOperator::LessThan
            | BinaryOperator::LessEqualThan
            | BinaryOperator::GreaterThan
            | BinaryOperator::GreaterEqualThan
            | BinaryOperator::In
            | BinaryOperator::Instanceof => self.solver.arena.boolean(),
        }
    }

    fn infer_unary_expression(&mut self, unary: &'a UnaryExpression<'a>) -> TypeId {
        let arg_ty = self.infer_expression(&unary.argument);
        match unary.operator {
            UnaryOperator::LogicalNot | UnaryOperator::Delete => self.solver.arena.boolean(),
            UnaryOperator::Typeof => self.solver.arena.string(),
            UnaryOperator::UnaryPlus | UnaryOperator::UnaryNegation => {
                // Fold unary +/- on a numeric literal (`-4`, `+4`); anything
                // else coerces to a plain `number`.
                if let Some(value) = self.solver.arena.get(arg_ty).literal_num_value() {
                    let folded = if unary.operator == UnaryOperator::UnaryNegation {
                        -value
                    } else {
                        value
                    };
                    if folded.is_finite() {
                        return self.solver.arena.literal_num(folded);
                    }
                }
                self.solver.arena.number()
            }
            UnaryOperator::BitwiseNot => self.solver.arena.number(),
            UnaryOperator::Void => self.solver.arena.undefined(),
        }
    }

    fn infer_logical_expression(
        &mut self,
        logical: &'a LogicalExpression<'a>,
        span: Span,
    ) -> TypeId {
        let branch_guard = self.extract_resolved_branch_guard(&logical.left);
        let lhs = self.infer_expression(&logical.left);
        // Short-circuit narrowing: the RHS of `a && b` only runs when `a` is truthy,
        // and the RHS of `a || b` only runs when `a` is falsy.
        let rhs = match logical.operator {
            LogicalOperator::And => {
                let facts = extract_facts(&logical.left, self.scoping, true);
                let this_guards = extract_this_prop_guards(&logical.left, self.scoping, true);
                if facts.is_empty() && this_guards.is_empty() && branch_guard.is_none() {
                    self.infer_expression(&logical.right)
                } else {
                    let base_symbols = self.symbols.clone();
                    let base_this_props = self.narrowed_this_props.clone();
                    self.apply_narrow_facts(&facts, span);
                    self.apply_this_prop_guards(&this_guards, span);
                    if let Some((guard_sym, scrutinee_ty, ref guard)) = branch_guard {
                        self.apply_fallback_guard_filter(
                            &base_symbols,
                            guard_sym,
                            scrutinee_ty,
                            guard.clone(),
                            span,
                        );
                    }
                    let r = self.infer_expression(&logical.right);
                    self.symbols = base_symbols;
                    self.narrowed_this_props = base_this_props;
                    r
                }
            }
            LogicalOperator::Or => {
                let facts = extract_facts(&logical.left, self.scoping, false);
                let this_guards = extract_this_prop_guards(&logical.left, self.scoping, false);
                if facts.is_empty() && this_guards.is_empty() && branch_guard.is_none() {
                    self.infer_expression(&logical.right)
                } else {
                    let base_symbols = self.symbols.clone();
                    let base_this_props = self.narrowed_this_props.clone();
                    self.apply_narrow_facts(&facts, span);
                    self.apply_this_prop_guards(&this_guards, span);
                    if let Some((guard_sym, scrutinee_ty, ref guard)) = branch_guard {
                        self.apply_fallback_guard_filter(
                            &base_symbols,
                            guard_sym,
                            scrutinee_ty,
                            negate_guard(guard.clone()),
                            span,
                        );
                    }
                    let r = self.infer_expression(&logical.right);
                    self.symbols = base_symbols;
                    self.narrowed_this_props = base_this_props;
                    r
                }
            }
            LogicalOperator::Coalesce => self.infer_expression(&logical.right),
        };
        match logical.operator {
            LogicalOperator::Coalesce => {
                if self.is_concrete_non_var(lhs) {
                    return self.eval_concrete_logical(lhs, rhs, GuardKind::NonNullish, true);
                }
                let mut visited = Vec::new();
                match self.classify_nullishness(lhs, &mut visited) {
                    Undefinedness::Always => rhs,
                    Undefinedness::Never => lhs,
                    Undefinedness::Maybe => {
                        let (_, non_nullish) = self.solver.arena.fresh_var(self.level, span);
                        self.solver.add_deferred_guard_filter(
                            lhs,
                            GuardKind::NonNullish,
                            non_nullish,
                            span,
                        );
                        let (_, out) = self.solver.arena.fresh_var(self.level, span);
                        self.solver.add_deferred_conditional_flow(
                            lhs,
                            GuardKind::NonNullish,
                            non_nullish,
                            rhs,
                            out,
                            span,
                        );
                        out
                    }
                }
            }
            LogicalOperator::Or => {
                if self.is_concrete_non_var(lhs) {
                    return self.eval_concrete_logical(lhs, rhs, GuardKind::Truthy, true);
                }
                let mut visited = Vec::new();
                match self.classify_nullishness(lhs, &mut visited) {
                    Undefinedness::Always => rhs,
                    _ => {
                        let (_, lhs_truthy) = self.solver.arena.fresh_var(self.level, span);
                        self.solver.add_deferred_guard_filter(
                            lhs,
                            GuardKind::Truthy,
                            lhs_truthy,
                            span,
                        );
                        let (_, out) = self.solver.arena.fresh_var(self.level, span);
                        self.solver.add_deferred_conditional_flow(
                            lhs,
                            GuardKind::Truthy,
                            lhs_truthy,
                            rhs,
                            out,
                            span,
                        );
                        out
                    }
                }
            }
            LogicalOperator::And => {
                if self.is_concrete_non_var(lhs) {
                    return self.eval_concrete_logical(lhs, rhs, GuardKind::Truthy, false);
                }
                let mut visited = Vec::new();
                match self.classify_nullishness(lhs, &mut visited) {
                    Undefinedness::Always => lhs,
                    _ => {
                        let (_, lhs_falsy) = self.solver.arena.fresh_var(self.level, span);
                        self.solver.add_deferred_guard_filter(
                            lhs,
                            GuardKind::Falsy,
                            lhs_falsy,
                            span,
                        );
                        let (_, out) = self.solver.arena.fresh_var(self.level, span);
                        self.solver.add_deferred_conditional_flow(
                            lhs,
                            GuardKind::Truthy,
                            rhs,
                            lhs_falsy,
                            out,
                            span,
                        );
                        out
                    }
                }
            }
        }
    }

    /// Returns `true` if `ty` contains no `TypeData::Var` (directly or inside a `Union`),
    /// meaning its concrete leaves are fixed and cannot receive future lower bounds.
    fn is_concrete_non_var(&self, ty: TypeId) -> bool {
        match self.solver.arena.get(ty) {
            TypeData::Var(_) => false,
            TypeData::Union(ms) => ms.iter().all(|&m| self.is_concrete_non_var(m)),
            _ => true,
        }
    }

    fn collect_concrete_non_var_leaves(&self, ty: TypeId, out: &mut Vec<TypeId>) {
        match self.solver.arena.get(ty) {
            TypeData::Union(ms) => {
                for &m in ms {
                    self.collect_concrete_non_var_leaves(m, out);
                }
            }
            TypeData::Never => {}
            _ => {
                if !out.contains(&ty) {
                    out.push(ty);
                }
            }
        }
    }

    /// Fast-path logical `??`, `||` (`short_circuit_on_true = true`) and `&&` (`false`) when
    /// `lhs` is already a concrete non-variable type — avoiding deferred `GuardFilter` and
    /// `ConditionalFlow` allocations on hot boolean chains like `a > 0 && b > 0 && c > 0`.
    fn eval_concrete_logical(
        &mut self,
        lhs: TypeId,
        rhs: TypeId,
        guard: GuardKind,
        short_circuit_on_true: bool,
    ) -> TypeId {
        let mut leaves = Vec::new();
        self.collect_concrete_non_var_leaves(lhs, &mut leaves);
        let mut can_true = false;
        let mut can_false = false;
        let mut passing = Vec::new();
        let mut failing = Vec::new();
        let mut visited = HashSet::new();
        for leaf in leaves {
            match self.solver.eval_guard_on_leaf(leaf, &guard, &mut visited) {
                GuardOutcome::AlwaysTrue => {
                    can_true = true;
                    passing.push(leaf);
                }
                GuardOutcome::AlwaysFalse => {
                    can_false = true;
                    failing.push(leaf);
                }
                GuardOutcome::Either => {
                    can_true = true;
                    can_false = true;
                    passing.push(leaf);
                    failing.push(leaf);
                }
            }
        }
        if short_circuit_on_true {
            match (can_true, can_false) {
                (true, false) => lhs,
                (false, true) => rhs,
                (true, true) => {
                    passing.push(rhs);
                    self.solver.arena.union(passing)
                }
                (false, false) => self.solver.arena.never(),
            }
        } else {
            match (can_true, can_false) {
                (true, false) => rhs,
                (false, true) => lhs,
                (true, true) => {
                    failing.push(rhs);
                    self.solver.arena.union(failing)
                }
                (false, false) => self.solver.arena.never(),
            }
        }
    }

    fn infer_conditional_expression(
        &mut self,
        cond: &'a ConditionalExpression<'a>,
        span: Span,
    ) -> TypeId {
        let branch_guard = self.extract_resolved_branch_guard(&cond.test);
        self.infer_expression(&cond.test);
        let base_symbols = self.symbols.clone();
        let base_this_props = self.narrowed_this_props.clone();
        let then_facts = extract_facts(&cond.test, self.scoping, true);
        let else_facts = extract_facts(&cond.test, self.scoping, false);
        let then_this_guards = extract_this_prop_guards(&cond.test, self.scoping, true);
        let else_this_guards = extract_this_prop_guards(&cond.test, self.scoping, false);

        self.apply_narrow_facts(&then_facts, span);
        self.apply_this_prop_guards(&then_this_guards, span);
        if let Some((guard_sym, scrutinee_ty, ref guard)) = branch_guard {
            self.apply_fallback_guard_filter(
                &base_symbols,
                guard_sym,
                scrutinee_ty,
                guard.clone(),
                span,
            );
        }
        let cons_ty = self.infer_expression(&cond.consequent);
        let cons_symbols = std::mem::replace(&mut self.symbols, base_symbols.clone());
        self.narrowed_this_props = base_this_props.clone();

        self.apply_narrow_facts(&else_facts, span);
        self.apply_this_prop_guards(&else_this_guards, span);
        if let Some((guard_sym, scrutinee_ty, ref guard)) = branch_guard {
            self.apply_fallback_guard_filter(
                &base_symbols,
                guard_sym,
                scrutinee_ty,
                negate_guard(guard.clone()),
                span,
            );
        }
        let alt_ty = self.infer_expression(&cond.alternate);
        let alt_symbols = std::mem::take(&mut self.symbols);
        self.narrowed_this_props = base_this_props;

        self.symbols = self.merge_env_list(vec![cons_symbols, alt_symbols], span);

        let (_, out) = self.solver.arena.fresh_var(self.level, span);
        if let Some((_, scrutinee_ty, guard)) = branch_guard {
            self.solver.add_deferred_conditional_flow(
                scrutinee_ty,
                guard,
                cons_ty,
                alt_ty,
                out,
                span,
            );
        } else {
            self.solver
                .constrain(cons_ty, out, self.span_of(&cond.consequent));
            self.solver
                .constrain(alt_ty, out, self.span_of(&cond.alternate));
        }
        out
    }

    fn infer_assignment_expression(
        &mut self,
        assign: &'a AssignmentExpression<'a>,
        span: Span,
    ) -> TypeId {
        // CommonJS `module.exports = ...` and `exports.foo = ...` / `module.exports.foo = ...`.
        if assign.operator == AssignmentOperator::Assign
            && let Some(ty) = self.try_infer_cjs_export_assignment(assign)
        {
            return ty;
        }

        let rhs_ty = self.infer_expression(&assign.right);
        let new_ty = match assign.operator {
            AssignmentOperator::Assign => rhs_ty,
            AssignmentOperator::Addition => {
                let lhs_ty = self.read_assignment_target(&assign.left);
                let (_, out) = self.solver.arena.fresh_var(self.level, span);
                self.solver.add_deferred_add(lhs_ty, rhs_ty, out, span);
                out
            }
            AssignmentOperator::Subtraction
            | AssignmentOperator::Multiplication
            | AssignmentOperator::Division
            | AssignmentOperator::Remainder
            | AssignmentOperator::Exponential
            | AssignmentOperator::ShiftLeft
            | AssignmentOperator::ShiftRight
            | AssignmentOperator::ShiftRightZeroFill
            | AssignmentOperator::BitwiseOR
            | AssignmentOperator::BitwiseXOR
            | AssignmentOperator::BitwiseAnd => self.solver.arena.number(),
            AssignmentOperator::LogicalOr | AssignmentOperator::LogicalNullish => {
                let lhs_ty = self.read_assignment_target(&assign.left);
                let mut visited = Vec::new();
                match self.classify_nullishness(lhs_ty, &mut visited) {
                    Undefinedness::Always => rhs_ty,
                    Undefinedness::Never => lhs_ty,
                    Undefinedness::Maybe => {
                        let (_, out) = self.solver.arena.fresh_var(self.level, span);
                        let non_nullish = self.strip_nullish(lhs_ty);
                        self.solver.constrain(non_nullish, out, span);
                        self.solver.constrain(rhs_ty, out, span);
                        out
                    }
                }
            }
            AssignmentOperator::LogicalAnd => {
                let lhs_ty = self.read_assignment_target(&assign.left);
                let (_, out) = self.solver.arena.fresh_var(self.level, span);
                self.solver.constrain(lhs_ty, out, span);
                self.solver.constrain(rhs_ty, out, span);
                out
            }
        };

        match &assign.left {
            AssignmentTarget::AssignmentTargetIdentifier(ident) => {
                self.mark_expr_escaped(&assign.right);
                let ref_id = ident.reference_id();
                if let Some(sym_id) = self.scoping.get_reference(ref_id).symbol_id() {
                    // Flow into the shared lifetime cell if this binding is a mutable `let`/`var`.
                    if let Some(&(_, cell_ty)) = self.mutable_cells.get(&sym_id) {
                        self.solver.constrain(new_ty, cell_ty, span);
                    } else if let Some(&decl_level) = self.symbol_levels.get(&sym_id)
                        && self.level > decl_level
                        && let Some(BindingEntry::Mono(prev_ty)) =
                            self.symbols.get(&sym_id).copied()
                        && matches!(self.solver.arena.get(prev_ty), TypeData::Var(_))
                    {
                        // Mutating an outer binding without a dedicated mutable cell (e.g. a
                        // parameter reassigned inside a nested closure).
                        self.solver.constrain(new_ty, prev_ty, span);
                    }
                    self.record_symbol(sym_id, BindingEntry::Mono(new_ty));
                    self.hover_types.push((
                        self.shift_raw_span(ident.span),
                        new_ty,
                        Polarity::Positive,
                    ));
                }
            }
            AssignmentTarget::StaticMemberExpression(member) => {
                self.mark_expr_escaped(&assign.right);
                let prop_name = member.property.name.as_str().to_string();
                let prop_span = self.shift_raw_span(member.property.span);
                self.hover_types
                    .push((prop_span, new_ty, Polarity::Positive));

                if matches!(member.object, Expression::ThisExpression(_)) {
                    self.narrowed_this_props.remove(&prop_name);
                }

                // Inside a class constructor, `this.prop = val` defines (or flows into) the
                // shared instance field cell so earlier callbacks in `constructor` observe writes.
                if matches!(member.object, Expression::ThisExpression(_))
                    && self.ctor_this_fields.is_some()
                {
                    let existing_cell = self
                        .ctor_this_fields
                        .as_ref()
                        .and_then(|f| f.get(&prop_name).copied())
                        .filter(|&t| matches!(self.solver.arena.get(t), TypeData::Var(_)));
                    let cell_ty = if let Some(existing) = existing_cell {
                        existing
                    } else {
                        let (_, cell) = self.solver.arena.fresh_var(self.level, prop_span);
                        if let Some(ctor_fields) = self.ctor_this_fields.as_mut() {
                            ctor_fields.insert(prop_name, cell);
                        }
                        cell
                    };
                    self.solver.constrain(new_ty, cell_ty, prop_span);
                    return new_ty;
                }

                // Inside a non-static class method, record `this.prop = val` writes so they flow
                // back into the class's instance field cells after the constructor runs.
                if matches!(member.object, Expression::ThisExpression(_))
                    && let Some(writes) = self.class_method_this_writes.as_mut()
                {
                    writes
                        .entry(prop_name.clone())
                        .or_default()
                        .push((new_ty, prop_span));
                }

                // Inside a regular function, record `this.prop = val` property names so
                // ES5 constructor calls (`new Fn(...)`) allocate cells for those fields.
                if matches!(member.object, Expression::ThisExpression(_))
                    && let Some(props) = self.active_fn_this_props.as_mut()
                {
                    props.insert(prop_name.clone());
                }

                // ES5 prototype method attachment: `Fn.prototype.method = ...` or `NS.Fn.prototype.method = ...`.
                if let Expression::StaticMemberExpression(inner_mem) = &member.object
                    && inner_mem.property.name.as_str() == "prototype"
                    && let Some(proto_key) = self.resolve_proto_key(&inner_mem.object)
                {
                    self.record_es5_prototype_member(proto_key, prop_name, new_ty);
                    return new_ty;
                }

                // ES5 whole-prototype assignment: `Fn.prototype = { ... }`.
                if prop_name == "prototype"
                    && let Some(proto_key) = self.resolve_proto_key(&member.object)
                {
                    self.record_es5_prototype_object(proto_key, new_ty);
                    return new_ty;
                }

                // Local strong update if mutating an unescaped local object literal (including
                // phi-merged objects after conditional branches and nested static paths like
                // `data.data.index = ...`).
                if let Some((sym_id, path)) = self.extract_static_member_path(&member.object)
                    && self.try_strong_update_nested(
                        sym_id,
                        &path,
                        Some(prop_name.clone()),
                        new_ty,
                        prop_span,
                    )
                {
                    return new_ty;
                }

                // Escaped, aliased, or parameter object: perform monotonic weak update.
                let base_ty = self.infer_expression(&member.object);
                self.solver
                    .add_deferred_write_prop(base_ty, prop_name, new_ty, span);
            }
            AssignmentTarget::ComputedMemberExpression(member) => {
                self.mark_expr_escaped(&assign.right);
                let _key_ty = self.infer_expression(&member.expression);
                let static_key = static_string_key(&member.expression);
                // Dynamic prototype extension: `Cls.prototype[dynamicKey] = ...`
                if static_key.is_none()
                    && let Expression::StaticMemberExpression(proto_mem) = &member.object
                    && proto_mem.property.name.as_str() == "prototype"
                    && let Some(cls_name) = self.resolve_proto_class_name(&proto_mem.object)
                {
                    self.mark_open_proto_class(cls_name);
                }
                // Local strong update on unescaped object literal paths:
                // - static string key (`obj["foo"] = v`) adds `"foo"` strongly
                // - dynamic key (`data.data.attributes[k] = v`) marks the target object `open: true`
                if let Some((sym_id, path)) = self.extract_static_member_path(&member.object)
                    && self.try_strong_update_nested(
                        sym_id,
                        &path,
                        static_key.clone(),
                        new_ty,
                        self.shift_raw_span(member.span),
                    )
                {
                    return new_ty;
                }
                let base_ty = self.infer_expression(&member.object);
                if let Some(prop_name) = static_key {
                    self.solver
                        .add_deferred_write_prop(base_ty, prop_name, new_ty, span);
                }
            }
            _ => {}
        }
        new_ty
    }

    fn extract_static_member_path(
        &self,
        expr: &Expression<'_>,
    ) -> Option<(oxc_semantic::SymbolId, Vec<String>)> {
        match expr {
            Expression::Identifier(id) => self
                .scoping
                .get_reference(id.reference_id())
                .symbol_id()
                .map(|sym| (sym, Vec::new())),
            Expression::StaticMemberExpression(mem) => {
                let (sym, mut path) = self.extract_static_member_path(&mem.object)?;
                if path.len() >= 8 {
                    return None;
                }
                path.push(mem.property.name.as_str().to_string());
                Some((sym, path))
            }
            _ => None,
        }
    }

    /// Perform a local strong update along `sym_id.path[0]....path[k-1]` for an unescaped local
    /// object literal (including phi-merged local objects after conditional branches).
    ///
    /// - When `leaf_prop` is `Some(name)`: strongly inserts/updates `name` with a fresh cell.
    /// - When `leaf_prop` is `None` (dynamic computed key `obj[k] = v`): marks the leaf `Object`
    ///   as `open: true` so subsequent dynamic/keyed reads never emit false missing-property errors.
    fn try_strong_update_nested(
        &mut self,
        sym_id: oxc_semantic::SymbolId,
        path: &[String],
        leaf_prop: Option<String>,
        new_ty: TypeId,
        prop_span: Span,
    ) -> bool {
        if self.escaped_symbols.contains(&sym_id) {
            return false;
        }
        let Some(BindingEntry::Mono(root_ty)) = self.symbols.get(&sym_id).copied() else {
            return false;
        };
        let Some(updated_root) =
            self.strong_update_object_path(root_ty, path, leaf_prop, new_ty, prop_span)
        else {
            return false;
        };
        self.record_symbol(sym_id, BindingEntry::Mono(updated_root));
        true
    }

    fn strong_update_object_path(
        &mut self,
        ty: TypeId,
        path: &[String],
        leaf_prop: Option<String>,
        new_ty: TypeId,
        prop_span: Span,
    ) -> Option<TypeId> {
        let (mut fields, mut open, class_id) = self.flatten_local_object(ty)?;
        if let Some((head, tail)) = path.split_first() {
            let &child_ty = fields.get(head)?;
            let updated_child =
                self.strong_update_object_path(child_ty, tail, leaf_prop, new_ty, prop_span)?;
            fields.insert(head.clone(), updated_child);
        } else if let Some(prop_name) = leaf_prop {
            let (_, cell_ty) = self.solver.arena.fresh_var(self.level, prop_span);
            self.solver.constrain(new_ty, cell_ty, prop_span);
            fields.insert(prop_name, cell_ty);
        } else {
            open = true;
        }
        Some(self.solver.arena.alloc(TypeData::Object {
            fields,
            open,
            class_id,
        }))
    }

    /// Flatten a local `Object` — or a phi `Var` whose concrete lower bounds are all `Object`s —
    /// into a single `(fields, open, class_id)` representation so branch-scoped strong updates
    /// (`if (a) obj.x = 1; if (b) { obj.children = []; obj.children.push(...); }`) preserve
    /// strong-update precision across sequential branches.
    fn flatten_local_object(
        &mut self,
        ty: TypeId,
    ) -> Option<(
        BTreeMap<String, TypeId>,
        bool,
        Option<jscheck_types::ClassId>,
    )> {
        match self.solver.arena.get(ty).clone() {
            TypeData::Object {
                fields,
                open,
                class_id,
            } => Some((fields, open, class_id)),
            TypeData::Var(_) => {
                let mut obj_leaves: Vec<(
                    BTreeMap<String, TypeId>,
                    bool,
                    Option<jscheck_types::ClassId>,
                )> = Vec::new();
                let mut visited = Vec::new();
                if !self.collect_all_object_leaves(ty, &mut obj_leaves, &mut visited)
                    || obj_leaves.is_empty()
                {
                    return None;
                }
                let mut all_keys = BTreeSet::new();
                let mut merged_open = false;
                let class_id = obj_leaves[0].2;
                for (fields, open, cid) in &obj_leaves {
                    merged_open |= *open;
                    if *cid != class_id {
                        return None;
                    }
                    for k in fields.keys() {
                        all_keys.insert(k.clone());
                    }
                }
                let undef = self.solver.arena.undefined();
                let mut merged_fields = BTreeMap::new();
                for k in all_keys {
                    let mut col = Vec::new();
                    let mut missing_in_some = false;
                    for (fields, _, _) in &obj_leaves {
                        if let Some(&v) = fields.get(&k) {
                            if !col.contains(&v) {
                                col.push(v);
                            }
                        } else {
                            missing_in_some = true;
                        }
                    }
                    if missing_in_some && !col.contains(&undef) {
                        col.push(undef);
                    }
                    let field_ty = self.solver.arena.union(col);
                    merged_fields.insert(k, field_ty);
                }
                Some((merged_fields, merged_open, class_id))
            }
            _ => None,
        }
    }

    fn collect_all_object_leaves(
        &self,
        ty: TypeId,
        out: &mut Vec<(
            BTreeMap<String, TypeId>,
            bool,
            Option<jscheck_types::ClassId>,
        )>,
        visited: &mut Vec<TypeId>,
    ) -> bool {
        if visited.contains(&ty) {
            return true;
        }
        visited.push(ty);
        match self.solver.arena.get(ty) {
            TypeData::Object {
                fields,
                open,
                class_id,
            } => {
                out.push((fields.clone(), *open, *class_id));
                true
            }
            TypeData::Var(v) => {
                let lowers = &self.solver.arena.var(*v).lower_bounds;
                if lowers.is_empty() {
                    return false;
                }
                lowers
                    .iter()
                    .all(|&lb| self.collect_all_object_leaves(lb, out, visited))
            }
            TypeData::Union(ms) => {
                !ms.is_empty()
                    && ms
                        .iter()
                        .all(|&m| self.collect_all_object_leaves(m, out, visited))
            }
            _ => false,
        }
    }

    fn read_assignment_target(&mut self, target: &'a AssignmentTarget<'a>) -> TypeId {
        match target {
            AssignmentTarget::AssignmentTargetIdentifier(ident) => {
                let ref_id = ident.reference_id();
                if let Some(sym_id) = self.scoping.get_reference(ref_id).symbol_id() {
                    return self.lookup_symbol(sym_id);
                }
                self.solver.arena.unknown()
            }
            AssignmentTarget::StaticMemberExpression(member) => {
                let base_ty = self.infer_expression(&member.object);
                let prop_name = member.property.name.as_str().to_string();
                self.constrain_property_read(base_ty, prop_name, self.shift_raw_span(member.span))
            }
            _ => self.solver.arena.unknown(),
        }
    }

    fn infer_array_expression(&mut self, arr: &'a ArrayExpression<'a>, span: Span) -> TypeId {
        let (_, elem_var) = self.solver.arena.fresh_var(self.level, span);
        for elem in &arr.elements {
            match elem {
                ArrayExpressionElement::SpreadElement(spread) => {
                    let spread_ty = self.infer_expression(&spread.argument);
                    let req_arr = self.solver.arena.array(elem_var);
                    self.solver
                        .constrain(spread_ty, req_arr, self.shift_raw_span(spread.span));
                }
                ArrayExpressionElement::Elision(elision) => {
                    let undef = self.solver.arena.undefined();
                    self.solver
                        .constrain(undef, elem_var, self.shift_raw_span(elision.span));
                }
                _ => {
                    if let Some(expr) = elem.as_expression() {
                        self.mark_expr_escaped(expr);
                        let expr_ty = self.infer_expression(expr);
                        self.solver.constrain(expr_ty, elem_var, self.span_of(expr));
                    }
                }
            }
        }
        self.solver.arena.array(elem_var)
    }

    fn infer_object_expression(&mut self, obj: &'a ObjectExpression<'a>) -> TypeId {
        let mut fields = BTreeMap::new();
        let mut open = false;
        let mut getter_this_tys: Vec<(TypeId, Span)> = Vec::new();

        for prop in &obj.properties {
            match prop {
                ObjectPropertyKind::ObjectProperty(prop) => {
                    self.mark_expr_escaped(&prop.value);
                    let val_ty = self.infer_expression(&prop.value);
                    if let Some(key_name) = static_property_key(&prop.key) {
                        let stored_ty =
                            if matches!(self.solver.arena.get(val_ty), TypeData::Func { .. }) {
                                val_ty
                            } else {
                                let prop_span = self.shift_raw_span(prop.span);
                                let (_, cell_ty) =
                                    self.solver.arena.fresh_var(self.level, prop_span);
                                self.solver.constrain(val_ty, cell_ty, prop_span);
                                cell_ty
                            };
                        fields.insert(key_name, stored_ty);
                    } else {
                        open = true;
                    }
                }
                ObjectPropertyKind::MethodProperty(method) => {
                    let outer_level = self.level;
                    self.level += 1;
                    let fn_ty = self.infer_function_parts(
                        &method.value.params,
                        method.value.body.as_deref(),
                        method.value.r#async,
                    );
                    self.level = outer_level;
                    let method_span = self.shift_raw_span(method.span);
                    if let Some(key_name) = static_property_key(&method.key) {
                        match method.kind {
                            oxc_ast::ast::ObjectMethodKind::Method => {
                                fields.insert(key_name, fn_ty);
                            }
                            oxc_ast::ast::ObjectMethodKind::Get => {
                                let (getter_this, ret_ty) = match self.solver.arena.get(fn_ty) {
                                    TypeData::Func { this_ty, ret, .. } => (*this_ty, *ret),
                                    _ => (None, self.solver.arena.unknown()),
                                };
                                if let Some(gt) = getter_this {
                                    getter_this_tys.push((gt, method_span));
                                }
                                let cell_ty = match fields.get(&key_name).copied() {
                                    Some(existing)
                                        if matches!(
                                            self.solver.arena.get(existing),
                                            TypeData::Var(_)
                                        ) =>
                                    {
                                        existing
                                    }
                                    _ => {
                                        let (_, cell) =
                                            self.solver.arena.fresh_var(self.level, method_span);
                                        cell
                                    }
                                };
                                self.solver.constrain(ret_ty, cell_ty, method_span);
                                fields.insert(key_name, cell_ty);
                            }
                            oxc_ast::ast::ObjectMethodKind::Set => {
                                let keep_existing = fields.get(&key_name).is_some_and(|&t| {
                                    matches!(self.solver.arena.get(t), TypeData::Var(_))
                                });
                                if !keep_existing {
                                    let (_, cell) =
                                        self.solver.arena.fresh_var(self.level, method_span);
                                    fields.insert(key_name, cell);
                                }
                            }
                        }
                    } else {
                        open = true;
                    }
                }
                ObjectPropertyKind::SpreadProperty(spread) => {
                    let spread_ty = self.infer_expression(&spread.argument);
                    if let TypeData::Object {
                        fields: spread_fields,
                        open: spread_open,
                        ..
                    } = self.solver.arena.get(spread_ty).clone()
                    {
                        for (k, v) in spread_fields {
                            fields.insert(k, v);
                        }
                        open |= spread_open;
                    } else {
                        open = true;
                    }
                }
            }
        }

        let obj_ty = self.solver.arena.object(fields, open);
        for (getter_this, gspan) in getter_this_tys {
            self.solver.constrain(obj_ty, getter_this, gspan);
        }
        obj_ty
    }

    pub(super) fn constrain_property_read(
        &mut self,
        obj_ty: TypeId,
        prop: String,
        span: Span,
    ) -> TypeId {
        let (_, prop_ty) = self.solver.arena.fresh_var(self.level, span);
        let mut req_fields = BTreeMap::new();
        req_fields.insert(prop, prop_ty);
        let req_obj = self.solver.arena.object(req_fields, true);
        self.solver.constrain(obj_ty, req_obj, span);
        prop_ty
    }

    fn try_infer_cjs_export_assignment(
        &mut self,
        assign: &'a AssignmentExpression<'a>,
    ) -> Option<TypeId> {
        let AssignmentTarget::StaticMemberExpression(member) = &assign.left else {
            return None;
        };
        let prop_name = member.property.name.as_str();

        // Check `module.exports = rhs`.
        if prop_name == "exports"
            && let Expression::Identifier(id) = &member.object
            && id.name.as_str() == "module"
            && self
                .scoping
                .get_reference(id.reference_id())
                .symbol_id()
                .is_none()
        {
            if let Expression::ObjectExpression(obj) = &assign.right {
                let mut fields = BTreeMap::new();
                for prop in &obj.properties {
                    if let ObjectPropertyKind::ObjectProperty(p) = prop
                        && let Some(key) = static_property_key(&p.key)
                    {
                        let (entry, cls) = self.infer_export_value_entry(&p.value);
                        self.cjs_named.insert(key.clone(), entry);
                        self.export_spans
                            .insert(key.clone(), self.shift_raw_span(p.span));
                        if let Some(cid) = cls {
                            self.exported_classes.insert(key.clone(), cid);
                        }
                        let field_ty = match entry {
                            BindingEntry::Mono(t) => t,
                            BindingEntry::Poly(s) => s.body,
                        };
                        fields.insert(key, field_ty);
                    }
                }
                let obj_ty = self.solver.arena.object(fields, false);
                self.exported_default = Some(BindingEntry::Mono(obj_ty));
                self.export_spans
                    .insert("default".to_string(), self.shift_raw_span(assign.span));
                return Some(obj_ty);
            }
            let (entry, cls) = self.infer_export_value_entry(&assign.right);
            self.exported_default = Some(entry);
            self.export_spans
                .insert("default".to_string(), self.shift_raw_span(assign.span));
            if let Some(cid) = cls {
                self.default_class = Some(cid);
            }
            let ty = match entry {
                BindingEntry::Mono(t) => t,
                BindingEntry::Poly(s) => s.body,
            };
            return Some(ty);
        }

        // Check `exports.foo = rhs` or `module.exports.foo = rhs`.
        let is_exports_target = match &member.object {
            Expression::Identifier(id) => {
                id.name.as_str() == "exports"
                    && self
                        .scoping
                        .get_reference(id.reference_id())
                        .symbol_id()
                        .is_none()
            }
            Expression::StaticMemberExpression(inner) => {
                inner.property.name.as_str() == "exports"
                    && matches!(
                        &inner.object,
                        Expression::Identifier(id)
                            if id.name.as_str() == "module"
                                && self
                                    .scoping
                                    .get_reference(id.reference_id())
                                    .symbol_id()
                                    .is_none()
                    )
            }
            _ => false,
        };

        if is_exports_target {
            let (entry, cls) = self.infer_export_value_entry(&assign.right);
            self.cjs_named.insert(prop_name.to_string(), entry);
            self.export_spans.insert(
                prop_name.to_string(),
                self.shift_raw_span(member.property.span),
            );
            if let Some(cid) = cls {
                self.exported_classes.insert(prop_name.to_string(), cid);
            }
            let ty = match entry {
                BindingEntry::Mono(t) => t,
                BindingEntry::Poly(s) => s.body,
            };
            return Some(ty);
        }

        None
    }
}

fn strip_prototype_wrapper(arena: &jscheck_types::TypeArena, ty: TypeId) -> TypeId {
    if let TypeData::Inter(ms) = arena.get(ty)
        && let Some(&first) = ms.first()
    {
        return first;
    }
    ty
}
