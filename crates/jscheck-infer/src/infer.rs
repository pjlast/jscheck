//! AST constraint generation driving the `jscheck-types` Simple-sub solver.
//!
//! # Attribution
//! Constraint generation and level-based let-polymorphism follow Hindley–Milner
//! (Damas & Milner, POPL 1982) and Simple-sub (Parreaux, ICFP 2020).
//! See `docs/REFERENCES.md`.

use std::collections::{BTreeMap, HashMap};

use jscheck_types::{
    Polarity, Solver, Span, TypeData, TypeId, TypeScheme, format_type_with_polarity,
};
use oxc_ast::ast::{
    Argument, ArrayExpression, ArrayExpressionElement, ArrowFunctionBody, ArrowFunctionExpression,
    BindingPattern, CallExpression, Declaration, Expression, FormalParameters, Function,
    FunctionBody, ObjectExpression, ObjectPropertyKind, Program, PropertyKey, Statement,
    VariableDeclaration,
};
use oxc_semantic::{Scoping, SymbolId};
use oxc_span::GetSpan;

use crate::BindingInfo;

#[derive(Copy, Clone, Debug)]
enum BindingEntry {
    Mono(TypeId),
    Poly(TypeScheme),
}

struct ReturnFrame {
    ret_ty: TypeId,
    saw_return: bool,
}

/// Result of running type inference over a parsed JS AST slice.
pub struct InferredSlice {
    pub bindings: Vec<BindingInfo>,
    pub hover_entries: Vec<(Span, String)>,
}

/// Infer types for all statements and bindings in `program`, shifting spans by `base_offset`.
pub fn infer_program(program: &Program<'_>, scoping: &Scoping, base_offset: u32) -> InferredSlice {
    let mut ctx = InferCtx {
        solver: Solver::new(),
        scoping,
        base_offset,
        level: 0,
        symbols: HashMap::new(),
        param_symbols: HashMap::new(),
        return_stack: Vec::new(),
        hover_types: Vec::new(),
    };

    ctx.infer_statements(&program.body);
    ctx.finish()
}

struct InferCtx<'a> {
    solver: Solver,
    scoping: &'a Scoping,
    base_offset: u32,
    level: u32,
    symbols: HashMap<SymbolId, BindingEntry>,
    param_symbols: HashMap<SymbolId, bool>,
    return_stack: Vec<ReturnFrame>,
    hover_types: Vec<(Span, TypeId, Polarity)>,
}

impl<'a> InferCtx<'a> {
    fn span_of<T: GetSpan>(&self, node: &T) -> Span {
        let raw = node.span();
        Span::new(
            raw.start.saturating_add(self.base_offset),
            raw.end.saturating_add(self.base_offset),
        )
    }

    fn shift_raw_span(&self, raw: oxc_span::Span) -> Span {
        Span::new(
            raw.start.saturating_add(self.base_offset),
            raw.end.saturating_add(self.base_offset),
        )
    }

    fn infer_statements(&mut self, stmts: &[Statement<'_>]) {
        // Pass 1a: Pre-bind hoisted function declarations at the generalized inner level so
        // direct and mutual recursion resolve cleanly without extruding inner vars into outer level.
        let outer_level = self.level;
        let inner_level = outer_level + 1;
        let mut hoisted: Vec<(&Function<'_>, Option<(SymbolId, TypeId)>)> = Vec::new();
        for stmt in stmts {
            let func = match stmt {
                Statement::FunctionDeclaration(f) => Some(f.as_ref()),
                Statement::ExportDeclaration(export) => match &export.declaration {
                    Declaration::FunctionDeclaration(f) => Some(f.as_ref()),
                    _ => None,
                },
                _ => None,
            };
            if let Some(f) = func {
                let pre = f.id.as_ref().and_then(|id| {
                    let sym_id = id.symbol_id.get()?;
                    let (_, placeholder) = self
                        .solver
                        .arena
                        .fresh_var(inner_level, self.shift_raw_span(id.span));
                    self.symbols.insert(sym_id, BindingEntry::Mono(placeholder));
                    Some((sym_id, placeholder))
                });
                hoisted.push((f, pre));
            }
        }

        // Pass 1b: Infer hoisted function bodies at `inner_level`, then generalize at `outer_level`.
        if !hoisted.is_empty() {
            let mut inferred_funcs = Vec::with_capacity(hoisted.len());
            self.level = inner_level;
            for (func, pre) in hoisted {
                let fn_ty = self.infer_function_parts(&func.params, func.body.as_deref());
                if let Some((sym_id, placeholder)) = pre {
                    let span = func
                        .id
                        .as_ref()
                        .map(|id| self.shift_raw_span(id.span))
                        .unwrap_or_else(|| self.shift_raw_span(func.span));
                    self.solver.constrain(fn_ty, placeholder, span);
                    inferred_funcs.push((sym_id, span, fn_ty));
                }
            }
            self.level = outer_level;
            for (sym_id, span, fn_ty) in inferred_funcs {
                self.symbols.insert(
                    sym_id,
                    BindingEntry::Poly(TypeScheme {
                        level: outer_level,
                        body: fn_ty,
                    }),
                );
                self.hover_types.push((span, fn_ty, Polarity::Positive));
            }
        }

        // Pass 2: Infer all remaining statements in source order.
        for stmt in stmts {
            match stmt {
                Statement::FunctionDeclaration(_) => {}
                Statement::ExportDeclaration(export)
                    if matches!(export.declaration, Declaration::FunctionDeclaration(_)) => {}
                _ => self.infer_statement(stmt),
            }
        }
    }

    fn infer_statement(&mut self, stmt: &Statement<'_>) {
        match stmt {
            Statement::VariableDeclaration(decl) => self.infer_variable_declaration(decl),
            Statement::ExpressionStatement(expr_stmt) => {
                self.infer_expression(&expr_stmt.expression);
            }
            Statement::BlockStatement(block) => {
                self.infer_statements(&block.body);
            }
            Statement::ReturnStatement(ret) => {
                let val_ty = match &ret.argument {
                    Some(expr) => self.infer_expression(expr),
                    None => self.solver.arena.undefined(),
                };
                if let Some(frame) = self.return_stack.last_mut() {
                    let target = frame.ret_ty;
                    frame.saw_return = true;
                    let span = self.shift_raw_span(ret.span);
                    self.solver.constrain(val_ty, target, span);
                }
            }
            Statement::ExportDeclaration(export) => {
                self.infer_declaration(&export.declaration);
            }
            Statement::ExportDefaultDeclaration(export) => {
                if let Some(expr) = export.declaration.as_expression() {
                    self.infer_expression(expr);
                }
            }
            _ => {}
        }
    }

    fn infer_declaration(&mut self, decl: &Declaration<'_>) {
        if let Declaration::VariableDeclaration(var_decl) = decl {
            self.infer_variable_declaration(var_decl);
        }
    }

    fn infer_variable_declaration(&mut self, decl: &VariableDeclaration<'_>) {
        for declarator in &decl.declarations {
            let outer_level = self.level;
            self.level += 1;
            let init_ty = match &declarator.init {
                Some(expr) => self.infer_expression(expr),
                None => self.solver.arena.undefined(),
            };
            self.level = outer_level;

            if let BindingPattern::BindingIdentifier(ident) = &declarator.id {
                let span = self.shift_raw_span(ident.span);
                if let Some(sym_id) = ident.symbol_id.get() {
                    let entry = if self.solver.arena.type_level(init_ty) > outer_level {
                        BindingEntry::Poly(TypeScheme {
                            level: outer_level,
                            body: init_ty,
                        })
                    } else {
                        BindingEntry::Mono(init_ty)
                    };
                    self.symbols.insert(sym_id, entry);
                }
                self.hover_types.push((span, init_ty, Polarity::Positive));
            }
        }
    }

    fn infer_expression(&mut self, expr: &Expression<'_>) -> TypeId {
        let span = self.span_of(expr);
        let ty = match expr {
            Expression::StringLiteral(_) | Expression::TemplateLiteral(_) => {
                self.solver.arena.string()
            }
            Expression::NumericLiteral(_) => self.solver.arena.number(),
            Expression::BooleanLiteral(_) => self.solver.arena.boolean(),
            Expression::NullLiteral(_) => self.solver.arena.null(),
            Expression::BigIntLiteral(_) => self.solver.arena.bigint(),
            Expression::ParenthesizedExpression(paren) => self.infer_expression(&paren.expression),
            Expression::Identifier(ident) => {
                let ref_id = ident.reference_id();
                if let Some(sym_id) = self.scoping.get_reference(ref_id).symbol_id() {
                    self.lookup_symbol(sym_id)
                } else if ident.name.as_str() == "undefined" {
                    self.solver.arena.undefined()
                } else {
                    self.solver.arena.unknown()
                }
            }
            Expression::ArrayExpression(arr) => self.infer_array_expression(arr, span),
            Expression::ObjectExpression(obj) => self.infer_object_expression(obj),
            Expression::StaticMemberExpression(member) => {
                let obj_ty = self.infer_expression(&member.object);
                let prop_name = member.property.name.as_str().to_string();
                let prop_span = self.shift_raw_span(member.property.span);
                let prop_ty = self.constrain_property_read(obj_ty, prop_name, span);
                self.hover_types
                    .push((prop_span, prop_ty, Polarity::Positive));
                prop_ty
            }
            Expression::ComputedMemberExpression(member) => {
                let obj_ty = self.infer_expression(&member.object);
                let key_ty = self.infer_expression(&member.expression);
                if let Some(prop_name) = static_string_key(&member.expression) {
                    self.constrain_property_read(obj_ty, prop_name, span)
                } else if matches!(
                    self.solver.arena.get(key_ty),
                    TypeData::Prim(jscheck_types::Prim::Number)
                ) {
                    let (_, elem_ty) = self.solver.arena.fresh_var(self.level, span);
                    let arr_req = self.solver.arena.array(elem_ty);
                    if matches!(self.solver.arena.get(obj_ty), TypeData::Array(_)) {
                        self.solver.constrain(obj_ty, arr_req, span);
                        elem_ty
                    } else {
                        self.solver.arena.unknown()
                    }
                } else {
                    self.solver.arena.unknown()
                }
            }
            Expression::FunctionExpression(func) => {
                let outer_level = self.level;
                self.level += 1;
                let self_pre = func.id.as_ref().and_then(|id| {
                    let sym_id = id.symbol_id.get()?;
                    let (_, placeholder) = self
                        .solver
                        .arena
                        .fresh_var(self.level, self.shift_raw_span(id.span));
                    self.symbols.insert(sym_id, BindingEntry::Mono(placeholder));
                    Some((sym_id, placeholder, self.shift_raw_span(id.span)))
                });
                let fn_ty = self.infer_function_parts(&func.params, func.body.as_deref());
                if let Some((sym_id, placeholder, id_span)) = self_pre {
                    self.solver.constrain(fn_ty, placeholder, id_span);
                    self.symbols.insert(sym_id, BindingEntry::Mono(fn_ty));
                }
                self.level = outer_level;
                fn_ty
            }
            Expression::ArrowFunctionExpression(arrow) => self.infer_arrow_function(arrow),
            Expression::CallExpression(call) => self.infer_call_expression(call, span),
            _ => self.solver.arena.unknown(),
        };

        self.hover_types.push((span, ty, Polarity::Positive));
        ty
    }

    fn infer_arrow_function(&mut self, arrow: &ArrowFunctionExpression<'_>) -> TypeId {
        let outer_level = self.level;
        self.level += 1;
        let param_tys = self.bind_parameters(&arrow.params);
        let (_, ret_ty) = self
            .solver
            .arena
            .fresh_var(self.level, self.shift_raw_span(arrow.span));

        match &arrow.body {
            ArrowFunctionBody::FunctionBody(body) => {
                self.return_stack.push(ReturnFrame {
                    ret_ty,
                    saw_return: false,
                });
                self.infer_statements(&body.statements);
                let frame = self.return_stack.pop().expect("return frame balanced");
                if !frame.saw_return {
                    let undef = self.solver.arena.undefined();
                    self.solver
                        .constrain(undef, ret_ty, self.shift_raw_span(arrow.span));
                }
            }
            _ => {
                if let Some(expr) = arrow.body.as_expression() {
                    let body_ty = self.infer_expression(expr);
                    self.solver.constrain(body_ty, ret_ty, self.span_of(expr));
                }
            }
        }

        self.level = outer_level;
        self.solver.arena.func(param_tys, ret_ty)
    }

    fn infer_function_parts(
        &mut self,
        params: &FormalParameters<'_>,
        body: Option<&FunctionBody<'_>>,
    ) -> TypeId {
        let param_tys = self.bind_parameters(params);
        let body_span = body
            .map(|b| self.shift_raw_span(b.span))
            .unwrap_or_else(|| self.shift_raw_span(params.span));
        let (_, ret_ty) = self.solver.arena.fresh_var(self.level, body_span);

        if let Some(body) = body {
            self.return_stack.push(ReturnFrame {
                ret_ty,
                saw_return: false,
            });
            self.infer_statements(&body.statements);
            let frame = self.return_stack.pop().expect("return frame balanced");
            if !frame.saw_return {
                let undef = self.solver.arena.undefined();
                self.solver.constrain(undef, ret_ty, body_span);
            }
        } else {
            let undef = self.solver.arena.undefined();
            self.solver.constrain(undef, ret_ty, body_span);
        }

        self.solver.arena.func(param_tys, ret_ty)
    }

    fn bind_parameters(&mut self, params: &FormalParameters<'_>) -> Vec<TypeId> {
        let mut param_tys = Vec::with_capacity(params.items.len());
        for param in &params.items {
            let span = self.shift_raw_span(param.span);
            let (_, param_ty) = self.solver.arena.fresh_var(self.level, span);
            if let BindingPattern::BindingIdentifier(ident) = &param.pattern
                && let Some(sym_id) = ident.symbol_id.get()
            {
                self.symbols.insert(sym_id, BindingEntry::Mono(param_ty));
                self.param_symbols.insert(sym_id, true);
                self.hover_types.push((
                    self.shift_raw_span(ident.span),
                    param_ty,
                    Polarity::Negative,
                ));
            }
            param_tys.push(param_ty);
        }
        param_tys
    }

    fn infer_call_expression(&mut self, call: &CallExpression<'_>, span: Span) -> TypeId {
        let callee_ty = self.infer_expression(&call.callee);
        let mut arg_tys = Vec::with_capacity(call.arguments.len());
        for arg in &call.arguments {
            match arg {
                Argument::SpreadElement(spread) => {
                    self.infer_expression(&spread.argument);
                    arg_tys.push(self.solver.arena.unknown());
                }
                _ => {
                    if let Some(expr) = arg.as_expression() {
                        arg_tys.push(self.infer_expression(expr));
                    } else {
                        arg_tys.push(self.solver.arena.unknown());
                    }
                }
            }
        }

        let (_, ret_ty) = self.solver.arena.fresh_var(self.level, span);
        let call_expect = self.solver.arena.func(arg_tys, ret_ty);
        self.solver.constrain(callee_ty, call_expect, span);
        ret_ty
    }

    fn infer_array_expression(&mut self, arr: &ArrayExpression<'_>, span: Span) -> TypeId {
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
                        let expr_ty = self.infer_expression(expr);
                        self.solver.constrain(expr_ty, elem_var, self.span_of(expr));
                    }
                }
            }
        }
        self.solver.arena.array(elem_var)
    }

    fn infer_object_expression(&mut self, obj: &ObjectExpression<'_>) -> TypeId {
        let mut fields = BTreeMap::new();
        let mut open = false;

        for prop in &obj.properties {
            match prop {
                ObjectPropertyKind::ObjectProperty(prop) => {
                    let val_ty = self.infer_expression(&prop.value);
                    if let Some(key_name) = static_property_key(&prop.key) {
                        fields.insert(key_name, val_ty);
                    } else {
                        open = true;
                    }
                }
                ObjectPropertyKind::MethodProperty(method) => {
                    let outer_level = self.level;
                    self.level += 1;
                    let fn_ty = self
                        .infer_function_parts(&method.value.params, method.value.body.as_deref());
                    self.level = outer_level;
                    if let Some(key_name) = static_property_key(&method.key) {
                        fields.insert(key_name, fn_ty);
                    } else {
                        open = true;
                    }
                }
                ObjectPropertyKind::SpreadProperty(spread) => {
                    let spread_ty = self.infer_expression(&spread.argument);
                    if let TypeData::Object {
                        fields: spread_fields,
                        open: spread_open,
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

        self.solver.arena.object(fields, open)
    }

    fn constrain_property_read(&mut self, obj_ty: TypeId, prop: String, span: Span) -> TypeId {
        let (_, prop_ty) = self.solver.arena.fresh_var(self.level, span);
        let mut req_fields = BTreeMap::new();
        req_fields.insert(prop, prop_ty);
        let req_obj = self.solver.arena.object(req_fields, true);
        self.solver.constrain(obj_ty, req_obj, span);
        prop_ty
    }

    fn lookup_symbol(&mut self, sym_id: SymbolId) -> TypeId {
        match self.symbols.get(&sym_id).copied() {
            Some(BindingEntry::Mono(ty)) => ty,
            Some(BindingEntry::Poly(scheme)) => self.solver.instantiate(scheme, self.level),
            None => self.solver.arena.unknown(),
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

            let inferred_type = match self.symbols.get(&symbol_id).copied() {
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

        InferredSlice {
            bindings,
            hover_entries,
        }
    }
}

fn static_property_key(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str().to_string()),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(str::to_string),
        PropertyKey::NumericLiteral(n) => Some(n.value.to_string()),
        _ => None,
    }
}

fn static_string_key(expr: &Expression<'_>) -> Option<String> {
    match expr {
        Expression::StringLiteral(s) => s.value.as_str().map(str::to_string),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use crate::test_harness::{assert_inline, assert_inline_html};

    #[test]
    fn infers_primitive_literals_and_bindings() {
        assert_inline(
            r#"
const s = "hello";
//    ^? string

const n = 42;
//    ^? number

const b = true;
//    ^? boolean

const z = null;
//    ^? null

const u = undefined;
//    ^? undefined

const big = 10n;
//    ^? bigint

const tpl = `hello ${s}`;
//    ^? string

let empty;
//  ^? undefined
"#,
        );
    }

    #[test]
    fn resolves_variable_references_and_block_shadowing() {
        assert_inline(
            r#"
const x = "outer";
const copy = x;
//    ^? string
//           ^? string
{
  const x = 123;
  const inner = x;
  //    ^? number
  //            ^? number
}
const after = x;
//    ^? string
"#,
        );
    }

    #[test]
    fn infers_array_literals_unions_spreads_and_indexing() {
        assert_inline(
            r#"
const nums = [1, 2, 3];
//    ^? number[]

const mixed = [1, "a", true];
//    ^? (number | string | boolean)[]

const empty = [];
//    ^? unknown[]

const extended = [...nums, "end"];
//    ^? (number | string)[]

const first = nums[0];
//    ^? number
"#,
        );
    }

    #[test]
    fn infers_object_literals_spreads_and_property_reads() {
        assert_inline(
            r#"
const user = { name: "Ada", age: 36 };
//    ^? { age: number, name: string }

const name = user.name;
//    ^? string
//                ^? string

const viaKey = user["age"];
//    ^? number

const missing = user.nonexistent;
//    ^? undefined

const nested = { profile: user, active: true };
const deepName = nested.profile.name;
//    ^? string

const updated = { ...user, age: "thirty-six", active: true };
//    ^? { active: boolean, age: string, name: string }
"#,
        );
    }

    #[test]
    fn infers_polymorphic_wrap_and_isolates_call_sites() {
        assert_inline(
            r#"
function wrap(x) {
//       ^? <T>(T) => T[]
  return [x];
}

const a = wrap("hello");
//    ^? string[]

const b = wrap(42);
//    ^? number[]

const c = wrap({ ok: true });
//    ^? { ok: boolean }[]
"#,
        );
    }

    #[test]
    fn infers_arrow_functions_closures_and_higher_order_combinators() {
        assert_inline(
            r#"
const id = (x) => x;
//    ^? <T>(T) => T

const apply = (fn, x) => fn(x);
//    ^? <T, U>((T) => U, T) => U

const wrap = (x) => [x];
const wrapped = apply(wrap, "hi");
//    ^? string[]

const compose = (f, g) => (x) => f(g(x));
const doubleWrap = compose(wrap, wrap);
const nested = doubleWrap(7);
//    ^? number[][]

const nestedStr = doubleWrap("ok");
//    ^? string[][]

function makeGetter(val) {
  return () => val;
}
const getNum = makeGetter(99);
const num = getNum();
//    ^? number
"#,
        );
    }

    #[test]
    fn infers_backward_usage_constraints_on_uncalled_functions() {
        assert_inline(
            r#"
export function greet(user) {
//              ^? <T>({ name: { toUpperCase: () => T } }) => T
//                    ^? { name: { toUpperCase: () => unknown } }
  return user.name.toUpperCase();
}

function summarize(item) {
//                 ^? { age: unknown, name: unknown }
  return [item.name, item.age];
}
"#,
        );
    }

    #[test]
    fn supports_function_hoisting_and_object_methods() {
        assert_inline(
            r#"
const before = box("early");
//    ^? string[]

function box(v) {
  return [v];
}

const helpers = {
  pair(a, b) {
    return { first: a, second: b };
  },
};

const p = helpers.pair(1, "two");
//    ^? { first: number, second: string }
"#,
        );
    }

    #[test]
    fn terminates_cleanly_on_y_combinator_self_application() {
        assert_inline(
            r#"
const Y = (f) => ((x) => f((y) => x(x)(y)))((x) => f((y) => x(x)(y)));
// @no-error
"#,
        );
    }

    #[test]
    fn infers_polymorphic_functions_inside_html_script_tags() {
        assert_inline_html(
            r#"<!doctype html>
<html>
  <body>
    <script>
      function wrap(x) {
      //       ^? <T>(T) => T[]
        return [x];
      }
      const greeting = wrap("hello");
      //    ^? string[]
      const nums = wrap(42);
      //    ^? number[]
    </script>
    <script type="module">
      export const port = 8080;
      //           ^? number
    </script>
  </body>
</html>
"#,
        );
    }
}
