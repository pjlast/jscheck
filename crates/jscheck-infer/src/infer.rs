//! AST constraint generation driving the `jscheck-types` Simple-sub solver.
//!
//! # Attribution
//! - Constraint generation and level-based let-polymorphism follow Hindley–Milner
//!   (Damas & Milner, POPL 1982) and Simple-sub (Parreaux, ICFP 2020).
//! - Flow-sensitive branch splitting, reachability (`Never`), and SSA-style phi merges follow
//!   Cytron et al. (TOPLAS 1991) and Abstract Interpretation (Cousot & Cousot, POPL 1977).
//!
//! See `docs/REFERENCES.md`.

use std::collections::{BTreeMap, HashMap};

use jscheck_types::{
    Polarity, Solver, Span, TypeData, TypeId, TypeScheme, format_type_with_polarity,
};
use oxc_ast::ast::{
    Argument, ArrayExpression, ArrayExpressionElement, ArrowFunctionBody, ArrowFunctionExpression,
    AssignmentExpression, AssignmentOperator, AssignmentTarget, BinaryExpression, BinaryOperator,
    BindingPattern, CallExpression, ConditionalExpression, Declaration, DoWhileStatement,
    Expression, ForInStatement, ForOfStatement, ForStatement, ForStatementInit, ForStatementLeft,
    FormalParameters, Function, FunctionBody, IfStatement, LogicalExpression, LogicalOperator,
    ObjectExpression, ObjectPropertyKind, Program, PropertyKey, Statement, SwitchStatement,
    TryStatement, UnaryExpression, UnaryOperator, VariableDeclaration, WhileStatement,
};
use oxc_semantic::{Scoping, SymbolId};
use oxc_span::GetSpan;

use crate::BindingInfo;
use crate::narrow::{NarrowFact, extract_facts, narrow_type};

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub(crate) enum BindingEntry {
    Mono(TypeId),
    Poly(TypeScheme),
}

/// Shared solver and document-level global bindings across sequential classic `<script>` blocks.
#[derive(Default)]
pub(crate) struct ScriptEnv {
    pub(crate) solver: Solver,
    pub(crate) globals: HashMap<String, BindingEntry>,
}

struct ReturnFrame {
    ret_ty: TypeId,
    saw_return: bool,
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum Undefinedness {
    Always,
    Never,
    Maybe,
}

/// Result of running type inference over a parsed JS AST slice.
pub struct InferredSlice {
    pub bindings: Vec<BindingInfo>,
    pub hover_entries: Vec<(Span, String)>,
}

/// Infer types for all statements and bindings in a standalone `program`, shifting spans by `base_offset`.
pub fn infer_program<'a>(
    program: &'a Program<'a>,
    scoping: &'a Scoping,
    base_offset: u32,
) -> InferredSlice {
    let mut env = ScriptEnv::default();
    infer_program_with_env(program, scoping, base_offset, &mut env, false, false)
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
        read_globals,
        write_globals,
        scoping,
        base_offset,
        level: 0,
        symbols: HashMap::new(),
        declared_symbols: HashMap::new(),
        hoisted_schemes: HashMap::new(),
        param_symbols: HashMap::new(),
        pending_functions: HashMap::new(),
        in_progress_functions: HashMap::new(),
        return_stack: Vec::new(),
        terminated: false,
        hover_types: Vec::new(),
    };

    ctx.infer_statements(&program.body);
    ctx.finish()
}

struct InferCtx<'a, 'e> {
    solver: &'e mut Solver,
    globals: &'e mut HashMap<String, BindingEntry>,
    read_globals: bool,
    write_globals: bool,
    scoping: &'a Scoping,
    base_offset: u32,
    level: u32,
    symbols: HashMap<SymbolId, BindingEntry>,
    /// Preserves inferred types for bindings declared inside branch-local blocks (`then`/`else`/`case`).
    declared_symbols: HashMap<SymbolId, BindingEntry>,
    /// Finalized hoisted function schemes (persists across branch snapshots when inferred on demand).
    hoisted_schemes: HashMap<SymbolId, BindingEntry>,
    param_symbols: HashMap<SymbolId, bool>,
    /// Hoisted function declarations in enclosing blocks not yet inferred (demand-driven hoisting).
    pending_functions: HashMap<SymbolId, (&'a Function<'a>, u32)>,
    /// Hoisted functions currently being inferred (mapped to their recursion placeholder `TypeId`).
    in_progress_functions: HashMap<SymbolId, TypeId>,
    return_stack: Vec<ReturnFrame>,
    /// True once control flow in the current path has unconditionally returned or thrown.
    terminated: bool,
    hover_types: Vec<(Span, TypeId, Polarity)>,
}

impl<'a, 'e> InferCtx<'a, 'e> {
    fn record_symbol(&mut self, sym_id: SymbolId, entry: BindingEntry) {
        self.symbols.insert(sym_id, entry);
        self.declared_symbols.insert(sym_id, entry);
        if self.write_globals
            && self.scoping.symbol_scope_id(sym_id) == self.scoping.root_scope_id()
        {
            let name = self.scoping.symbol_name(sym_id).to_string();
            self.globals.insert(name, entry);
        }
    }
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

    fn infer_statements(&mut self, stmts: &'a [Statement<'a>]) {
        // Register hoisted function declarations in this block for demand-driven inference:
        // functions infer in source order (seeing earlier `const`/`let` bindings) unless
        // referenced earlier, in which case they are inferred on demand at first reference.
        let block_level = self.level;
        for stmt in stmts {
            let func = match stmt {
                Statement::FunctionDeclaration(f) => Some(f.as_ref()),
                Statement::ExportDeclaration(export) => match &export.declaration {
                    Declaration::FunctionDeclaration(f) => Some(f.as_ref()),
                    _ => None,
                },
                _ => None,
            };
            if let Some(f) = func
                && let Some(sym_id) = f.id.as_ref().and_then(|id| id.symbol_id.get())
            {
                self.pending_functions.insert(sym_id, (f, block_level));
            }
        }

        // Infer statements in source order, stopping live flow once terminated.
        for stmt in stmts {
            if self.terminated {
                break;
            }
            match stmt {
                Statement::FunctionDeclaration(f) => self.infer_hoisted_function_decl(f.as_ref()),
                Statement::ExportDeclaration(export) => match &export.declaration {
                    Declaration::FunctionDeclaration(f) => {
                        self.infer_hoisted_function_decl(f.as_ref())
                    }
                    _ => self.infer_statement(stmt),
                },
                _ => self.infer_statement(stmt),
            }
        }
    }

    fn infer_hoisted_function_decl(&mut self, func: &'a Function<'a>) {
        let Some(sym_id) = func.id.as_ref().and_then(|id| id.symbol_id.get()) else {
            let outer_level = self.level;
            self.level += 1;
            self.infer_function_parts(&func.params, func.body.as_deref());
            self.level = outer_level;
            return;
        };

        // Already inferred on demand or currently in progress.
        let Some((_, outer_level)) = self.pending_functions.remove(&sym_id) else {
            return;
        };

        let inner_level = outer_level + 1;
        let span = func
            .id
            .as_ref()
            .map(|id| self.shift_raw_span(id.span))
            .unwrap_or_else(|| self.shift_raw_span(func.span));
        let (_, placeholder) = self.solver.arena.fresh_var(inner_level, span);
        self.in_progress_functions.insert(sym_id, placeholder);
        self.symbols.insert(sym_id, BindingEntry::Mono(placeholder));

        let saved_level = self.level;
        self.level = inner_level;
        let fn_ty = self.infer_function_parts(&func.params, func.body.as_deref());
        self.level = saved_level;

        self.in_progress_functions.remove(&sym_id);
        self.solver.constrain(fn_ty, placeholder, span);
        let scheme_entry = BindingEntry::Poly(TypeScheme {
            level: outer_level,
            body: fn_ty,
        });
        self.hoisted_schemes.insert(sym_id, scheme_entry);
        self.record_symbol(sym_id, scheme_entry);
        self.hover_types.push((span, fn_ty, Polarity::Positive));
    }

    fn infer_statement(&mut self, stmt: &'a Statement<'a>) {
        match stmt {
            Statement::VariableDeclaration(decl) => self.infer_variable_declaration(decl),
            Statement::ExpressionStatement(expr_stmt) => {
                self.infer_expression(&expr_stmt.expression);
            }
            Statement::BlockStatement(block) => {
                self.infer_statements(&block.body);
            }
            Statement::IfStatement(if_stmt) => self.infer_if_statement(if_stmt),
            Statement::SwitchStatement(switch_stmt) => self.infer_switch_statement(switch_stmt),
            Statement::TryStatement(try_stmt) => self.infer_try_statement(try_stmt),
            Statement::WhileStatement(while_stmt) => self.infer_while_statement(while_stmt),
            Statement::DoWhileStatement(do_stmt) => self.infer_do_while_statement(do_stmt),
            Statement::ForStatement(for_stmt) => self.infer_for_statement(for_stmt),
            Statement::ForOfStatement(for_of) => self.infer_for_of_statement(for_of),
            Statement::ForInStatement(for_in) => self.infer_for_in_statement(for_in),
            Statement::BreakStatement(_) | Statement::ContinueStatement(_) => {
                self.terminated = true;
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
                self.terminated = true;
            }
            Statement::ThrowStatement(throw_stmt) => {
                self.infer_expression(&throw_stmt.argument);
                self.terminated = true;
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

    fn infer_if_statement(&mut self, if_stmt: &'a IfStatement<'a>) {
        self.infer_expression(&if_stmt.test);
        let span = self.shift_raw_span(if_stmt.span);
        let base_symbols = self.symbols.clone();

        let then_facts = extract_facts(&if_stmt.test, self.scoping, true);
        let else_facts = extract_facts(&if_stmt.test, self.scoping, false);

        // Consequent branch with positive narrowing facts.
        self.terminated = false;
        self.apply_narrow_facts(&then_facts);
        self.infer_statement(&if_stmt.consequent);
        let then_symbols = std::mem::replace(&mut self.symbols, base_symbols);
        let then_terminated = self.terminated;

        // Alternate branch with negative narrowing facts.
        self.terminated = false;
        self.apply_narrow_facts(&else_facts);
        if let Some(alt) = &if_stmt.alternate {
            self.infer_statement(alt);
        }
        let else_symbols = std::mem::take(&mut self.symbols);
        let else_terminated = self.terminated;

        self.merge_branches(
            then_symbols,
            then_terminated,
            else_symbols,
            else_terminated,
            span,
        );
    }

    fn apply_narrow_facts(&mut self, facts: &[NarrowFact]) {
        for fact in facts {
            let sym = fact.symbol();
            if let Some(&entry) = self.symbols.get(&sym) {
                let current_ty = self.resolve_entry(entry);
                let narrowed = narrow_type(self.solver, current_ty, fact);
                if narrowed != current_ty {
                    self.symbols.insert(sym, BindingEntry::Mono(narrowed));
                }
            }
        }
    }

    fn infer_switch_statement(&mut self, switch_stmt: &'a SwitchStatement<'a>) {
        self.infer_expression(&switch_stmt.discriminant);
        let span = self.shift_raw_span(switch_stmt.span);
        let entry_symbols = self.symbols.clone();

        let mut has_default = false;
        let mut surviving_envs: Vec<HashMap<SymbolId, BindingEntry>> = Vec::new();
        let mut all_cases_terminated = true;

        for case in &switch_stmt.cases {
            if let Some(test) = &case.test {
                self.infer_expression(test);
            } else {
                has_default = true;
            }
            self.symbols = entry_symbols.clone();
            self.terminated = false;

            let mut broke = false;
            for stmt in &case.consequent {
                if self.terminated {
                    break;
                }
                if matches!(stmt, Statement::BreakStatement(_)) {
                    broke = true;
                    break;
                }
                self.infer_statement(stmt);
            }

            if !self.terminated || broke {
                all_cases_terminated = false;
                surviving_envs.push(self.symbols.clone());
            }
        }

        if !has_default {
            all_cases_terminated = false;
            surviving_envs.push(entry_symbols);
        }

        if all_cases_terminated && has_default {
            self.terminated = true;
        } else {
            self.terminated = false;
            self.symbols = self.merge_env_list(surviving_envs, span);
        }
    }

    fn infer_try_statement(&mut self, try_stmt: &'a TryStatement<'a>) {
        let span = self.shift_raw_span(try_stmt.span);
        let pre_try = self.symbols.clone();

        self.terminated = false;
        self.infer_statements(&try_stmt.block.body);
        let try_symbols = self.symbols.clone();
        let try_terminated = self.terminated;

        if let Some(handler) = &try_stmt.handler {
            self.symbols = pre_try;
            self.terminated = false;
            if let Some(param) = &handler.param {
                let err_ty = self.solver.arena.unknown();
                self.bind_pattern(&param.pattern, err_ty, false, self.level);
            }
            self.infer_statements(&handler.body.body);
            let catch_symbols = std::mem::take(&mut self.symbols);
            let catch_terminated = self.terminated;
            self.merge_branches(
                try_symbols,
                try_terminated,
                catch_symbols,
                catch_terminated,
                span,
            );
        }

        if let Some(finalizer) = &try_stmt.finalizer {
            let prev_terminated = self.terminated;
            self.terminated = false;
            self.infer_statements(&finalizer.body);
            self.terminated |= prev_terminated;
        }
    }

    fn infer_while_statement(&mut self, while_stmt: &'a WhileStatement<'a>) {
        let span = self.shift_raw_span(while_stmt.span);
        self.infer_expression(&while_stmt.test);
        let body_facts = extract_facts(&while_stmt.test, self.scoping, true);
        let exit_facts = extract_facts(&while_stmt.test, self.scoping, false);
        self.infer_loop_fixed_point(span, &body_facts, &exit_facts, |ctx| {
            ctx.infer_statement(&while_stmt.body);
        });
    }

    fn infer_do_while_statement(&mut self, do_stmt: &'a DoWhileStatement<'a>) {
        let span = self.shift_raw_span(do_stmt.span);
        // `do..while` executes at least once before testing.
        self.infer_statement(&do_stmt.body);
        self.terminated = false;
        self.infer_expression(&do_stmt.test);
        let body_facts = extract_facts(&do_stmt.test, self.scoping, true);
        let exit_facts = extract_facts(&do_stmt.test, self.scoping, false);
        self.infer_loop_fixed_point(span, &body_facts, &exit_facts, |ctx| {
            ctx.infer_statement(&do_stmt.body);
        });
    }

    fn infer_for_statement(&mut self, for_stmt: &'a ForStatement<'a>) {
        let span = self.shift_raw_span(for_stmt.span);
        if let Some(init) = &for_stmt.init {
            match init {
                ForStatementInit::VariableDeclaration(decl) => {
                    self.infer_variable_declaration(decl);
                }
                _ => {
                    if let Some(expr) = init.as_expression() {
                        self.infer_expression(expr);
                    }
                }
            }
        }
        let (body_facts, exit_facts) = if let Some(test) = &for_stmt.test {
            self.infer_expression(test);
            (
                extract_facts(test, self.scoping, true),
                extract_facts(test, self.scoping, false),
            )
        } else {
            (Vec::new(), Vec::new())
        };
        self.infer_loop_fixed_point(span, &body_facts, &exit_facts, |ctx| {
            ctx.infer_statement(&for_stmt.body);
            if let Some(update) = &for_stmt.update {
                ctx.infer_expression(update);
            }
        });
    }

    fn infer_for_of_statement(&mut self, for_of: &'a ForOfStatement<'a>) {
        let span = self.shift_raw_span(for_of.span);
        let right_ty = self.infer_expression(&for_of.right);
        let elem_ty = self.iterable_element_type(right_ty, span);
        self.infer_loop_fixed_point(span, &[], &[], |ctx| {
            ctx.bind_for_left(&for_of.left, elem_ty);
            ctx.infer_statement(&for_of.body);
        });
    }

    fn infer_for_in_statement(&mut self, for_in: &'a ForInStatement<'a>) {
        let span = self.shift_raw_span(for_in.span);
        self.infer_expression(&for_in.right);
        let key_ty = self.solver.arena.string();
        self.infer_loop_fixed_point(span, &[], &[], |ctx| {
            ctx.bind_for_left(&for_in.left, key_ty);
            ctx.infer_statement(&for_in.body);
        });
    }

    fn bind_for_left(&mut self, left: &'a ForStatementLeft<'a>, elem_ty: TypeId) {
        match left {
            ForStatementLeft::VariableDeclaration(decl) => {
                for declarator in &decl.declarations {
                    self.bind_pattern(&declarator.id, elem_ty, false, self.level);
                }
            }
            _ => {
                if let Some(AssignmentTarget::AssignmentTargetIdentifier(ident)) =
                    left.as_assignment_target()
                {
                    let ref_id = ident.reference_id();
                    if let Some(sym_id) = self.scoping.get_reference(ref_id).symbol_id() {
                        self.record_symbol(sym_id, BindingEntry::Mono(elem_ty));
                        self.hover_types.push((
                            self.shift_raw_span(ident.span),
                            elem_ty,
                            Polarity::Positive,
                        ));
                    }
                }
            }
        }
    }

    fn iterable_element_type(&mut self, iterable_ty: TypeId, span: Span) -> TypeId {
        let mut leaves = Vec::new();
        let mut visited = Vec::new();
        self.collect_iterable_leaves(iterable_ty, &mut leaves, &mut visited);
        if leaves.is_empty() {
            let (_, elem_ty) = self.solver.arena.fresh_var(self.level, span);
            let arr_req = self.solver.arena.array(elem_ty);
            self.solver.constrain(iterable_ty, arr_req, span);
            return elem_ty;
        }
        let mut elem_types = Vec::new();
        for leaf in leaves {
            match self.solver.arena.get(leaf).clone() {
                TypeData::Array(e) => elem_types.push(e),
                TypeData::Prim(jscheck_types::Prim::String) | TypeData::LiteralStr(_) => {
                    elem_types.push(self.solver.arena.string());
                }
                _ => elem_types.push(self.solver.arena.unknown()),
            }
        }
        self.solver.arena.union(elem_types)
    }

    fn collect_iterable_leaves(
        &self,
        ty: TypeId,
        out: &mut Vec<TypeId>,
        visited: &mut Vec<TypeId>,
    ) {
        if visited.contains(&ty) {
            return;
        }
        visited.push(ty);
        match self.solver.arena.get(ty) {
            TypeData::Var(v) => {
                for &lb in &self.solver.arena.var(*v).lower_bounds {
                    self.collect_iterable_leaves(lb, out, visited);
                }
            }
            TypeData::Union(ms) => {
                for &m in ms {
                    self.collect_iterable_leaves(m, out, visited);
                }
            }
            TypeData::Never | TypeData::Unknown => {}
            _ => {
                if !out.contains(&ty) {
                    out.push(ty);
                }
            }
        }
    }

    /// Bounded two-pass abstract interpretation over a loop body with union widening
    /// (Cousot & Cousot, POPL 1977) so loop-carried reassignments converge in O(1) passes.
    fn infer_loop_fixed_point(
        &mut self,
        span: Span,
        body_facts: &[NarrowFact],
        exit_facts: &[NarrowFact],
        mut run_body: impl FnMut(&mut Self),
    ) {
        let entry_symbols = self.symbols.clone();

        // Pass 1: run loop body once from entry state.
        self.terminated = false;
        self.apply_narrow_facts(body_facts);
        run_body(self);
        let pass1_symbols = std::mem::take(&mut self.symbols);

        // Widen loop-carried bindings by merging entry and pass-1 end states.
        let widened = self.merge_env_list(vec![entry_symbols.clone(), pass1_symbols], span);

        // Pass 2: if any binding changed, re-run body on widened state so loop-internal
        // reads observe loop-carried types cleanly.
        let final_symbols = if widened != entry_symbols {
            self.symbols = widened.clone();
            self.terminated = false;
            self.apply_narrow_facts(body_facts);
            run_body(self);
            let pass2_symbols = std::mem::take(&mut self.symbols);
            self.merge_env_list(vec![widened, pass2_symbols], span)
        } else {
            widened
        };

        self.symbols = final_symbols;
        self.terminated = false;
        self.apply_narrow_facts(exit_facts);
    }

    fn merge_branches(
        &mut self,
        then_symbols: HashMap<SymbolId, BindingEntry>,
        then_terminated: bool,
        else_symbols: HashMap<SymbolId, BindingEntry>,
        else_terminated: bool,
        span: Span,
    ) {
        match (then_terminated, else_terminated) {
            (true, true) => {
                self.symbols = then_symbols;
                self.terminated = true;
            }
            (true, false) => {
                self.symbols = else_symbols;
                self.terminated = false;
            }
            (false, true) => {
                self.symbols = then_symbols;
                self.terminated = false;
            }
            (false, false) => {
                self.symbols = self.merge_env_list(vec![then_symbols, else_symbols], span);
                self.terminated = false;
            }
        }
    }

    fn merge_env_list(
        &mut self,
        envs: Vec<HashMap<SymbolId, BindingEntry>>,
        span: Span,
    ) -> HashMap<SymbolId, BindingEntry> {
        let mut iter = envs.into_iter();
        let Some(mut merged) = iter.next() else {
            return HashMap::new();
        };

        for other in iter {
            let mut keys: Vec<SymbolId> = merged.keys().copied().collect();
            keys.sort_unstable();
            for sym_id in keys {
                let Some(&a) = merged.get(&sym_id) else {
                    continue;
                };
                let Some(&b) = other.get(&sym_id) else {
                    continue;
                };
                if a == b {
                    continue;
                }
                let ty_a = self.resolve_entry(a);
                let ty_b = self.resolve_entry(b);
                let (_, phi) = self.solver.arena.fresh_var(self.level, span);
                self.solver.constrain(ty_a, phi, span);
                self.solver.constrain(ty_b, phi, span);
                merged.insert(sym_id, BindingEntry::Mono(phi));
            }
        }

        merged
    }

    fn infer_declaration(&mut self, decl: &'a Declaration<'a>) {
        if let Declaration::VariableDeclaration(var_decl) = decl {
            self.infer_variable_declaration(var_decl);
        }
    }

    fn infer_variable_declaration(&mut self, decl: &'a VariableDeclaration<'a>) {
        for declarator in &decl.declarations {
            let outer_level = self.level;
            self.level += 1;
            let init_ty = match &declarator.init {
                Some(expr) => self.infer_expression(expr),
                None => self.solver.arena.undefined(),
            };
            self.level = outer_level;

            self.bind_pattern(&declarator.id, init_ty, false, outer_level);
        }
    }

    fn infer_expression(&mut self, expr: &'a Expression<'a>) -> TypeId {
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
                    let (_, out) = self.solver.arena.fresh_var(self.level, span);
                    self.solver.add_deferred_get_prop(obj_ty, key_ty, out, span);
                    out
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

    fn infer_arrow_function(&mut self, arrow: &'a ArrowFunctionExpression<'a>) -> TypeId {
        let outer_level = self.level;
        self.level += 1;
        let (param_tys, rest_ty) = self.bind_parameters(&arrow.params);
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
                self.infer_statements(&body.statements);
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
        self.solver.arena.func_with_rest(param_tys, rest_ty, ret_ty)
    }

    fn infer_function_parts(
        &mut self,
        params: &'a FormalParameters<'a>,
        body: Option<&'a FunctionBody<'a>>,
    ) -> TypeId {
        let (param_tys, rest_ty) = self.bind_parameters(params);
        let body_span = body
            .map(|b| self.shift_raw_span(b.span))
            .unwrap_or_else(|| self.shift_raw_span(params.span));
        let (_, ret_ty) = self.solver.arena.fresh_var(self.level, body_span);

        let prev_terminated = self.terminated;
        self.terminated = false;
        if let Some(body) = body {
            self.return_stack.push(ReturnFrame {
                ret_ty,
                saw_return: false,
            });
            self.infer_statements(&body.statements);
            let frame = self.return_stack.pop().expect("return frame balanced");
            self.finalize_function_return(frame, body_span);
        } else {
            let undef = self.solver.arena.undefined();
            self.solver.constrain(undef, ret_ty, body_span);
        }
        self.terminated = prev_terminated;

        self.solver.arena.func_with_rest(param_tys, rest_ty, ret_ty)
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

    fn bind_parameters(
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

    fn bind_pattern(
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
                        let entry = if self.solver.arena.type_level(val_ty) > generalize_level {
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
                        TypeData::Object { mut fields, open } => {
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
                let (_, combined) = self.solver.arena.fresh_var(self.level, span);
                self.solver.constrain(val_ty, combined, span);
                self.solver.constrain(default_ty, combined, span);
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

    fn infer_call_expression(&mut self, call: &'a CallExpression<'a>, span: Span) -> TypeId {
        // Detect correlated union dispatch: `table[src.key](src.val)`.
        if let Some(ret_ty) = self.try_infer_correlated_dispatch(call, span) {
            return ret_ty;
        }

        let callee_ty = self.infer_expression(&call.callee);
        let mut arg_tys = Vec::with_capacity(call.arguments.len());
        let mut spread_elem: Option<TypeId> = None;
        for arg in &call.arguments {
            match arg {
                Argument::SpreadElement(spread) => {
                    let spread_span = self.shift_raw_span(spread.span);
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
            .func_with_rest(arg_tys, spread_elem, ret_ty);
        self.solver.constrain(callee_ty, call_expect, span);
        ret_ty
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
        let _arg = self.infer_expression(&unary.argument);
        match unary.operator {
            UnaryOperator::LogicalNot | UnaryOperator::Delete => self.solver.arena.boolean(),
            UnaryOperator::Typeof => self.solver.arena.string(),
            UnaryOperator::UnaryPlus | UnaryOperator::UnaryNegation | UnaryOperator::BitwiseNot => {
                self.solver.arena.number()
            }
            UnaryOperator::Void => self.solver.arena.undefined(),
        }
    }

    fn infer_logical_expression(
        &mut self,
        logical: &'a LogicalExpression<'a>,
        span: Span,
    ) -> TypeId {
        let lhs = self.infer_expression(&logical.left);
        let rhs = self.infer_expression(&logical.right);
        match logical.operator {
            LogicalOperator::Coalesce => {
                let mut visited = Vec::new();
                match self.classify_nullishness(lhs, &mut visited) {
                    Undefinedness::Always => rhs,
                    Undefinedness::Never => lhs,
                    Undefinedness::Maybe => {
                        let (_, out) = self.solver.arena.fresh_var(self.level, span);
                        let non_nullish = self.strip_nullish(lhs);
                        self.solver.constrain(non_nullish, out, span);
                        self.solver.constrain(rhs, out, span);
                        out
                    }
                }
            }
            LogicalOperator::Or => {
                let mut visited = Vec::new();
                match self.classify_nullishness(lhs, &mut visited) {
                    Undefinedness::Always => rhs,
                    _ => {
                        let (_, out) = self.solver.arena.fresh_var(self.level, span);
                        let non_nullish = self.strip_nullish(lhs);
                        self.solver.constrain(non_nullish, out, span);
                        self.solver.constrain(rhs, out, span);
                        out
                    }
                }
            }
            LogicalOperator::And => {
                let mut visited = Vec::new();
                match self.classify_nullishness(lhs, &mut visited) {
                    Undefinedness::Always => lhs,
                    _ => {
                        let (_, out) = self.solver.arena.fresh_var(self.level, span);
                        self.solver.constrain(lhs, out, span);
                        self.solver.constrain(rhs, out, span);
                        out
                    }
                }
            }
        }
    }

    fn classify_nullishness(&self, ty: TypeId, visited: &mut Vec<TypeId>) -> Undefinedness {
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

    fn strip_nullish(&mut self, ty: TypeId) -> TypeId {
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

    fn infer_conditional_expression(
        &mut self,
        cond: &'a ConditionalExpression<'a>,
        span: Span,
    ) -> TypeId {
        self.infer_expression(&cond.test);
        let base_symbols = self.symbols.clone();
        let then_facts = extract_facts(&cond.test, self.scoping, true);
        let else_facts = extract_facts(&cond.test, self.scoping, false);

        self.apply_narrow_facts(&then_facts);
        let cons_ty = self.infer_expression(&cond.consequent);
        let cons_symbols = std::mem::replace(&mut self.symbols, base_symbols);

        self.apply_narrow_facts(&else_facts);
        let alt_ty = self.infer_expression(&cond.alternate);
        let alt_symbols = std::mem::take(&mut self.symbols);

        self.symbols = self.merge_env_list(vec![cons_symbols, alt_symbols], span);

        let (_, out) = self.solver.arena.fresh_var(self.level, span);
        self.solver
            .constrain(cons_ty, out, self.span_of(&cond.consequent));
        self.solver
            .constrain(alt_ty, out, self.span_of(&cond.alternate));
        out
    }

    fn infer_assignment_expression(
        &mut self,
        assign: &'a AssignmentExpression<'a>,
        span: Span,
    ) -> TypeId {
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
            AssignmentOperator::LogicalAnd
            | AssignmentOperator::LogicalOr
            | AssignmentOperator::LogicalNullish => {
                let lhs_ty = self.read_assignment_target(&assign.left);
                let (_, out) = self.solver.arena.fresh_var(self.level, span);
                self.solver.constrain(lhs_ty, out, span);
                self.solver.constrain(rhs_ty, out, span);
                out
            }
        };

        if let AssignmentTarget::AssignmentTargetIdentifier(ident) = &assign.left {
            let ref_id = ident.reference_id();
            if let Some(sym_id) = self.scoping.get_reference(ref_id).symbol_id() {
                self.record_symbol(sym_id, BindingEntry::Mono(new_ty));
                self.hover_types.push((
                    self.shift_raw_span(ident.span),
                    new_ty,
                    Polarity::Positive,
                ));
            }
        }
        new_ty
    }

    fn read_assignment_target(&mut self, target: &AssignmentTarget<'_>) -> TypeId {
        if let AssignmentTarget::AssignmentTargetIdentifier(ident) = target {
            let ref_id = ident.reference_id();
            if let Some(sym_id) = self.scoping.get_reference(ref_id).symbol_id() {
                return self.lookup_symbol(sym_id);
            }
        }
        self.solver.arena.unknown()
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

    fn resolve_entry(&mut self, entry: BindingEntry) -> TypeId {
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
    fn infers_destructuring_defaults_rest_params_and_variadic_trace() {
        assert_inline(
            r#"
const user = { name: "Ada", age: 36, active: true };
const { name, age: years, ...restObj } = user;
//      ^? string
//                 ^? number
//                           ^? { active: boolean }

const { missing = "fallback", age = "ignored" } = user;
//      ^? string
//                            ^? number

const [first, second, ...tail] = [10, 20, 30];
//     ^? number
//            ^? number
//                       ^? number[]

function getName({ name }) {
//       ^? <T>({ name: T }) => T
  return name;
}
const n = getName({ name: "Grace", rank: 1 });
//    ^? string

function head([x]) {
//       ^? <T>(T[]) => T
  return x;
}
const h = head(["first", "second"]);
//    ^? string

function collect(...xs) {
//       ^? <T>(...T[]) => T[]
  return xs;
}
const nums = collect(1, 2, 3);
//    ^? number[]
const mixed = collect(1, "two");
//    ^? (number | string)[]

function withDefault(x = 0) {
  return x;
}
const defStr = withDefault("hi");
//    ^? number | string

// Variadic higher-order wrapper preserving polymorphism (TEST_CORPUS §1)!
function wrap(x) {
  return [x];
}
function trace(fn) {
  return (...args) => fn(...args);
}
const tracedWrap = trace(wrap);
const c = tracedWrap(true);
//    ^? boolean[]
const d = tracedWrap("hello");
//    ^? string[]
"#,
        );
    }

    #[test]
    fn infers_deferred_polymorphic_add_and_operators() {
        assert_inline(
            r#"
function add(a, b) {
  return a + b;
}

const n = add(1, 2);
//    ^? number

const s = add("foo", "bar");
//    ^? string

const mixed = add("count: ", 5);
//    ^? string

const big = add(1n, 2n);
//    ^? bigint

// Chained deferred `+` must instantiate transitively!
function add3(a, b, c) {
  return a + b + c;
}
const n3 = add3(1, 2, 3);
//    ^? number
const s3 = add3(1, 2, "!");
//    ^? string

const diff = 10 - 3;
//    ^? number
const cmp = 1 < 2;
//    ^? boolean
const neg = !cmp;
//    ^? boolean
const tag = typeof n;
//    ^? string

const fallback1 = null ?? "default";
//    ^? string
const fallback2 = 42 ?? "default";
//    ^? number
const orVal = undefined || true;
//    ^? boolean
"#,
        );
    }

    #[test]
    fn infers_branches_ternary_switch_ssa_phi_and_never_propagation() {
        assert_inline(
            r#"
function pick(flag) {
  if (flag) {
    return 1;
  } else {
    return "one";
  }
}
const p = pick(true);
//    ^? number | string

function maybe(flag) {
  if (flag) {
    return 1;
  }
}
const m = maybe(true);
//    ^? number | undefined

function fail() {
  throw "boom";
}
const dead = fail();
//    ^? never

function guardReturn(flag) {
  if (flag) {
    throw "bad";
  }
  return 42;
}
const ok = guardReturn(false);
//    ^? number

const tern = true ? 1 : "hi";
//    ^? number | string

// SSA-style phi merge across if/else reassignment
function phiMerge(flag) {
  let out = null;
  if (flag) {
    out = 10;
  } else {
    out = "ten";
  }
  return out;
}
const merged = phiMerge(true);
//    ^? number | string

// Exhaustive switch with default produces no spurious `undefined`
function switchTest(k) {
  switch (k) {
    case 1:
      return "a";
    case 2:
      return 2;
    default:
      return true;
  }
}
const sw = switchTest(1);
//    ^? number | string | boolean
"#,
        );
    }

    #[test]
    fn narrows_types_across_typeof_nullish_truthiness_in_and_is_array() {
        assert_inline(
            r#"
// typeof narrowing on a concrete union
const mixed = true ? "hi" : 42;
if (typeof mixed === "string") {
  const s = mixed;
  //    ^? string
} else {
  const n = mixed;
  //    ^? number
}

// Early-return typeof guard narrows the remainder of the function!
function onlyString(v) {
  if (typeof v !== "string") {
    return "fallback";
  }
  const narrowed = v;
  //    ^? string
  return narrowed;
}
const r = onlyString(123);
//    ^? string

// Nullish narrowing (`!= null` strips both null and undefined)
const maybe = true ? "ok" : (false ? null : undefined);
if (maybe != null) {
  const present = maybe;
  //    ^? string
} else {
  const absent = maybe;
  //    ^? null | undefined
}

// Truthiness guard & compound `&&`
if (maybe) {
  const truthy = maybe;
  //    ^? string
}

// `"prop" in obj` narrowing on structural union
const shape = true ? { radius: 10 } : { width: 5, height: 8 };
if ("radius" in shape) {
  const rad = shape.radius;
  //    ^? number
} else {
  const w = shape.width;
  //    ^? number
}

// `Array.isArray(x)` narrowing
const arrOrStr = true ? [1, 2] : "hello";
if (Array.isArray(arrOrStr)) {
  const first = arrOrStr[0];
  //    ^? number
} else {
  const strVal = arrOrStr;
  //    ^? string
}

// Ternary narrowing
const ternNarrow = typeof mixed === "number" ? mixed : 0;
//    ^? number
"#,
        );
    }

    #[test]
    fn supports_discriminated_unions_and_correlated_union_dispatch() {
        assert_inline(
            r#"
// Discriminated union narrowing (`msg.kind === "num"`)
const msg = true ? { kind: "num", val: 3.14 } : { kind: "str", val: "ok" };
if (msg.kind === "num") {
  const numVal = msg.val;
  //    ^? number
} else {
  const strVal = msg.val;
  //    ^? string
}

// Correlated union dispatch (strict TypeScript rejects this, jscheck handles it!)
const handlers = {
  num: (x) => x + 1,
  str: (x) => x + "!",
};

function dispatch(m) {
  return handlers[m.kind](m.val);
  // @no-error
}

const r1 = dispatch({ kind: "num", val: 3.14 });
//    ^? number

const r2 = dispatch({ kind: "str", val: "ok" });
//    ^? string

// Direct dispatch on a discriminated union without losing correlation!
const direct = handlers[msg.kind](msg.val);
//    ^? number | string
// @no-error

// Dynamic computed key lookup on an object table
function lookup(obj, key) {
  return obj[key];
}
const looked = lookup({ a: 1, b: "two" }, "b");
//    ^? string
"#,
        );
    }

    #[test]
    fn infers_loops_fixed_point_widening_and_for_of_for_in() {
        assert_inline(
            r#"
// for..of over typed array and string
const nums = [1, 2, 3];
for (const n of nums) {
  const doubled = n * 2;
  //    ^? number
  const item = n;
  //    ^? number
}

for (const ch of "abc") {
  const letter = ch;
  //    ^? string
}

// for..in keys are always strings
const obj = { a: 1, b: 2 };
for (const k in obj) {
  const key = k;
  //    ^? string
}

// Loop-carried reassignment widens across iterations via fixed-point merge
function loopWiden(limit) {
  let val = 0;
  for (let i = 0; i < limit; i++) {
    val = "changed";
  }
  return val;
}
const widened = loopWiden(5);
//    ^? number | string

// while loop narrowing on exit (`while (x != null)` leaves `x` narrowed to nullish)
const maybeNum = true ? 10 : null;
let cur = maybeNum;
while (cur != null) {
  const active = cur;
  //    ^? number
  cur = null;
}
"#,
        );
    }

    #[test]
    fn infers_direct_mutual_and_structurally_growing_recursion_safely() {
        assert_inline(
            r#"
// Direct numeric recursion
function fact(n) {
  return n <= 1 ? 1 : n * fact(n - 1);
}
const f = fact(5);
//    ^? number

// Mutual recursion (TEST_CORPUS §5)
function isEven(n) {
  return n === 0 ? true : isOdd(n - 1);
}
function isOdd(n) {
  return n === 0 ? false : isEven(n - 1);
}
const even = isEven(4);
//    ^? boolean
const odd = isOdd(3);
//    ^? boolean

// Structurally growing recursion — MUST terminate via recursive type μT!
function nest(n) {
  return n <= 0 ? 0 : [nest(n - 1)];
}
const nested = nest(10);
//    ^? number | (μT. number | T[])[]
// @no-error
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
    fn shares_classic_script_scope_and_isolates_module_scripts_in_html() {
        assert_inline_html(
            r#"<!doctype html>
<html>
  <body>
    <script type="application/json">
      { "version": 1, "enabled": true }
    </script>

    <!-- Classic script #1 defines a polymorphic helper in document scope -->
    <script>
      function wrap(x) {
      //       ^? <T>(T) => T[]
        return [x];
      }
      const sharedVal = "from-script-1";
    </script>

    <!-- Classic script #2 sees `wrap` and `sharedVal` from script #1 -->
    <script>
      const items = wrap("hello");
      //    ^? string[]
      const nums = wrap(42);
      //    ^? number[]
      const copy = sharedVal;
      //    ^? string
    </script>

    <!-- Module script can read globals but keeps its own bindings isolated -->
    <script type="module">
      const localOnly = 42;
      //    ^? number
      const wrappedLocal = wrap(localOnly);
      //    ^? number[]
    </script>

    <!-- Subsequent scripts MUST NOT see `localOnly` from the module script -->
    <script>
      const leaked = localOnly;
      //    ^? unknown
    </script>
  </body>
</html>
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
