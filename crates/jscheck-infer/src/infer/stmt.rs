//! Statement inference, demand-driven hoisting, branching, SSA phi merges, and loops.

use std::collections::{BTreeMap, HashMap};

use jscheck_types::{ClassId, GraftMap, GuardKind, Polarity, Span, TypeData, TypeId, TypeScheme};
use oxc_ast::ast::{
    AssignmentTarget, BindingPattern, Class, ClassElement, Declaration, DoWhileStatement,
    ExportAllDeclaration, ExportDefaultDeclaration, ExportDefaultDeclarationKind,
    ExportFromDeclaration, ExportNamedDeclaration, Expression, ForInStatement, ForOfStatement,
    ForStatement, ForStatementInit, ForStatementLeft, Function, IfStatement, ImportDeclaration,
    ImportDeclarationSpecifier, LogicalOperator, MethodDefinitionKind, Statement, SwitchStatement,
    TryStatement, VariableDeclaration, VariableDeclarationKind, WhileStatement,
};
use oxc_semantic::SymbolId;

use crate::ImportLink;
use crate::narrow::{
    GuardContext, NarrowFact, and_guards, extract_branch_guard, extract_expr_path, extract_facts,
    extract_function_predicate, extract_string_literal, extract_this_prop_guards, narrow_type,
    negate_guard, or_guards, unwrap_parens,
};

use super::{
    BindingEntry, ClassMeta, InferCtx, ReturnFrame, graft_binding_entry, module_export_name_str,
    static_property_key,
};

impl<'a, 'e> InferCtx<'a, 'e> {
    pub(super) fn infer_statements(&mut self, stmts: &'a [Statement<'a>]) {
        self.infer_statements_with_tail(stmts, false);
    }

    pub(super) fn infer_statements_with_tail(
        &mut self,
        stmts: &'a [Statement<'a>],
        is_fn_body_tail: bool,
    ) {
        // Register hoisted function declarations in this block for demand-driven inference:
        // functions infer in source order (seeing earlier `const`/`let` bindings) unless
        // referenced earlier, in which case they are inferred on demand at first reference.
        let block_level = self.level;
        for stmt in stmts {
            let (func, export_start) = match stmt {
                Statement::FunctionDeclaration(f) => (Some(f.as_ref()), None),
                Statement::ExportDeclaration(export) => match &export.declaration {
                    Declaration::FunctionDeclaration(f) => {
                        (Some(f.as_ref()), Some(export.span.start))
                    }
                    _ => (None, None),
                },
                _ => (None, None),
            };
            if let Some(f) = func
                && let Some(sym_id) = f.id.as_ref().and_then(|id| id.symbol_id.get())
            {
                self.pending_functions.insert(sym_id, (f, block_level));
                if let Some(es) = export_start {
                    self.pending_fn_jsdoc_starts.insert(sym_id, es);
                }
                self.try_record_function_body_predicate(sym_id, &f.params, f.body.as_deref());
            }
        }

        self.infer_statements_body(stmts, is_fn_body_tail);
    }

    fn infer_statements_body(&mut self, stmts: &'a [Statement<'a>], is_fn_body_tail: bool) {
        // Infer statements in source order, stopping live flow once terminated.
        for (idx, stmt) in stmts.iter().enumerate() {
            if self.terminated {
                break;
            }
            // Early-return guard clause (`if (guard) { return a; } <rest>` or
            // `if (guard) { return a; }` at the tail of a function body):
            // treat the remaining statements (or implicit `undefined` return) as the guarded
            // `else` branch so `ConditionalFlow` prunes dead return types polymorphically!
            if let Statement::IfStatement(if_stmt) = stmt
                && if_stmt.alternate.is_none()
                && !self.return_stack.is_empty()
                && (idx + 1 < stmts.len() || is_fn_body_tail)
                && self.try_infer_guarded_early_return_if(
                    if_stmt,
                    &stmts[idx + 1..],
                    is_fn_body_tail,
                )
            {
                break;
            }
            match stmt {
                Statement::FunctionDeclaration(f) => self.infer_hoisted_function_decl(f.as_ref()),
                Statement::ExportDeclaration(export) => match &export.declaration {
                    Declaration::FunctionDeclaration(f) => {
                        self.infer_hoisted_function_decl(f.as_ref());
                        if let Some(id) = &f.id
                            && let Some(sym_id) = id.symbol_id.get()
                            && let Some(&entry) = self
                                .symbols
                                .get(&sym_id)
                                .or_else(|| self.hoisted_schemes.get(&sym_id))
                        {
                            let name = id.name.as_str().to_string();
                            self.exported_named.insert(name.clone(), entry);
                            if let Some(pred) = self.fn_predicates.get(&sym_id).cloned() {
                                self.exported_predicates.insert(name.clone(), pred);
                            }
                            self.export_spans.insert(name, self.shift_raw_span(id.span));
                        }
                    }
                    _ => self.infer_statement(stmt),
                },
                _ => self.infer_statement(stmt),
            }
        }
    }

    pub(super) fn infer_hoisted_function_decl(&mut self, func: &'a Function<'a>) {
        let Some(sym_id) = func.id.as_ref().and_then(|id| id.symbol_id.get()) else {
            let outer_level = self.level;
            self.level += 1;
            self.infer_function_parts(&func.params, func.body.as_deref(), func.r#async);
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
        let prev_method_writes = self.class_method_this_writes.take();
        let export_doc_start = self.pending_fn_jsdoc_starts.remove(&sym_id);
        let jsdoc_block = self
            .jsdoc
            .block_at(func.span.start)
            .or_else(|| export_doc_start.and_then(|s| self.jsdoc.block_at(s)));
        let fn_ty = self.infer_function_parts_with_jsdoc(
            &func.params,
            func.body.as_deref(),
            func.r#async,
            jsdoc_block,
        );
        self.class_method_this_writes = prev_method_writes;
        self.level = saved_level;

        self.in_progress_functions.remove(&sym_id);
        self.try_record_function_body_predicate(sym_id, &func.params, func.body.as_deref());
        self.solver.constrain(fn_ty, placeholder, span);
        let scheme_entry = BindingEntry::Poly(TypeScheme {
            level: outer_level,
            body: fn_ty,
        });
        self.hoisted_schemes.insert(sym_id, scheme_entry);
        self.record_symbol(sym_id, scheme_entry);
        self.hover_types.push((span, fn_ty, Polarity::Positive));
    }

    pub(super) fn infer_statement(&mut self, stmt: &'a Statement<'a>) {
        match stmt {
            Statement::VariableDeclaration(decl) => self.infer_variable_declaration(decl),
            Statement::ClassDeclaration(class) => {
                self.infer_class(class.as_ref());
            }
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
            Statement::ImportDeclaration(import) => {
                self.infer_import_declaration(import);
            }
            Statement::ExportDeclaration(export) => {
                self.infer_declaration(&export.declaration, Some(export.span.start));
                self.record_declaration_exports(&export.declaration);
            }
            Statement::ExportNamedDeclaration(export) => {
                self.infer_export_named_declaration(export);
            }
            Statement::ExportFromDeclaration(export) => {
                self.infer_export_from_declaration(export);
            }
            Statement::ExportAllDeclaration(export) => {
                self.infer_export_all_declaration(export);
            }
            Statement::ExportDefaultDeclaration(export) => {
                self.infer_export_default_declaration(export);
            }
            _ => {}
        }
    }

    pub(super) fn guard_ctx(&self) -> GuardContext<'_> {
        GuardContext {
            scoping: self.scoping,
            class_ids: &self.class_ids,
            typeof_aliases: &self.typeof_aliases,
            fn_predicates: &self.fn_predicates,
        }
    }

    fn try_record_function_body_predicate(
        &mut self,
        sym_id: SymbolId,
        params: &oxc_ast::ast::FormalParameters<'_>,
        body: Option<&oxc_ast::ast::FunctionBody<'_>>,
    ) {
        let Some(body) = body else { return };
        if body.statements.len() != 1 {
            return;
        }
        if let Statement::ReturnStatement(ret) = &body.statements[0]
            && let Some(arg) = &ret.argument
            && let Some(pred) = extract_function_predicate(params, arg, &self.guard_ctx())
        {
            self.fn_predicates.insert(sym_id, pred);
        }
    }

    pub(super) fn extract_resolved_branch_guard(
        &mut self,
        test: &'a Expression<'a>,
    ) -> Option<(SymbolId, TypeId, GuardKind)> {
        let (sym, guard) = extract_branch_guard(test, &self.guard_ctx())?;
        let entry = *self.symbols.get(&sym)?;
        let scrutinee_ty = self.resolve_entry(entry);
        Some((sym, scrutinee_ty, guard))
    }

    /// Extract guards for the whole condition as a conjunction over one or
    /// more scrutinees. Prefers a single-scrutinee guard when the condition
    /// collapses to one; otherwise requires *every* top-level `&&` conjunct to
    /// be a single-scrutinee guard (partial coverage would unsoundly prune).
    fn extract_resolved_branch_guards(
        &mut self,
        test: &'a Expression<'a>,
    ) -> Option<Vec<(SymbolId, TypeId, GuardKind)>> {
        if let Some(single) = self.extract_resolved_branch_guard(test) {
            return Some(vec![single]);
        }
        let mut parts = Vec::new();
        Self::and_conjuncts(test, &mut parts);
        if parts.len() < 2 {
            return None;
        }
        let mut guards = Vec::with_capacity(parts.len());
        for part in parts {
            let (sym, guard) = extract_branch_guard(part, &self.guard_ctx())?;
            let entry = *self.symbols.get(&sym)?;
            let scrutinee_ty = self.resolve_entry(entry);
            guards.push((sym, scrutinee_ty, guard));
        }
        Some(guards)
    }

    fn and_conjuncts<'b>(expr: &'b Expression<'b>, out: &mut Vec<&'b Expression<'b>>) {
        match unwrap_parens(expr) {
            Expression::LogicalExpression(logical) if logical.operator == LogicalOperator::And => {
                Self::and_conjuncts(&logical.left, out);
                Self::and_conjuncts(&logical.right, out);
            }
            _ => out.push(expr),
        }
    }

    /// Emit the guarded return-flow constraint joining two branch return
    /// frames under a (possibly multi-scrutinee) conjunction guard.
    fn emit_guarded_return_flow(
        &mut self,
        guards: &[(SymbolId, TypeId, GuardKind)],
        then_val: TypeId,
        else_val: TypeId,
        span: Span,
    ) {
        let Some(parent) = self.return_stack.last_mut() else {
            return;
        };
        let parent_ret = parent.ret_ty;
        parent.saw_return = true;
        match guards {
            [(.., scrutinee_ty, guard)] => self.solver.add_deferred_conditional_flow(
                *scrutinee_ty,
                guard.clone(),
                then_val,
                else_val,
                parent_ret,
                span,
            ),
            _ => self.solver.add_deferred_conditional_flow_multi(
                guards
                    .iter()
                    .map(|&(_, scrutinee_ty, ref guard)| (scrutinee_ty, guard.clone()))
                    .collect(),
                then_val,
                else_val,
                parent_ret,
                span,
            ),
        }
    }

    pub(super) fn apply_fallback_guard_filter(
        &mut self,
        base_symbols: &HashMap<SymbolId, BindingEntry>,
        guard_sym: SymbolId,
        scrutinee_ty: TypeId,
        guard: GuardKind,
        span: Span,
    ) {
        // `apply_narrow_facts` may already have rebound `guard_sym`. When the
        // fact-narrowed type is still a lazy `Var` (e.g. a `GuardFilter` var for a
        // truthiness fact), the full guard must still be applied — skipping it
        // whenever the binding changed dropped disjunctive guards
        // (`a && (b.x || b.y)`) whose only encoding is the fallback filter,
        // leaving concrete leaves (e.g. a `string` call-site argument)
        // unfiltered in the then-branch. When fact-narrowing produced a concrete
        // type instead (e.g. `undefined` for `entry === undefined`), the guard is
        // already exact, so preserve the previous skip.
        let Some(&entry) = self.symbols.get(&guard_sym) else {
            return;
        };
        if self.symbols.get(&guard_sym) != base_symbols.get(&guard_sym) {
            let current_ty = self.resolve_entry(entry);
            if !matches!(self.solver.arena.get(current_ty), TypeData::Var(_)) {
                return;
            }
        }
        let (_, filtered) = self.solver.arena.fresh_var(self.level, span);
        self.solver
            .add_deferred_guard_filter(scrutinee_ty, guard, filtered, span);
        self.symbols.insert(guard_sym, BindingEntry::Mono(filtered));
    }

    /// Apply one `GuardFilter` per top-level `&&` conjunct of `test` that is a
    /// single-scrutinee guard. Only sound for the then-branch (a conjunction is
    /// true iff every conjunct is true); the else-branch implies only one
    /// conjunct failed, so conjunct filters must not be negated there.
    ///
    /// This covers conditions `extract_branch_guard` rejects wholesale because
    /// the conjuncts mention different symbols (e.g.
    /// `typeLength >= 4 && value && (value.isMatrix2 || …)`), where `extract_facts`
    /// can only narrow the decomposable conjuncts and the disjunctive one would
    /// otherwise leave concrete leaves unfiltered. Each conjunct filter chains
    /// on the current binding, so filters intersect instead of replacing each
    /// other.
    fn apply_conjunct_guard_filters(&mut self, test: &'a Expression<'a>, span: Span) {
        fn conjuncts<'b>(expr: &'b Expression<'b>, out: &mut Vec<&'b Expression<'b>>) {
            match unwrap_parens(expr) {
                Expression::LogicalExpression(logical)
                    if logical.operator == LogicalOperator::And =>
                {
                    conjuncts(&logical.left, out);
                    conjuncts(&logical.right, out);
                }
                _ => out.push(expr),
            }
        }
        let mut parts = Vec::new();
        conjuncts(test, &mut parts);
        for part in parts {
            let Some((sym, guard)) = extract_branch_guard(part, &self.guard_ctx()) else {
                continue;
            };
            let Some(&entry) = self.symbols.get(&sym) else {
                continue;
            };
            let src_ty = self.resolve_entry(entry);
            if matches!(self.solver.arena.get(src_ty), TypeData::Never) {
                continue;
            }
            let (_, filtered) = self.solver.arena.fresh_var(self.level, span);
            self.solver
                .add_deferred_guard_filter(src_ty, guard, filtered, span);
            self.symbols.insert(sym, BindingEntry::Mono(filtered));
        }
    }

    /// Handle early-return guard clauses (`if (guard) { return a; } <rest>`) by evaluating
    /// `<rest>` as the guarded `else` continuation and connecting both return paths via
    /// [`DeferredConstraint::ConditionalFlow`]. Returns `true` if `<rest>` was consumed.
    fn try_infer_guarded_early_return_if(
        &mut self,
        if_stmt: &'a IfStatement<'a>,
        rest: &'a [Statement<'a>],
        is_fn_body_tail: bool,
    ) -> bool {
        let Some(guards) = self.extract_resolved_branch_guards(&if_stmt.test) else {
            return false;
        };

        self.infer_expression(&if_stmt.test);
        let span = self.shift_raw_span(if_stmt.span);
        let base_symbols = self.symbols.clone();
        let then_facts = extract_facts(&if_stmt.test, self.scoping, true);
        let else_facts = extract_facts(&if_stmt.test, self.scoping, false);

        // Consequent branch with its own sub-return frame.
        let (_, then_ret) = self.solver.arena.fresh_var(self.level, span);
        self.return_stack.push(ReturnFrame {
            ret_ty: then_ret,
            saw_return: false,
        });
        self.terminated = false;
        self.apply_narrow_facts(&then_facts, span);
        for (guard_sym, scrutinee_ty, guard) in &guards {
            self.apply_fallback_guard_filter(
                &base_symbols,
                *guard_sym,
                *scrutinee_ty,
                guard.clone(),
                span,
            );
        }
        let post_then_narrow = self.symbols.clone();
        self.infer_statement(&if_stmt.consequent);
        let then_frame = self.return_stack.pop().expect("return frame balanced");
        let then_symbols = std::mem::replace(&mut self.symbols, base_symbols.clone());
        let then_terminated = self.terminated;

        if then_terminated {
            // `then` exited early -> the remaining statements `rest` ARE the `else` branch!
            let (_, else_ret) = self.solver.arena.fresh_var(self.level, span);
            self.return_stack.push(ReturnFrame {
                ret_ty: else_ret,
                saw_return: false,
            });
            self.terminated = false;
            self.apply_narrow_facts(&else_facts, span);
            // Only a single-scrutinee guard can be negated for the else
            // continuation; a conjunction implies only that some conjunct
            // failed, so no per-scrutinee filter is sound there.
            if let [(guard_sym, scrutinee_ty, guard)] = guards.as_slice() {
                self.apply_fallback_guard_filter(
                    &base_symbols,
                    *guard_sym,
                    *scrutinee_ty,
                    negate_guard(guard.clone()),
                    span,
                );
            }
            self.infer_statements_body(rest, is_fn_body_tail);
            let else_frame = self.return_stack.pop().expect("return frame balanced");
            let else_terminated = self.terminated;

            // If we are at the function body tail and `else` fell off the end without returning,
            // that fallthrough produces implicit `undefined` on the `else` path only!
            let (else_val, else_has_val, final_terminated) = if !else_terminated && is_fn_body_tail
            {
                let undef = self.solver.arena.undefined();
                self.solver.constrain(undef, else_frame.ret_ty, span);
                (else_frame.ret_ty, true, true)
            } else if else_frame.saw_return {
                (else_frame.ret_ty, true, else_terminated)
            } else {
                (self.solver.arena.never(), false, else_terminated)
            };

            if then_frame.saw_return || else_has_val {
                let then_val = if then_frame.saw_return {
                    then_frame.ret_ty
                } else {
                    self.solver.arena.never()
                };
                self.emit_guarded_return_flow(&guards, then_val, else_val, span);
            }

            self.terminated = final_terminated;
            return true;
        }

        // `then` did NOT terminate -> handle normally (merge `then` and implicit empty `else`),
        // letting the loop continue with `rest`!
        self.terminated = false;
        self.apply_narrow_facts(&else_facts, span);
        if let [(guard_sym, scrutinee_ty, guard)] = guards.as_slice() {
            self.apply_fallback_guard_filter(
                &base_symbols,
                *guard_sym,
                *scrutinee_ty,
                negate_guard(guard.clone()),
                span,
            );
        }
        let post_else_narrow = self.symbols.clone();
        let else_symbols = std::mem::take(&mut self.symbols);
        let else_terminated = self.terminated;

        if then_frame.saw_return {
            let never = self.solver.arena.never();
            self.emit_guarded_return_flow(&guards, then_frame.ret_ty, never, span);
        }

        self.merge_branches_guarded(
            &base_symbols,
            &post_then_narrow,
            then_symbols,
            then_terminated,
            &post_else_narrow,
            else_symbols,
            else_terminated,
            Some(guards),
            span,
        );
        false
    }

    fn infer_if_statement(&mut self, if_stmt: &'a IfStatement<'a>) {
        let branch_guards = self.extract_resolved_branch_guards(&if_stmt.test);
        self.infer_expression(&if_stmt.test);
        let span = self.shift_raw_span(if_stmt.span);
        let base_symbols = self.symbols.clone();
        let base_this_props = self.narrowed_this_props.clone();

        let then_facts = extract_facts(&if_stmt.test, self.scoping, true);
        let else_facts = extract_facts(&if_stmt.test, self.scoping, false);
        let then_this_guards = extract_this_prop_guards(&if_stmt.test, self.scoping, true);
        let else_this_guards = extract_this_prop_guards(&if_stmt.test, self.scoping, false);

        let track_guarded_returns = branch_guards.is_some() && !self.return_stack.is_empty();

        // Consequent branch with positive narrowing facts.
        let then_sub_frame = if track_guarded_returns {
            let (_, r) = self.solver.arena.fresh_var(self.level, span);
            self.return_stack.push(ReturnFrame {
                ret_ty: r,
                saw_return: false,
            });
            true
        } else {
            false
        };
        self.terminated = false;
        self.apply_narrow_facts(&then_facts, span);
        self.apply_this_prop_guards(&then_this_guards, span);
        if let Some(guards) = &branch_guards {
            for (guard_sym, scrutinee_ty, guard) in guards {
                self.apply_fallback_guard_filter(
                    &base_symbols,
                    *guard_sym,
                    *scrutinee_ty,
                    guard.clone(),
                    span,
                );
            }
        } else {
            self.apply_conjunct_guard_filters(&if_stmt.test, span);
        }
        let post_then_narrow = self.symbols.clone();
        self.infer_statement(&if_stmt.consequent);
        let then_frame = if then_sub_frame {
            self.return_stack.pop()
        } else {
            None
        };
        let then_symbols = std::mem::replace(&mut self.symbols, base_symbols.clone());
        let then_this_props =
            std::mem::replace(&mut self.narrowed_this_props, base_this_props.clone());
        let then_terminated = self.terminated;

        // Alternate branch with negative narrowing facts.
        let else_sub_frame = if track_guarded_returns {
            let (_, r) = self.solver.arena.fresh_var(self.level, span);
            self.return_stack.push(ReturnFrame {
                ret_ty: r,
                saw_return: false,
            });
            true
        } else {
            false
        };
        self.terminated = false;
        self.apply_narrow_facts(&else_facts, span);
        self.apply_this_prop_guards(&else_this_guards, span);
        // Only a single-scrutinee guard can be negated for the else branch;
        // for a conjunction, the else branch implies only that *some*
        // conjunct failed, so no per-scrutinee filter is sound there.
        if let Some([(guard_sym, scrutinee_ty, guard)]) = branch_guards.as_deref() {
            self.apply_fallback_guard_filter(
                &base_symbols,
                *guard_sym,
                *scrutinee_ty,
                negate_guard(guard.clone()),
                span,
            );
        }
        let post_else_narrow = self.symbols.clone();
        if let Some(alt) = &if_stmt.alternate {
            self.infer_statement(alt);
        }
        let else_frame = if else_sub_frame {
            self.return_stack.pop()
        } else {
            None
        };
        let else_symbols = std::mem::take(&mut self.symbols);
        let else_this_props = std::mem::take(&mut self.narrowed_this_props);
        let else_terminated = self.terminated;

        self.narrowed_this_props = match (then_terminated, else_terminated) {
            (true, false) => else_this_props,
            (false, true) => then_this_props,
            _ => base_this_props,
        };

        if let (Some(guards), Some(tf), Some(ef)) = (&branch_guards, then_frame, else_frame)
            && (tf.saw_return || ef.saw_return)
        {
            let then_val = if tf.saw_return {
                tf.ret_ty
            } else {
                self.solver.arena.never()
            };
            let else_val = if ef.saw_return {
                ef.ret_ty
            } else {
                self.solver.arena.never()
            };
            self.emit_guarded_return_flow(guards, then_val, else_val, span);
        }

        self.merge_branches_guarded(
            &base_symbols,
            &post_then_narrow,
            then_symbols,
            then_terminated,
            &post_else_narrow,
            else_symbols,
            else_terminated,
            branch_guards,
            span,
        );
    }

    pub(super) fn apply_narrow_facts(&mut self, facts: &[NarrowFact], span: Span) {
        for fact in facts {
            let sym = fact.symbol();
            if let Some(&entry) = self.symbols.get(&sym) {
                let current_ty = self.resolve_entry(entry);
                let narrowed = narrow_type(
                    self.solver,
                    current_ty,
                    fact,
                    &self.class_ids,
                    self.level,
                    span,
                );
                if narrowed != current_ty {
                    if matches!(self.solver.arena.get(narrowed), TypeData::Never)
                        && !matches!(self.solver.arena.get(current_ty), TypeData::Never)
                    {
                        // Contradictory guard (e.g. `else` of `if (!x)` when `x` is provably `null`):
                        // mark this branch unreachable so post-branch SSA merges use only the live branch.
                        self.terminated = true;
                    }
                    self.symbols.insert(sym, BindingEntry::Mono(narrowed));
                }
            }
        }
    }

    fn infer_switch_statement(&mut self, switch_stmt: &'a SwitchStatement<'a>) {
        if self.try_infer_guarded_switch_statement(switch_stmt) {
            return;
        }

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

    /// Lower `switch (msg.kind)` / `switch (mode)` / `switch (typeof x)` statements whose cases
    /// match string literals using per-case `GuardFilter` + `ConditionalFlow`, pruning dead
    /// case returns polymorphically and eliminating `default` when a union exhaustively matches
    /// the explicit `case`s.
    fn try_infer_guarded_switch_statement(&mut self, switch_stmt: &'a SwitchStatement<'a>) -> bool {
        if self.return_stack.is_empty() || switch_stmt.cases.is_empty() {
            return false;
        }
        // Extract discriminant as either `typeof <path>` or `<path>`.
        enum SwitchDisc {
            Path(Vec<String>),
            Typeof(Vec<String>),
        }
        let disc_expr = unwrap_parens(&switch_stmt.discriminant);
        let (disc_sym, disc_kind) = match disc_expr {
            Expression::UnaryExpression(u) if u.operator == oxc_ast::ast::UnaryOperator::Typeof => {
                let Some((sym, path)) = extract_expr_path(&u.argument, self.scoping) else {
                    return false;
                };
                (sym, SwitchDisc::Typeof(path))
            }
            _ => {
                let Some((sym, path)) = extract_expr_path(disc_expr, self.scoping) else {
                    return false;
                };
                if path.is_empty()
                    && let Some((base_sym, base_path)) = self.typeof_aliases.get(&sym)
                {
                    (*base_sym, SwitchDisc::Typeof(base_path.clone()))
                } else {
                    (sym, SwitchDisc::Path(path))
                }
            }
        };
        let Some(&disc_entry) = self.symbols.get(&disc_sym) else {
            return false;
        };

        // Pre-validate that every non-default case test is a string literal so all guards
        // (including `default`'s negated conjunction) are 100% exact.
        let mut parsed_case_guards: Vec<Option<GuardKind>> =
            Vec::with_capacity(switch_stmt.cases.len());
        let mut all_explicit_guards: Vec<GuardKind> = Vec::new();
        for case in &switch_stmt.cases {
            if let Some(test) = &case.test {
                let Some(lit) = extract_string_literal(test) else {
                    return false;
                };
                let g = match &disc_kind {
                    SwitchDisc::Path(path) => GuardKind::prop_path(
                        path,
                        GuardKind::EqualsStr {
                            value: lit,
                            positive: true,
                        },
                    ),
                    SwitchDisc::Typeof(path) => GuardKind::prop_path(
                        path,
                        GuardKind::Typeof {
                            tag: lit,
                            positive: true,
                        },
                    ),
                };
                all_explicit_guards.push(g.clone());
                parsed_case_guards.push(Some(g));
            } else {
                parsed_case_guards.push(None);
            }
        }
        if all_explicit_guards.is_empty() {
            return false;
        }

        let disc_ty = self.resolve_entry(disc_entry);
        self.infer_expression(&switch_stmt.discriminant);
        let span = self.shift_raw_span(switch_stmt.span);
        let entry_symbols = self.symbols.clone();

        let default_guard = and_guards(
            all_explicit_guards
                .iter()
                .cloned()
                .map(negate_guard)
                .collect(),
        );

        let mut has_default = false;
        let mut surviving_envs: Vec<HashMap<SymbolId, BindingEntry>> = Vec::new();
        let mut all_cases_terminated = true;
        let mut pending_fallthrough_guards: Vec<GuardKind> = Vec::new();
        let mut pending_has_default = false;
        let mut case_return_flows: Vec<(GuardKind, TypeId)> = Vec::new();

        for (idx, case) in switch_stmt.cases.iter().enumerate() {
            if let Some(test) = &case.test {
                self.infer_expression(test);
            } else {
                has_default = true;
            }
            match &parsed_case_guards[idx] {
                Some(g) => pending_fallthrough_guards.push(g.clone()),
                None => pending_has_default = true,
            }
            if case.consequent.is_empty() && idx + 1 < switch_stmt.cases.len() {
                // Empty fallthrough label (`case "a": case "b": ...`) — group guards together!
                continue;
            }

            let mut group_guards = std::mem::take(&mut pending_fallthrough_guards);
            if pending_has_default {
                pending_has_default = false;
                if let Some(dg) = &default_guard {
                    group_guards.push(dg.clone());
                }
            }
            let combined_guard = or_guards(group_guards);

            self.symbols = entry_symbols.clone();
            self.terminated = false;
            if let Some(ref g) = combined_guard {
                let (_, filtered) = self.solver.arena.fresh_var(self.level, span);
                self.solver
                    .add_deferred_guard_filter(disc_ty, g.clone(), filtered, span);
                self.symbols.insert(disc_sym, BindingEntry::Mono(filtered));
            }

            let (_, case_ret) = self.solver.arena.fresh_var(self.level, span);
            self.return_stack.push(ReturnFrame {
                ret_ty: case_ret,
                saw_return: false,
            });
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
            let case_frame = self.return_stack.pop().expect("return frame balanced");

            if case_frame.saw_return
                && let Some(g) = combined_guard
            {
                case_return_flows.push((g, case_frame.ret_ty));
            }

            if !self.terminated || broke {
                all_cases_terminated = false;
                surviving_envs.push(self.symbols.clone());
            }
        }

        if !case_return_flows.is_empty()
            && let Some(parent) = self.return_stack.last_mut()
        {
            let parent_ret = parent.ret_ty;
            parent.saw_return = true;
            let never = self.solver.arena.never();
            for (g, ret_ty) in case_return_flows {
                self.solver
                    .add_deferred_conditional_flow(disc_ty, g, ret_ty, never, parent_ret, span);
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
        true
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

    pub(super) fn collect_iterable_leaves(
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
        self.loop_depth += 1;

        // Pass 1: run loop body once from entry state.
        self.terminated = false;
        self.apply_narrow_facts(body_facts, span);
        run_body(self);
        let pass1_symbols = std::mem::take(&mut self.symbols);

        // Widen loop-carried bindings by merging entry and pass-1 end states.
        let widened = self.merge_env_list(vec![entry_symbols.clone(), pass1_symbols], span);

        // Pass 2: only re-run body for top-level loops (`loop_depth == 1`) so deeply nested
        // loops stay linear O(1) instead of O(2^depth) while still converging cleanly.
        let final_symbols = if self.loop_depth == 1 && widened != entry_symbols {
            self.symbols = widened.clone();
            self.terminated = false;
            self.apply_narrow_facts(body_facts, span);
            run_body(self);
            let pass2_symbols = std::mem::take(&mut self.symbols);
            self.merge_env_list(vec![widened, pass2_symbols], span)
        } else {
            widened
        };

        self.loop_depth -= 1;
        self.symbols = final_symbols;
        self.terminated = false;
        self.apply_narrow_facts(exit_facts, span);
    }

    #[allow(clippy::too_many_arguments)]
    fn merge_branches_guarded(
        &mut self,
        base_symbols: &HashMap<SymbolId, BindingEntry>,
        post_then_narrow: &HashMap<SymbolId, BindingEntry>,
        then_symbols: HashMap<SymbolId, BindingEntry>,
        then_terminated: bool,
        post_else_narrow: &HashMap<SymbolId, BindingEntry>,
        else_symbols: HashMap<SymbolId, BindingEntry>,
        else_terminated: bool,
        branch_guards: Option<Vec<(SymbolId, TypeId, GuardKind)>>,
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
                if let Some(guards) = &branch_guards {
                    let mut merged = then_symbols;
                    let mut keys: Vec<SymbolId> = merged.keys().copied().collect();
                    keys.sort_unstable();
                    for sym_id in keys {
                        let Some(&a) = merged.get(&sym_id) else {
                            continue;
                        };
                        let Some(&b) = else_symbols.get(&sym_id) else {
                            continue;
                        };
                        if a == b {
                            continue;
                        }
                        // If a symbol was only narrowed (never reassigned in either branch),
                        // restore its pre-branch binding instead of wrapping it in a phi!
                        if post_then_narrow.get(&sym_id) == Some(&a)
                            && post_else_narrow.get(&sym_id) == Some(&b)
                            && let Some(&orig) = base_symbols.get(&sym_id)
                        {
                            merged.insert(sym_id, orig);
                            continue;
                        }
                        let ty_a = self.resolve_entry(a);
                        let ty_b = self.resolve_entry(b);
                        let (_, phi) = self.solver.arena.fresh_var(self.level, span);
                        match guards.as_slice() {
                            [(.., scrutinee_ty, guard)] => {
                                self.solver.add_deferred_conditional_flow(
                                    *scrutinee_ty,
                                    guard.clone(),
                                    ty_a,
                                    ty_b,
                                    phi,
                                    span,
                                );
                            }
                            _ => {
                                self.solver.add_deferred_conditional_flow_multi(
                                    guards
                                        .iter()
                                        .map(|&(_, scrutinee_ty, ref guard)| {
                                            (scrutinee_ty, guard.clone())
                                        })
                                        .collect(),
                                    ty_a,
                                    ty_b,
                                    phi,
                                    span,
                                );
                            }
                        }
                        merged.insert(sym_id, BindingEntry::Mono(phi));
                    }
                    self.symbols = merged;
                } else {
                    self.symbols = self.merge_env_list(vec![then_symbols, else_symbols], span);
                }
                self.terminated = false;
            }
        }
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

    pub(super) fn merge_env_list(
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

    fn infer_declaration(&mut self, decl: &'a Declaration<'a>, export_jsdoc_start: Option<u32>) {
        match decl {
            Declaration::VariableDeclaration(var_decl) => {
                self.infer_variable_declaration_with_jsdoc(var_decl, export_jsdoc_start)
            }
            Declaration::ClassDeclaration(class) => {
                self.infer_class(class.as_ref());
            }
            _ => {}
        }
    }

    pub(super) fn infer_class(&mut self, class: &'a Class<'a>) -> TypeId {
        let class_name = class
            .id
            .as_ref()
            .map(|id| id.name.as_str().to_string())
            .unwrap_or_else(|| "<anonymous class>".to_string());

        let parent_cid =
            self.resolve_super_class_id(class.heritage.as_ref().map(|h| &h.expression));
        let class_id = self
            .solver
            .arena
            .alloc_class(class_name.clone(), parent_cid);

        if let Some(id) = &class.id
            && let Some(sym_id) = id.symbol_id.get()
        {
            self.class_ids.insert(sym_id, class_id);
            if self.write_globals
                && self.scoping.symbol_scope_id(sym_id) == self.scoping.root_scope_id()
            {
                self.global_classes.insert(class_name, class_id);
            }
        }

        let parent_meta = parent_cid.and_then(|cid| self.class_meta.get(&cid).cloned());
        let mut proto_fields = parent_meta
            .as_ref()
            .map(|m| m.proto_fields.clone())
            .unwrap_or_default();

        let outer_level = self.level;
        self.level += 1;

        let mut ctor_method = None;
        let mut getter_this_tys: Vec<(TypeId, Span)> = Vec::new();
        let mut static_fields: BTreeMap<String, TypeId> = BTreeMap::new();
        let mut static_getter_this_tys: Vec<(TypeId, Span)> = Vec::new();
        let prev_method_this_writes = self.class_method_this_writes.replace(BTreeMap::new());
        for elem in &class.body.body {
            match elem {
                ClassElement::PropertyDefinition(prop) if !prop.r#static => {
                    if let Some(key_name) = static_property_key(&prop.key) {
                        let prop_span = self.shift_raw_span(prop.span);
                        let val_ty = prop
                            .value
                            .as_ref()
                            .map(|v| self.infer_expression(v))
                            .unwrap_or_else(|| self.solver.arena.undefined());
                        let (_, cell_ty) = self.solver.arena.fresh_var(self.level, prop_span);
                        self.solver.constrain(val_ty, cell_ty, prop_span);
                        proto_fields.insert(key_name, cell_ty);
                    }
                }
                ClassElement::PropertyDefinition(prop) => {
                    let saved_mw = self.class_method_this_writes.take();
                    let prop_span = self.shift_raw_span(prop.span);
                    let val_ty = prop
                        .value
                        .as_ref()
                        .map(|v| self.infer_expression(v))
                        .unwrap_or_else(|| self.solver.arena.undefined());
                    self.class_method_this_writes = saved_mw;
                    if let Some(key_name) = static_property_key(&prop.key) {
                        let (_, cell_ty) = self.solver.arena.fresh_var(self.level, prop_span);
                        self.solver.constrain(val_ty, cell_ty, prop_span);
                        static_fields.insert(key_name, cell_ty);
                    }
                }
                ClassElement::MethodDefinition(method) if !method.r#static => match method.kind {
                    MethodDefinitionKind::Constructor => {
                        ctor_method = Some(method.as_ref());
                    }
                    MethodDefinitionKind::Method => {
                        if let Some(key_name) = static_property_key(&method.key) {
                            let fn_ty = self.infer_function_parts(
                                &method.value.params,
                                method.value.body.as_deref(),
                                method.value.r#async,
                            );
                            proto_fields.insert(key_name, fn_ty);
                        }
                    }
                    MethodDefinitionKind::Get => {
                        if let Some(key_name) = static_property_key(&method.key) {
                            let fn_ty = self.infer_function_parts(
                                &method.value.params,
                                method.value.body.as_deref(),
                                method.value.r#async,
                            );
                            let method_span = self.shift_raw_span(method.span);
                            let (getter_this, ret_ty) = match self.solver.arena.get(fn_ty) {
                                TypeData::Func { this_ty, ret, .. } => (*this_ty, *ret),
                                _ => (None, self.solver.arena.unknown()),
                            };
                            if let Some(gt) = getter_this {
                                getter_this_tys.push((gt, method_span));
                            }
                            let cell_ty = match proto_fields.get(&key_name).copied() {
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
                            proto_fields.insert(key_name, cell_ty);
                        }
                    }
                    MethodDefinitionKind::Set => {
                        if let Some(key_name) = static_property_key(&method.key) {
                            // Infer the setter body to type-check it, while exposing the accessor
                            // as a writable property cell rather than a callable `Func`.
                            let _fn_ty = self.infer_function_parts(
                                &method.value.params,
                                method.value.body.as_deref(),
                                method.value.r#async,
                            );
                            let method_span = self.shift_raw_span(method.span);
                            let keep_existing = proto_fields.get(&key_name).is_some_and(|&t| {
                                matches!(self.solver.arena.get(t), TypeData::Var(_))
                            });
                            if !keep_existing {
                                let (_, cell) =
                                    self.solver.arena.fresh_var(self.level, method_span);
                                proto_fields.insert(key_name, cell);
                            }
                        }
                    }
                },
                ClassElement::MethodDefinition(method) => {
                    let saved_mw = self.class_method_this_writes.take();
                    let fn_ty = self.infer_function_parts(
                        &method.value.params,
                        method.value.body.as_deref(),
                        method.value.r#async,
                    );
                    self.class_method_this_writes = saved_mw;
                    let method_span = self.shift_raw_span(method.span);
                    if let Some(key_name) = static_property_key(&method.key) {
                        match method.kind {
                            MethodDefinitionKind::Method | MethodDefinitionKind::Constructor => {
                                static_fields.insert(key_name, fn_ty);
                            }
                            MethodDefinitionKind::Get => {
                                let (getter_this, ret_ty) = match self.solver.arena.get(fn_ty) {
                                    TypeData::Func { this_ty, ret, .. } => (*this_ty, *ret),
                                    _ => (None, self.solver.arena.unknown()),
                                };
                                if let Some(gt) = getter_this {
                                    static_getter_this_tys.push((gt, method_span));
                                }
                                let cell_ty = match static_fields.get(&key_name).copied() {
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
                                static_fields.insert(key_name, cell_ty);
                            }
                            MethodDefinitionKind::Set => {
                                let keep_existing =
                                    static_fields.get(&key_name).is_some_and(|&t| {
                                        matches!(self.solver.arena.get(t), TypeData::Var(_))
                                    });
                                if !keep_existing {
                                    let (_, cell) =
                                        self.solver.arena.fresh_var(self.level, method_span);
                                    static_fields.insert(key_name, cell);
                                }
                            }
                        }
                    }
                }
                ClassElement::StaticBlock(block) => {
                    let saved_mw = self.class_method_this_writes.take();
                    let prev_narrowed_this = std::mem::take(&mut self.narrowed_this_props);
                    let proto_placeholder = self.solver.arena.object(BTreeMap::new(), true);
                    let mut static_this_fields = BTreeMap::new();
                    static_this_fields.insert("prototype".to_string(), proto_placeholder);
                    let static_this_obj = self.solver.arena.object(static_this_fields, true);
                    self.this_stack.push(static_this_obj);
                    let prev_terminated = self.terminated;
                    self.terminated = false;
                    self.infer_statements(&block.body);
                    self.terminated = prev_terminated;
                    self.this_stack.pop();
                    self.narrowed_this_props = prev_narrowed_this;
                    self.class_method_this_writes = saved_mw;
                }
                _ => {}
            }
        }
        let method_this_writes =
            std::mem::replace(&mut self.class_method_this_writes, prev_method_this_writes)
                .unwrap_or_default();

        // Infer constructor body (if present) collecting `this.prop = ...` and `super(...)`.
        let prev_ctor_fields = self.ctor_this_fields.replace(proto_fields.clone());
        let prev_ctor_open = std::mem::replace(&mut self.ctor_this_open, false);
        let prev_super_ctor = std::mem::replace(
            &mut self.super_ctor_scheme,
            parent_meta.as_ref().map(|m| m.ctor_scheme),
        );

        let (ctor_params, ctor_rest) = if let Some(ctor) = ctor_method {
            let (params, rest) = self.bind_parameters(&ctor.value.params);
            let ctor_span = self.shift_raw_span(ctor.span);
            let (_, this_var) = self.solver.arena.fresh_var(self.level, ctor_span);
            self.this_stack.push(this_var);
            let prev_narrowed_this = std::mem::take(&mut self.narrowed_this_props);
            let prev_terminated = self.terminated;
            self.terminated = false;
            if let Some(body) = ctor.value.body.as_deref() {
                self.infer_statements(&body.statements);
            }
            self.terminated = prev_terminated;
            self.narrowed_this_props = prev_narrowed_this;
            self.this_stack.pop();
            (params, rest)
        } else if let Some(parent) = &parent_meta {
            // Default subclass constructor forwards to parent constructor.
            let parent_inst = self.solver.instantiate(parent.ctor_scheme, self.level);
            if let TypeData::Func {
                params, rest, ret, ..
            } = self.solver.arena.get(parent_inst).clone()
            {
                if let TypeData::Object { fields, .. } = self.solver.arena.get(ret).clone()
                    && let Some(ctor_fields) = self.ctor_this_fields.as_mut()
                {
                    for (k, v) in fields {
                        ctor_fields.entry(k).or_insert(v);
                    }
                }
                (params, rest)
            } else {
                (Vec::new(), None)
            }
        } else {
            (Vec::new(), None)
        };

        let mut instance_fields = self.ctor_this_fields.take().unwrap_or_default();
        let ctor_opened = std::mem::replace(&mut self.ctor_this_open, prev_ctor_open);
        self.ctor_this_fields = prev_ctor_fields;
        self.super_ctor_scheme = prev_super_ctor;

        // Propagate `this.prop = val` writes from non-static class methods back into the
        // class's instance field cells so post-init callbacks initialized to `null` in
        // `constructor` observe values written by lifecycle methods (e.g. `updateBefore`).
        for (prop_name, writes) in method_this_writes {
            let cell_ty = match instance_fields.get(&prop_name).copied() {
                Some(existing) if matches!(self.solver.arena.get(existing), TypeData::Var(_)) => {
                    existing
                }
                Some(_) => continue,
                None => {
                    let first_span = writes.first().map(|&(_, s)| s).unwrap_or_default();
                    let (_, cell) = self.solver.arena.fresh_var(self.level, first_span);
                    instance_fields.insert(prop_name, cell);
                    cell
                }
            };
            for (val_ty, wspan) in writes {
                self.solver.constrain(val_ty, cell_ty, wspan);
            }
        }

        // If this class extends an unresolved/external superclass, inherits from an open
        // superclass, or dynamically attaches properties to `this` (`Object.defineProperty`,
        // `Object.defineProperties`, `Object.assign`, or widened `super()`), keep instances open
        // so inherited/dynamic properties never falsely flow `undefined`.
        let instance_open = ctor_opened
            || (class.heritage.is_some() && parent_meta.is_none())
            || parent_meta.as_ref().is_some_and(|m| m.open);

        let instance_ty =
            self.solver
                .arena
                .class_instance_open(instance_fields.clone(), class_id, instance_open);
        for (getter_this, gspan) in getter_this_tys {
            self.solver.constrain(instance_ty, getter_this, gspan);
        }
        let ctor_fn = self
            .solver
            .arena
            .func_full(None, ctor_params, ctor_rest, instance_ty);
        let class_val = if static_fields.is_empty() {
            ctor_fn
        } else {
            let static_obj = self.solver.arena.object(static_fields, true);
            for (getter_this, gspan) in static_getter_this_tys {
                self.solver.constrain(static_obj, getter_this, gspan);
            }
            self.solver.arena.inter(vec![ctor_fn, static_obj])
        };
        self.level = outer_level;

        let ctor_scheme = TypeScheme {
            level: outer_level,
            body: ctor_fn,
        };
        let class_scheme = TypeScheme {
            level: outer_level,
            body: class_val,
        };
        self.solver.set_class_ctor(class_id, ctor_scheme);
        self.class_meta.insert(
            class_id,
            ClassMeta {
                ctor_scheme,
                proto_fields,
                open: instance_open,
            },
        );

        if let Some(id) = &class.id
            && let Some(sym_id) = id.symbol_id.get()
        {
            self.record_symbol(sym_id, BindingEntry::Poly(class_scheme));
            if self.scoping.symbol_scope_id(sym_id) == self.scoping.root_scope_id() {
                self.user_classes
                    .insert(id.name.as_str().to_string(), class_id);
            }
            self.hover_types
                .push((self.shift_raw_span(id.span), class_val, Polarity::Positive));
        }

        class_val
    }

    fn is_scope_inside_nested_function(
        &self,
        mut cur: oxc_semantic::ScopeId,
        decl_scope: oxc_semantic::ScopeId,
    ) -> bool {
        while cur != decl_scope {
            let flags = self.scoping.scope_flags(cur);
            if flags.is_function() || flags.is_class_static_block() {
                return true;
            }
            let Some(parent) = self.scoping.scope_parent_id(cur) else {
                break;
            };
            cur = parent;
        }
        false
    }

    fn resolve_super_class_id(&self, super_class: Option<&Expression<'_>>) -> Option<ClassId> {
        let Expression::Identifier(ident) = super_class? else {
            return None;
        };
        if let Some(sym_id) = self.scoping.get_reference(ident.reference_id()).symbol_id()
            && let Some(&cid) = self.class_ids.get(&sym_id)
        {
            return Some(cid);
        }
        if self.read_globals {
            return self.global_classes.get(ident.name.as_str()).copied();
        }
        None
    }

    fn infer_variable_declaration(&mut self, decl: &'a VariableDeclaration<'a>) {
        self.infer_variable_declaration_with_jsdoc(decl, None);
    }

    fn infer_variable_declaration_with_jsdoc(
        &mut self,
        decl: &'a VariableDeclaration<'a>,
        export_jsdoc_start: Option<u32>,
    ) {
        let stmt_jsdoc = self
            .jsdoc
            .block_at(decl.span.start)
            .or_else(|| export_jsdoc_start.and_then(|s| self.jsdoc.block_at(s)));
        for declarator in &decl.declarations {
            let decl_jsdoc = self.jsdoc.block_at(declarator.span.start).or(stmt_jsdoc);
            // Preserve polymorphism directly when binding from CommonJS `require("...")`.
            if let Some(init) = &declarator.init
                && self.try_bind_cjs_require(&declarator.id, init)
            {
                continue;
            }

            // Value Restriction (Wright, 1995): only generalize function values and combinator
            // call results into polymorphic schemes; keep mutable objects/arrays monomorphic
            // so strong/weak updates target the shared allocation cell.
            let should_generalize = matches!(
                declarator.init.as_ref(),
                Some(
                    oxc_ast::ast::Expression::ArrowFunctionExpression(_)
                        | oxc_ast::ast::Expression::FunctionExpression(_)
                        | oxc_ast::ast::Expression::CallExpression(_)
                )
            );
            let outer_level = self.level;
            if should_generalize {
                self.level += 1;
            }
            let is_alias = matches!(
                declarator.init.as_ref(),
                Some(oxc_ast::ast::Expression::Identifier(_))
            );
            let is_writable_decl = matches!(
                decl.kind,
                VariableDeclarationKind::Let | VariableDeclarationKind::Var
            );
            let mut allocated_cell: Option<TypeId> = None;
            if is_writable_decl
                && let BindingPattern::BindingIdentifier(ident) = &declarator.id
                && let Some(sym_id) = ident.symbol_id.get()
            {
                let decl_scope = self.scoping.symbol_scope_id(sym_id);
                let mut has_write = false;
                let mut has_nested_write = false;
                for r in self.scoping.get_resolved_references(sym_id) {
                    if r.is_write() {
                        has_write = true;
                        if self.is_scope_inside_nested_function(r.scope_id(), decl_scope) {
                            has_nested_write = true;
                        }
                    }
                }
                if has_write {
                    let span = self.shift_raw_span(declarator.span);
                    let (cell_var, cell_ty) = self.solver.arena.fresh_var(outer_level, span);
                    self.mutable_cells.insert(sym_id, (cell_var, cell_ty));
                    if has_nested_write {
                        self.closure_written_symbols.insert(sym_id);
                    }
                    allocated_cell = Some(cell_ty);
                }
            }

            let mut init_ty = match &declarator.init {
                Some(oxc_ast::ast::Expression::ArrowFunctionExpression(arrow))
                    if decl_jsdoc.is_some() =>
                {
                    let ty = self.infer_arrow_function_with_jsdoc(arrow, decl_jsdoc);
                    self.hover_types.push((
                        self.shift_raw_span(arrow.span),
                        ty,
                        Polarity::Positive,
                    ));
                    ty
                }
                Some(oxc_ast::ast::Expression::FunctionExpression(func))
                    if decl_jsdoc.is_some() =>
                {
                    let ty = self.infer_function_expr_with_jsdoc(func, decl_jsdoc);
                    self.hover_types
                        .push((self.shift_raw_span(func.span), ty, Polarity::Positive));
                    ty
                }
                Some(expr) => {
                    // Assigning an existing object/array binding into a new variable aliases it.
                    self.mark_expr_escaped(expr);
                    self.infer_expression(expr)
                }
                None => {
                    // Late-initialized `let x;` that is assigned later (e.g. inside `init()`):
                    // use the mutable cell var so closures capturing `x` receive the assigned
                    // value instead of falsely assuming `x` is permanently `undefined`.
                    allocated_cell.unwrap_or_else(|| self.solver.arena.undefined())
                }
            };
            self.level = outer_level;

            // Dynamic-first JSDoc `@type {T}` boundary hint: refine opaque/dynamic/null/empty
            // boundaries (e.g. `JSON.parse(raw)`, `let el = null`, `document.getElementById("c")`)
            // without ever overriding concrete inferred values or emitting false errors.
            if let Some(block) = decl_jsdoc
                && let Some(ty_str) = block.type_tag.as_deref()
                && self.is_refinable_boundary(init_ty)
                && let Some(hint_ty) = self.resolve_jsdoc_type(ty_str)
            {
                init_ty = hint_ty;
            }

            self.bind_pattern(&declarator.id, init_ty, false, outer_level);
            if decl.kind == VariableDeclarationKind::Const
                && let BindingPattern::BindingIdentifier(ident) = &declarator.id
                && let Some(sym_id) = ident.symbol_id.get()
                && let Some(init) = &declarator.init
            {
                match unwrap_parens(init) {
                    Expression::UnaryExpression(u)
                        if u.operator == oxc_ast::ast::UnaryOperator::Typeof =>
                    {
                        if let Some((base_sym, path)) = extract_expr_path(&u.argument, self.scoping)
                        {
                            self.typeof_aliases.insert(sym_id, (base_sym, path));
                        }
                    }
                    Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
                        oxc_ast::ast::ArrowFunctionBody::FunctionBody(body) => {
                            self.try_record_function_body_predicate(
                                sym_id,
                                &arrow.params,
                                Some(body.as_ref()),
                            );
                        }
                        other => {
                            if let Some(expr) = other.as_expression()
                                && let Some(pred) = extract_function_predicate(
                                    &arrow.params,
                                    expr,
                                    &self.guard_ctx(),
                                )
                            {
                                self.fn_predicates.insert(sym_id, pred);
                            }
                        }
                    },
                    Expression::FunctionExpression(f) => {
                        self.try_record_function_body_predicate(
                            sym_id,
                            &f.params,
                            f.body.as_deref(),
                        );
                    }
                    _ => {}
                }
            }
            if is_alias
                && let oxc_ast::ast::BindingPattern::BindingIdentifier(ident) = &declarator.id
                && let Some(sym_id) = ident.symbol_id.get()
            {
                self.escaped_symbols.insert(sym_id);
            }
        }
    }

    fn try_bind_cjs_require(
        &mut self,
        pattern: &'a BindingPattern<'a>,
        init: &'a Expression<'a>,
    ) -> bool {
        let Some(spec) = static_require_specifier(init, self.scoping) else {
            return false;
        };
        let Some(&summary) = self.module_imports.get(&spec) else {
            return false;
        };

        match pattern {
            BindingPattern::BindingIdentifier(ident) => {
                let mut map = GraftMap::new();
                let (entry, cls) = self.graft_cjs_module_entry(summary, &mut map);
                self.solver.finish_graft(&summary.solver, &mut map, true);
                if let Some(sym_id) = ident.symbol_id.get() {
                    self.record_symbol(sym_id, entry);
                    if let Some(cid) = cls {
                        self.class_ids.insert(sym_id, cid);
                    }
                    let local_span = self.shift_raw_span(ident.span);
                    self.import_links.push(ImportLink {
                        local_span,
                        specifier: spec.clone(),
                        imported_name: Some("default".to_string()),
                    });
                    let hover_ty = match entry {
                        BindingEntry::Mono(t) => t,
                        BindingEntry::Poly(s) => s.body,
                    };
                    self.hover_types
                        .push((local_span, hover_ty, Polarity::Positive));
                }
                true
            }
            BindingPattern::ObjectPattern(obj_pat) => {
                if obj_pat.rest.is_some()
                    || !obj_pat.properties.iter().all(|p| {
                        static_property_key(&p.key).is_some()
                            && matches!(p.value, BindingPattern::BindingIdentifier(_))
                    })
                {
                    return false;
                }
                let mut map = GraftMap::new();
                for prop in &obj_pat.properties {
                    let Some(key_name) = static_property_key(&prop.key) else {
                        continue;
                    };
                    let BindingPattern::BindingIdentifier(local) = &prop.value else {
                        continue;
                    };
                    let exported = summary
                        .cjs_named
                        .get(&key_name)
                        .or_else(|| summary.named.get(&key_name))
                        .copied();
                    let entry = match exported {
                        Some(e) => graft_binding_entry(self.solver, &summary.solver, e, &mut map),
                        None => BindingEntry::Mono(self.solver.arena.undefined()),
                    };
                    let cls = summary
                        .classes
                        .get(&key_name)
                        .map(|&cid| self.graft_summary_class(summary, cid, &mut map));
                    if let Some(sym_id) = local.symbol_id.get() {
                        self.record_symbol(sym_id, entry);
                        if let Some(cid) = cls {
                            self.class_ids.insert(sym_id, cid);
                        }
                        let local_span = self.shift_raw_span(local.span);
                        self.import_links.push(ImportLink {
                            local_span,
                            specifier: spec.clone(),
                            imported_name: Some(key_name.clone()),
                        });
                        let hover_ty = match entry {
                            BindingEntry::Mono(t) => t,
                            BindingEntry::Poly(s) => s.body,
                        };
                        self.hover_types
                            .push((local_span, hover_ty, Polarity::Positive));
                    }
                }
                self.solver.finish_graft(&summary.solver, &mut map, true);
                true
            }
            _ => false,
        }
    }

    fn infer_import_declaration(&mut self, import: &'a ImportDeclaration<'a>) {
        let Some(specifiers) = &import.specifiers else {
            return;
        };
        let spec_str = import.source.value.as_str().unwrap_or("");

        // Always record import links so go-to-definition can jump across modules.
        for spec in specifiers {
            match spec {
                ImportDeclarationSpecifier::ImportSpecifier(s) => {
                    if let Some(imported_name) = module_export_name_str(&s.imported) {
                        self.import_links.push(ImportLink {
                            local_span: self.shift_raw_span(s.local.span),
                            specifier: spec_str.to_string(),
                            imported_name: Some(imported_name),
                        });
                    }
                }
                ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                    self.import_links.push(ImportLink {
                        local_span: self.shift_raw_span(s.local.span),
                        specifier: spec_str.to_string(),
                        imported_name: Some("default".to_string()),
                    });
                }
                ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => {
                    self.import_links.push(ImportLink {
                        local_span: self.shift_raw_span(s.local.span),
                        specifier: spec_str.to_string(),
                        imported_name: None,
                    });
                }
            }
        }

        let summary_opt = self.module_imports.get(spec_str).copied();

        let Some(summary) = summary_opt else {
            // Unresolved external module (e.g. unmodeled npm package) -> explicit `Dynamic`.
            let dyn_ty = self.solver.arena.dynamic();
            for spec in specifiers {
                let local = match spec {
                    ImportDeclarationSpecifier::ImportSpecifier(s) => &s.local,
                    ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => &s.local,
                    ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => &s.local,
                };
                if let Some(sym_id) = local.symbol_id.get() {
                    self.record_symbol(sym_id, BindingEntry::Mono(dyn_ty));
                }
            }
            return;
        };

        let mut map = GraftMap::new();
        for spec in specifiers {
            match spec {
                ImportDeclarationSpecifier::ImportSpecifier(s) => {
                    let Some(imported_name) = module_export_name_str(&s.imported) else {
                        continue;
                    };
                    let src_entry = if imported_name == "default" {
                        summary.default
                    } else {
                        summary
                            .named
                            .get(&imported_name)
                            .or_else(|| summary.cjs_named.get(&imported_name))
                            .copied()
                    };
                    let entry = match src_entry {
                        Some(e) => graft_binding_entry(self.solver, &summary.solver, e, &mut map),
                        None => BindingEntry::Mono(self.solver.arena.undefined()),
                    };
                    let cls = if imported_name == "default" {
                        summary
                            .default_class
                            .map(|cid| self.graft_summary_class(summary, cid, &mut map))
                    } else {
                        summary
                            .classes
                            .get(&imported_name)
                            .map(|&cid| self.graft_summary_class(summary, cid, &mut map))
                    };
                    if let Some(sym_id) = s.local.symbol_id.get() {
                        self.record_symbol(sym_id, entry);
                        if let Some(cid) = cls {
                            self.class_ids.insert(sym_id, cid);
                        }
                        if let Some((pidx, g)) = summary.exported_predicates.get(&imported_name) {
                            let mapped_g = self.solver.graft_guard(&summary.solver, g, &mut map);
                            self.fn_predicates.insert(sym_id, (*pidx, mapped_g));
                        }
                        let hover_ty = match entry {
                            BindingEntry::Mono(t) => t,
                            BindingEntry::Poly(sc) => sc.body,
                        };
                        self.hover_types.push((
                            self.shift_raw_span(s.local.span),
                            hover_ty,
                            Polarity::Positive,
                        ));
                    }
                }
                ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                    let (entry, cls) = self.graft_cjs_module_entry(summary, &mut map);
                    if let Some(sym_id) = s.local.symbol_id.get() {
                        self.record_symbol(sym_id, entry);
                        if let Some(cid) = cls {
                            self.class_ids.insert(sym_id, cid);
                        }
                        if let Some((pidx, g)) = summary.exported_predicates.get("default") {
                            let mapped_g = self.solver.graft_guard(&summary.solver, g, &mut map);
                            self.fn_predicates.insert(sym_id, (*pidx, mapped_g));
                        }
                        let hover_ty = match entry {
                            BindingEntry::Mono(t) => t,
                            BindingEntry::Poly(sc) => sc.body,
                        };
                        self.hover_types.push((
                            self.shift_raw_span(s.local.span),
                            hover_ty,
                            Polarity::Positive,
                        ));
                    }
                }
                ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => {
                    let mut fields = BTreeMap::new();
                    let mut has_poly = false;
                    for (k, &v) in &summary.named {
                        let grafted =
                            graft_binding_entry(self.solver, &summary.solver, v, &mut map);
                        match grafted {
                            BindingEntry::Mono(t) => {
                                fields.insert(k.clone(), t);
                            }
                            BindingEntry::Poly(sc) => {
                                has_poly = true;
                                fields.insert(k.clone(), sc.body);
                            }
                        }
                    }
                    if let Some(def) = summary.default {
                        let grafted =
                            graft_binding_entry(self.solver, &summary.solver, def, &mut map);
                        match grafted {
                            BindingEntry::Mono(t) => {
                                fields.insert("default".to_string(), t);
                            }
                            BindingEntry::Poly(sc) => {
                                has_poly = true;
                                fields.insert("default".to_string(), sc.body);
                            }
                        }
                    }
                    let ns_obj = self.solver.arena.object(fields, false);
                    let entry = if has_poly {
                        BindingEntry::Poly(TypeScheme {
                            level: 0,
                            body: ns_obj,
                        })
                    } else {
                        BindingEntry::Mono(ns_obj)
                    };
                    if let Some(sym_id) = s.local.symbol_id.get() {
                        self.record_symbol(sym_id, entry);
                        self.hover_types.push((
                            self.shift_raw_span(s.local.span),
                            ns_obj,
                            Polarity::Positive,
                        ));
                    }
                }
            }
        }
        self.solver.finish_graft(&summary.solver, &mut map, true);
    }

    fn record_declaration_exports(&mut self, decl: &'a Declaration<'a>) {
        match decl {
            Declaration::VariableDeclaration(v) => {
                for declarator in &v.declarations {
                    self.collect_exported_pattern_bindings(&declarator.id);
                }
            }
            Declaration::FunctionDeclaration(f) => {
                if let Some(id) = &f.id
                    && let Some(sym_id) = id.symbol_id.get()
                    && let Some(&entry) = self
                        .symbols
                        .get(&sym_id)
                        .or_else(|| self.hoisted_schemes.get(&sym_id))
                {
                    let name = id.name.as_str().to_string();
                    self.exported_named.insert(name.clone(), entry);
                    self.export_spans.insert(name, self.shift_raw_span(id.span));
                }
            }
            Declaration::ClassDeclaration(c) => {
                if let Some(id) = &c.id
                    && let Some(sym_id) = id.symbol_id.get()
                {
                    let name = id.name.as_str().to_string();
                    if let Some(&entry) = self.symbols.get(&sym_id) {
                        self.exported_named.insert(name.clone(), entry);
                    }
                    if let Some(&cid) = self.class_ids.get(&sym_id) {
                        self.exported_classes.insert(name.clone(), cid);
                    }
                    self.export_spans.insert(name, self.shift_raw_span(id.span));
                }
            }
            _ => {}
        }
    }

    fn collect_exported_pattern_bindings(&mut self, pat: &BindingPattern<'_>) {
        match pat {
            BindingPattern::BindingIdentifier(ident) => {
                if let Some(sym_id) = ident.symbol_id.get()
                    && let Some(&entry) = self.symbols.get(&sym_id)
                {
                    let name = ident.name.as_str().to_string();
                    self.exported_named.insert(name.clone(), entry);
                    if let Some(&cid) = self.class_ids.get(&sym_id) {
                        self.exported_classes.insert(name.clone(), cid);
                    }
                    if let Some(pred) = self.fn_predicates.get(&sym_id).cloned() {
                        self.exported_predicates.insert(name.clone(), pred);
                    }
                    self.export_spans
                        .insert(name, self.shift_raw_span(ident.span));
                }
            }
            BindingPattern::ObjectPattern(obj) => {
                for p in &obj.properties {
                    self.collect_exported_pattern_bindings(&p.value);
                }
                if let Some(rest) = &obj.rest {
                    self.collect_exported_pattern_bindings(&rest.argument);
                }
            }
            BindingPattern::ArrayPattern(arr) => {
                for elem in &arr.elements {
                    if let Some(pat) = elem.as_binding_pattern() {
                        self.collect_exported_pattern_bindings(pat);
                    }
                }
                if let Some(rest) = &arr.rest {
                    self.collect_exported_pattern_bindings(&rest.argument);
                }
            }
            BindingPattern::AssignmentPattern(assign) => {
                self.collect_exported_pattern_bindings(&assign.left);
            }
        }
    }

    fn infer_export_named_declaration(&mut self, export: &'a ExportNamedDeclaration<'a>) {
        for spec in &export.specifiers {
            let Some(exported_name) = module_export_name_str(&spec.exported) else {
                continue;
            };
            let sym_id_opt = match &spec.local {
                oxc_ast::ast::ModuleExportName::IdentifierReference(ident) => {
                    self.scoping.get_reference(ident.reference_id()).symbol_id()
                }
                _ => None,
            };
            if let Some(sym_id) = sym_id_opt {
                if let Some(&(func, _)) = self.pending_functions.get(&sym_id) {
                    self.infer_hoisted_function_decl(func);
                }
                if let Some(&entry) = self
                    .symbols
                    .get(&sym_id)
                    .or_else(|| self.hoisted_schemes.get(&sym_id))
                {
                    self.exported_named.insert(exported_name.clone(), entry);
                    let decl_span = self.shift_raw_span(self.scoping.symbol_span(sym_id));
                    self.export_spans.insert(exported_name.clone(), decl_span);
                }
                if let Some(&cid) = self.class_ids.get(&sym_id) {
                    self.exported_classes.insert(exported_name, cid);
                }
            } else if let Some(local_name) = module_export_name_str(&spec.local)
                && let Some(&entry) = self.user_globals.get(&local_name)
            {
                self.exported_named.insert(exported_name, entry);
            }
        }
    }

    fn infer_export_from_declaration(&mut self, export: &'a ExportFromDeclaration<'a>) {
        let Some(spec_str) = export.source.value.as_str() else {
            return;
        };
        let Some(&summary) = self.module_imports.get(spec_str) else {
            return;
        };
        let mut map = GraftMap::new();
        for spec in &export.specifiers {
            let Some(local_name) = module_export_name_str(&spec.local) else {
                continue;
            };
            let Some(exported_name) = module_export_name_str(&spec.exported) else {
                continue;
            };
            let src_entry = if local_name == "default" {
                summary.default
            } else {
                summary
                    .named
                    .get(&local_name)
                    .or_else(|| summary.cjs_named.get(&local_name))
                    .copied()
            };
            if let Some(e) = src_entry {
                let grafted = graft_binding_entry(self.solver, &summary.solver, e, &mut map);
                self.exported_named.insert(exported_name.clone(), grafted);
            }
            if let Some(&cid) = summary.classes.get(&local_name) {
                let mapped = self.graft_summary_class(summary, cid, &mut map);
                self.exported_classes.insert(exported_name, mapped);
            }
        }
        self.solver.finish_graft(&summary.solver, &mut map, true);
    }

    fn infer_export_all_declaration(&mut self, export: &'a ExportAllDeclaration<'a>) {
        let Some(spec_str) = export.source.value.as_str() else {
            return;
        };
        let Some(&summary) = self.module_imports.get(spec_str) else {
            return;
        };
        let mut map = GraftMap::new();
        if let Some(ns_name) = export.exported.as_ref().and_then(module_export_name_str) {
            let mut fields = BTreeMap::new();
            let mut has_poly = false;
            for (k, &v) in &summary.named {
                let grafted = graft_binding_entry(self.solver, &summary.solver, v, &mut map);
                match grafted {
                    BindingEntry::Mono(t) => {
                        fields.insert(k.clone(), t);
                    }
                    BindingEntry::Poly(sc) => {
                        has_poly = true;
                        fields.insert(k.clone(), sc.body);
                    }
                }
            }
            let ns_obj = self.solver.arena.object(fields, false);
            let entry = if has_poly {
                BindingEntry::Poly(TypeScheme {
                    level: 0,
                    body: ns_obj,
                })
            } else {
                BindingEntry::Mono(ns_obj)
            };
            self.exported_named.insert(ns_name, entry);
        } else {
            for (k, &v) in &summary.named {
                let grafted = graft_binding_entry(self.solver, &summary.solver, v, &mut map);
                self.exported_named.insert(k.clone(), grafted);
            }
            for (k, &cid) in &summary.classes {
                let mapped = self.graft_summary_class(summary, cid, &mut map);
                self.exported_classes.insert(k.clone(), mapped);
            }
        }
        self.solver.finish_graft(&summary.solver, &mut map, true);
    }

    fn infer_export_default_declaration(&mut self, export: &'a ExportDefaultDeclaration<'a>) {
        let default_span = match &export.declaration {
            ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                f.id.as_ref()
                    .map(|id| self.shift_raw_span(id.span))
                    .unwrap_or_else(|| self.shift_raw_span(f.span))
            }
            ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                c.id.as_ref()
                    .map(|id| self.shift_raw_span(id.span))
                    .unwrap_or_else(|| self.shift_raw_span(c.span))
            }
            _ => self.shift_raw_span(export.span),
        };
        self.export_spans
            .insert("default".to_string(), default_span);

        match &export.declaration {
            ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                let outer_level = self.level;
                self.level += 1;
                let fn_ty = self.infer_function_parts(&f.params, f.body.as_deref(), f.r#async);
                self.level = outer_level;
                let entry = BindingEntry::Poly(TypeScheme {
                    level: outer_level,
                    body: fn_ty,
                });
                if let Some(id) = &f.id
                    && let Some(sym_id) = id.symbol_id.get()
                {
                    self.record_symbol(sym_id, entry);
                }
                self.exported_default = Some(entry);
            }
            ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                let ctor_fn = self.infer_class(c.as_ref());
                let entry = BindingEntry::Poly(TypeScheme {
                    level: self.level,
                    body: ctor_fn,
                });
                self.exported_default = Some(entry);
                if let Some(id) = &c.id
                    && let Some(sym_id) = id.symbol_id.get()
                    && let Some(&cid) = self.class_ids.get(&sym_id)
                {
                    self.default_class = Some(cid);
                }
            }
            _ => {
                if let Some(expr) = export.declaration.as_expression() {
                    let (entry, cls) = self.infer_export_value_entry(expr);
                    self.exported_default = Some(entry);
                    if let Some(cid) = cls {
                        self.default_class = Some(cid);
                    }
                }
            }
        }
    }

    /// Infer an exported expression while preserving polymorphism for functions, arrows,
    /// and identifier references to polymorphic functions or classes.
    pub(super) fn infer_export_value_entry(
        &mut self,
        expr: &'a Expression<'a>,
    ) -> (BindingEntry, Option<ClassId>) {
        match expr {
            Expression::Identifier(ident) => {
                if let Some(sym_id) = self.scoping.get_reference(ident.reference_id()).symbol_id() {
                    if let Some(&(func, _)) = self.pending_functions.get(&sym_id) {
                        self.infer_hoisted_function_decl(func);
                    }
                    let cls = self.class_ids.get(&sym_id).copied();
                    if let Some(&entry) = self
                        .symbols
                        .get(&sym_id)
                        .or_else(|| self.hoisted_schemes.get(&sym_id))
                    {
                        return (entry, cls);
                    }
                }
                (BindingEntry::Mono(self.infer_expression(expr)), None)
            }
            Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_) => {
                let outer_level = self.level;
                self.level += 1;
                let fn_ty = self.infer_expression(expr);
                self.level = outer_level;
                (
                    BindingEntry::Poly(TypeScheme {
                        level: outer_level,
                        body: fn_ty,
                    }),
                    None,
                )
            }
            _ => (BindingEntry::Mono(self.infer_expression(expr)), None),
        }
    }
}

pub(super) fn static_require_specifier(
    expr: &Expression<'_>,
    scoping: &oxc_semantic::Scoping,
) -> Option<String> {
    let Expression::CallExpression(call) = expr else {
        return None;
    };
    let Expression::Identifier(ident) = &call.callee else {
        return None;
    };
    if ident.name.as_str() != "require" {
        return None;
    }
    // Only treat `require` as CommonJS if it isn't shadowed by a local binding.
    if scoping
        .get_reference(ident.reference_id())
        .symbol_id()
        .is_some()
    {
        return None;
    }
    let arg = call.arguments.first()?.as_expression()?;
    let Expression::StringLiteral(lit) = arg else {
        return None;
    };
    lit.value.as_str().map(str::to_string)
}
