//! Statement inference, demand-driven hoisting, branching, SSA phi merges, and loops.

use std::collections::HashMap;

use jscheck_types::{ClassId, Polarity, Span, TypeData, TypeId, TypeScheme};
use oxc_ast::ast::{
    AssignmentTarget, Class, ClassElement, Declaration, DoWhileStatement, Expression,
    ForInStatement, ForOfStatement, ForStatement, ForStatementInit, ForStatementLeft, Function,
    IfStatement, MethodDefinitionKind, Statement, SwitchStatement, TryStatement,
    VariableDeclaration, WhileStatement,
};
use oxc_semantic::SymbolId;

use crate::narrow::{NarrowFact, extract_facts, narrow_type};

use super::{BindingEntry, ClassMeta, InferCtx, static_property_key};

impl<'a, 'e> InferCtx<'a, 'e> {
    pub(super) fn infer_statements(&mut self, stmts: &'a [Statement<'a>]) {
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
        let fn_ty = self.infer_function_parts(&func.params, func.body.as_deref(), func.r#async);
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
        self.apply_narrow_facts(&then_facts, span);
        self.infer_statement(&if_stmt.consequent);
        let then_symbols = std::mem::replace(&mut self.symbols, base_symbols);
        let then_terminated = self.terminated;

        // Alternate branch with negative narrowing facts.
        self.terminated = false;
        self.apply_narrow_facts(&else_facts, span);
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

        // Pass 1: run loop body once from entry state.
        self.terminated = false;
        self.apply_narrow_facts(body_facts, span);
        run_body(self);
        let pass1_symbols = std::mem::take(&mut self.symbols);

        // Widen loop-carried bindings by merging entry and pass-1 end states.
        let widened = self.merge_env_list(vec![entry_symbols.clone(), pass1_symbols], span);

        // Pass 2: if any binding changed, re-run body on widened state so loop-internal
        // reads observe loop-carried types cleanly.
        let final_symbols = if widened != entry_symbols {
            self.symbols = widened.clone();
            self.terminated = false;
            self.apply_narrow_facts(body_facts, span);
            run_body(self);
            let pass2_symbols = std::mem::take(&mut self.symbols);
            self.merge_env_list(vec![widened, pass2_symbols], span)
        } else {
            widened
        };

        self.symbols = final_symbols;
        self.terminated = false;
        self.apply_narrow_facts(exit_facts, span);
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

    fn infer_declaration(&mut self, decl: &'a Declaration<'a>) {
        match decl {
            Declaration::VariableDeclaration(var_decl) => self.infer_variable_declaration(var_decl),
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
                ClassElement::MethodDefinition(method) if !method.r#static => match method.kind {
                    MethodDefinitionKind::Constructor => {
                        ctor_method = Some(method.as_ref());
                    }
                    MethodDefinitionKind::Method
                    | MethodDefinitionKind::Get
                    | MethodDefinitionKind::Set => {
                        if let Some(key_name) = static_property_key(&method.key) {
                            let fn_ty = self.infer_function_parts(
                                &method.value.params,
                                method.value.body.as_deref(),
                                method.value.r#async,
                            );
                            proto_fields.insert(key_name, fn_ty);
                        }
                    }
                },
                _ => {}
            }
        }

        // Infer constructor body (if present) collecting `this.prop = ...` and `super(...)`.
        let prev_ctor_fields = self.ctor_this_fields.replace(proto_fields.clone());
        let prev_super_ctor = std::mem::replace(
            &mut self.super_ctor_scheme,
            parent_meta.as_ref().map(|m| m.ctor_scheme),
        );

        let (ctor_params, ctor_rest) = if let Some(ctor) = ctor_method {
            let (params, rest) = self.bind_parameters(&ctor.value.params);
            let ctor_span = self.shift_raw_span(ctor.span);
            let (_, this_var) = self.solver.arena.fresh_var(self.level, ctor_span);
            self.this_stack.push(this_var);
            let prev_terminated = self.terminated;
            self.terminated = false;
            if let Some(body) = ctor.value.body.as_deref() {
                self.infer_statements(&body.statements);
            }
            self.terminated = prev_terminated;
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

        let instance_fields = self.ctor_this_fields.take().unwrap_or_default();
        self.ctor_this_fields = prev_ctor_fields;
        self.super_ctor_scheme = prev_super_ctor;

        let instance_ty = self
            .solver
            .arena
            .class_instance(instance_fields.clone(), class_id);
        let ctor_fn = self
            .solver
            .arena
            .func_full(None, ctor_params, ctor_rest, instance_ty);
        self.level = outer_level;

        let ctor_scheme = TypeScheme {
            level: outer_level,
            body: ctor_fn,
        };
        self.class_meta.insert(
            class_id,
            ClassMeta {
                ctor_scheme,
                proto_fields,
            },
        );

        if let Some(id) = &class.id
            && let Some(sym_id) = id.symbol_id.get()
        {
            self.record_symbol(sym_id, BindingEntry::Poly(ctor_scheme));
            self.hover_types
                .push((self.shift_raw_span(id.span), ctor_fn, Polarity::Positive));
        }

        ctor_fn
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
        for declarator in &decl.declarations {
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
            let init_ty = match &declarator.init {
                Some(expr) => {
                    // Assigning an existing object/array binding into a new variable aliases it.
                    self.mark_expr_escaped(expr);
                    self.infer_expression(expr)
                }
                None => self.solver.arena.undefined(),
            };
            self.level = outer_level;

            self.bind_pattern(&declarator.id, init_ty, false, outer_level);
            if is_alias
                && let oxc_ast::ast::BindingPattern::BindingIdentifier(ident) = &declarator.id
                && let Some(sym_id) = ident.symbol_id.get()
            {
                self.escaped_symbols.insert(sym_id);
            }
        }
    }
}
