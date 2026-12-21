//! Pragmatic TypeScript `.d.ts` declaration ingestion into [`ModuleSummary`].
//!
//! Parses `.d.ts` files via `oxc_parser` (`SourceType::d_ts()`) and lowers the practical
//! declaration subset (primitives, interfaces, classes, generics, functions/overloads,
//! unions/intersections, namespaces, enums, and standard utility types) directly into our
//! Simple-sub `Solver` arena. Exotic type-level programming constructs (conditional types,
//! mapped types, `infer`) degrade gracefully to `Dynamic` so `jscheck` preserves Success Typing
//! and never emits false positives.
//!
//! # Attribution
//! - Declaration-file boundary typing into a dynamic type checker follows the **Libdef /
//!   Types-First** boundary model (Meta Flow) and Success Typing (Lindahl & Sagonas, PPDP 2006).
//!   See `docs/REFERENCES.md` (Section 5: Pragmatic `.d.ts` Boundary Lowering).

use std::collections::{BTreeMap, BTreeSet, HashMap};

use jscheck_types::{ClassId, Solver, Span, TypeData, TypeId, TypeScheme, VarId};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    BindingPattern, Class, ClassElement, Declaration, ExportDefaultDeclarationKind, Expression,
    FormalParameters, Function, MethodDefinitionKind, ModuleExportName, Program, PropertyKey,
    Statement, TSInterfaceDeclaration, TSLiteral, TSMethodSignatureKind, TSNamespaceDeclaration,
    TSNamespaceDeclarationBody, TSSignature, TSTupleElement, TSType, TSTypeAliasDeclaration,
    TSTypeName, TSTypeOperatorOperator, TSTypeParameterDeclaration, TSTypeQueryExprName,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType};

use crate::infer::{BindingEntry, ClassMeta};
use crate::jsdoc::JsdocIndex;
use crate::module::ModuleSummary;

/// Maximum recursive type-expansion depth before widening to `Dynamic` (AGENTS.md §1.2).
const MAX_TYPE_DEPTH: u32 = 16;

/// Returns `true` if `filename` is a TypeScript declaration file (`.d.ts`, `.d.mts`, `.d.cts`).
pub fn is_dts_filename(filename: &str) -> bool {
    let lower = filename.to_ascii_lowercase();
    lower.ends_with(".d.ts") || lower.ends_with(".d.mts") || lower.ends_with(".d.cts")
}

/// Parse and lower a standalone `.d.ts` source string into a compacted [`ModuleSummary`].
pub fn analyze_dts_source(source: &str, filename: &str) -> ModuleSummary {
    let empty = HashMap::new();
    analyze_dts_with_imports(source, filename, &empty)
}

/// Parse and lower a `.d.ts` source string with resolved dependency summaries into a
/// compacted [`ModuleSummary`].
pub fn analyze_dts_with_imports(
    source: &str,
    filename: &str,
    imports: &HashMap<String, &ModuleSummary>,
) -> ModuleSummary {
    let allocator = Allocator::default();
    let source_type = SourceType::d_ts();
    let parsed = Parser::new(&allocator, source, source_type).parse();
    let _ = filename;

    let mut lowerer = DtsLowerer::new(&parsed.program, imports);
    let mut summary = lowerer.lower_program();

    if !parsed.program.comments.is_empty() {
        let jsdoc = JsdocIndex::from_comments(source, &parsed.program.comments);
        if !jsdoc.is_empty() {
            let mut decl_docs: BTreeMap<Span, String> = BTreeMap::new();
            collect_dts_jsdocs(&parsed.program.body, &jsdoc, &mut decl_docs);
            for (name, &span) in &summary.export_spans {
                if let Some(doc) = decl_docs.get(&span) {
                    summary.export_docs.insert(name.clone(), doc.clone());
                }
            }
            for (name, &span) in &summary.global_spans {
                if let Some(doc) = decl_docs.get(&span) {
                    summary.global_docs.insert(name.clone(), doc.clone());
                }
            }
        }
    }

    summary
}

fn collect_dts_jsdocs(
    stmts: &[Statement<'_>],
    jsdoc: &JsdocIndex,
    out: &mut BTreeMap<Span, String>,
) {
    for stmt in stmts {
        let stmt_doc = jsdoc.markdown_at(stmt.span().start);
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id
                    && let Some(doc) = &stmt_doc
                {
                    out.entry(to_span(id.span)).or_insert_with(|| doc.clone());
                }
            }
            Statement::ClassDeclaration(c) => {
                if let Some(id) = &c.id
                    && let Some(doc) = &stmt_doc
                {
                    out.entry(to_span(id.span)).or_insert_with(|| doc.clone());
                }
            }
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    let doc = jsdoc.markdown_at(d.span.start).or_else(|| stmt_doc.clone());
                    if let Some(doc) = doc
                        && let BindingPattern::BindingIdentifier(id) = &d.id
                    {
                        out.entry(to_span(id.span)).or_insert(doc);
                    }
                }
            }
            Statement::TSNamespaceDeclaration(ns) => {
                if let Some(doc) = &stmt_doc {
                    out.entry(to_span(ns.id.span))
                        .or_insert_with(|| doc.clone());
                }
            }
            Statement::TSEnumDeclaration(en) => {
                if let Some(doc) = &stmt_doc {
                    out.entry(to_span(en.id.span))
                        .or_insert_with(|| doc.clone());
                }
            }
            Statement::TSGlobalDeclaration(g) => {
                collect_dts_jsdocs(&g.body.body, jsdoc, out);
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => {
                    let doc = stmt_doc.or_else(|| jsdoc.markdown_at(f.span.start));
                    if let Some(id) = &f.id
                        && let Some(doc) = doc
                    {
                        out.entry(to_span(id.span)).or_insert(doc);
                    }
                }
                Declaration::ClassDeclaration(c) => {
                    let doc = stmt_doc.or_else(|| jsdoc.markdown_at(c.span.start));
                    if let Some(id) = &c.id
                        && let Some(doc) = doc
                    {
                        out.entry(to_span(id.span)).or_insert(doc);
                    }
                }
                Declaration::VariableDeclaration(v) => {
                    let v_doc = stmt_doc.or_else(|| jsdoc.markdown_at(v.span.start));
                    for d in &v.declarations {
                        let doc = jsdoc.markdown_at(d.span.start).or_else(|| v_doc.clone());
                        if let Some(doc) = doc
                            && let BindingPattern::BindingIdentifier(id) = &d.id
                        {
                            out.entry(to_span(id.span)).or_insert(doc);
                        }
                    }
                }
                Declaration::TSNamespaceDeclaration(ns) => {
                    let doc = stmt_doc.or_else(|| jsdoc.markdown_at(ns.span.start));
                    if let Some(doc) = doc {
                        out.entry(to_span(ns.id.span)).or_insert(doc);
                    }
                }
                Declaration::TSEnumDeclaration(en) => {
                    let doc = stmt_doc.or_else(|| jsdoc.markdown_at(en.span.start));
                    if let Some(doc) = doc {
                        out.entry(to_span(en.id.span)).or_insert(doc);
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
}

/// Parse and lower a single TypeScript type expression string (e.g. from a JSDoc `{T}` tag)
/// into `solver`, resolving known type aliases and nominal classes from the host scope.
pub fn lower_ts_type_str(
    solver: &mut Solver,
    type_src: &str,
    level: u32,
    aliases: &BTreeMap<String, TypeId>,
    classes: &HashMap<String, ClassId>,
) -> Option<TypeId> {
    let trimmed = type_src.trim();
    if trimmed.is_empty() {
        return None;
    }
    // JSDoc wildcard `*` maps to `Dynamic` (same as `any`).
    if trimmed == "*" {
        return Some(solver.arena.dynamic());
    }

    let wrapped = format!("type __JscheckType = {trimmed};");
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, &wrapped, SourceType::d_ts()).parse();
    if parsed.fatal_error {
        return None;
    }

    let ts_type = parsed.program.body.iter().find_map(|stmt| match stmt {
        Statement::TSTypeAliasDeclaration(alias) => Some(&alias.type_annotation),
        _ => None,
    })?;

    let empty_imports = HashMap::new();
    let mut lowerer = DtsLowerer::for_external_solver(solver, &parsed.program, &empty_imports);
    lowerer.base_level = level;
    for (name, &ty) in aliases {
        lowerer.external_aliases.insert(name.clone(), ty);
    }
    for (name, &cid) in classes {
        lowerer.class_ids.insert(name.clone(), cid);
    }
    let empty_params = HashMap::new();
    let lowered = lowerer.lower_type(ts_type, &empty_params, None, 0);
    Some(lowered)
}

type FuncSig = (Vec<TypeId>, Option<TypeId>, TypeId);

enum SolverRef<'s> {
    Owned(Box<Solver>),
    Borrowed(&'s mut Solver),
}

impl<'s> SolverRef<'s> {
    fn as_ref(&self) -> &Solver {
        match self {
            Self::Owned(s) => s,
            Self::Borrowed(s) => s,
        }
    }

    fn as_mut(&mut self) -> &mut Solver {
        match self {
            Self::Owned(s) => s,
            Self::Borrowed(s) => s,
        }
    }
}

struct DtsLowerer<'a, 'm, 's> {
    solver: SolverRef<'s>,
    program: &'a Program<'a>,
    imports: &'m HashMap<String, &'m ModuleSummary>,
    base_level: u32,
    is_module: bool,

    // Collected declaration AST references (keyed deterministically).
    interfaces: BTreeMap<String, Vec<&'a TSInterfaceDeclaration<'a>>>,
    type_aliases: BTreeMap<String, &'a TSTypeAliasDeclaration<'a>>,
    classes_ast: BTreeMap<String, &'a Class<'a>>,
    namespaces_ast: BTreeMap<String, Vec<&'a TSNamespaceDeclaration<'a>>>,
    enum_names: BTreeSet<String>,

    // External aliases injected for JSDoc type-expression lowering.
    external_aliases: BTreeMap<String, TypeId>,

    // Memoization & cycle guards for type lowering.
    type_cache: HashMap<(String, Vec<TypeId>), TypeId>,
    in_progress: HashMap<(String, Vec<TypeId>), (VarId, TypeId, bool)>,

    // Lowered value/class tables.
    local_values: BTreeMap<String, BindingEntry>,
    local_spans: BTreeMap<String, Span>,
    exported_named: BTreeMap<String, BindingEntry>,
    exported_default: Option<BindingEntry>,
    cjs_named: BTreeMap<String, BindingEntry>,
    user_globals: BTreeMap<String, BindingEntry>,
    class_ids: HashMap<String, ClassId>,
    exported_classes: BTreeMap<String, ClassId>,
    user_classes: BTreeMap<String, ClassId>,
    default_class: Option<ClassId>,
    class_meta: HashMap<ClassId, ClassMeta>,
    export_spans: BTreeMap<String, Span>,
    global_spans: BTreeMap<String, Span>,
}

impl<'a, 'm> DtsLowerer<'a, 'm, 'static> {
    fn new(program: &'a Program<'a>, imports: &'m HashMap<String, &'m ModuleSummary>) -> Self {
        Self {
            solver: SolverRef::Owned(Box::new(Solver::new())),
            program,
            imports,
            base_level: 0,
            is_module: false,
            interfaces: BTreeMap::new(),
            type_aliases: BTreeMap::new(),
            classes_ast: BTreeMap::new(),
            namespaces_ast: BTreeMap::new(),
            enum_names: BTreeSet::new(),
            external_aliases: BTreeMap::new(),
            type_cache: HashMap::new(),
            in_progress: HashMap::new(),
            local_values: BTreeMap::new(),
            local_spans: BTreeMap::new(),
            exported_named: BTreeMap::new(),
            exported_default: None,
            cjs_named: BTreeMap::new(),
            user_globals: BTreeMap::new(),
            class_ids: HashMap::new(),
            exported_classes: BTreeMap::new(),
            user_classes: BTreeMap::new(),
            default_class: None,
            class_meta: HashMap::new(),
            export_spans: BTreeMap::new(),
            global_spans: BTreeMap::new(),
        }
    }
}

impl<'a, 'm, 's> DtsLowerer<'a, 'm, 's> {
    fn for_external_solver(
        solver: &'s mut Solver,
        program: &'a Program<'a>,
        imports: &'m HashMap<String, &'m ModuleSummary>,
    ) -> Self {
        Self {
            solver: SolverRef::Borrowed(solver),
            program,
            imports,
            base_level: 0,
            is_module: false,
            interfaces: BTreeMap::new(),
            type_aliases: BTreeMap::new(),
            classes_ast: BTreeMap::new(),
            namespaces_ast: BTreeMap::new(),
            enum_names: BTreeSet::new(),
            external_aliases: BTreeMap::new(),
            type_cache: HashMap::new(),
            in_progress: HashMap::new(),
            local_values: BTreeMap::new(),
            local_spans: BTreeMap::new(),
            exported_named: BTreeMap::new(),
            exported_default: None,
            cjs_named: BTreeMap::new(),
            user_globals: BTreeMap::new(),
            class_ids: HashMap::new(),
            exported_classes: BTreeMap::new(),
            user_classes: BTreeMap::new(),
            default_class: None,
            class_meta: HashMap::new(),
            export_spans: BTreeMap::new(),
            global_spans: BTreeMap::new(),
        }
    }

    fn lower_program(&mut self) -> ModuleSummary {
        // Pass 1: Detect module vs. ambient script and index all type/class declarations.
        for stmt in &self.program.body {
            if matches!(
                stmt,
                Statement::ImportDeclaration(_)
                    | Statement::ExportDeclaration(_)
                    | Statement::ExportNamedDeclaration(_)
                    | Statement::ExportFromDeclaration(_)
                    | Statement::ExportDefaultDeclaration(_)
                    | Statement::ExportAllDeclaration(_)
                    | Statement::TSExportAssignment(_)
                    | Statement::TSImportEqualsDeclaration(_)
            ) {
                self.is_module = true;
            }
            self.collect_type_decl_stmt(stmt);
        }

        // Pre-allocate ClassIds for all declared classes AND for `declare var Name` values that
        // pair with an `interface Name` (matching the standard `lib.dom.d.ts` constructor pattern)
        // so inheritance & cyclic references resolve cleanly.
        let mut class_like_names: BTreeSet<String> = self.classes_ast.keys().cloned().collect();
        for stmt in &self.program.body {
            let var_decl_opt = match stmt {
                Statement::VariableDeclaration(v) => Some(v.as_ref()),
                Statement::ExportDeclaration(exp) => match &exp.declaration {
                    Declaration::VariableDeclaration(v) => Some(v.as_ref()),
                    _ => None,
                },
                _ => None,
            };
            if let Some(var_decl) = var_decl_opt {
                for d in &var_decl.declarations {
                    if let BindingPattern::BindingIdentifier(id) = &d.id {
                        let name = id.name.as_str();
                        if self.interfaces.contains_key(name) {
                            class_like_names.insert(name.to_string());
                        }
                    }
                }
            }
        }
        for name in &class_like_names {
            let cid = self.solver.as_mut().arena.alloc_class(name.clone(), None);
            self.class_ids.insert(name.clone(), cid);
        }

        // Resolve parent class links (both `class A extends B` and `interface A extends B`)
        // now that all ClassIds exist.
        for name in &class_like_names {
            let parent_name = self
                .classes_ast
                .get(name)
                .and_then(|c| {
                    c.heritage.as_ref().and_then(|h| match &h.expression {
                        Expression::Identifier(id) => Some(id.name.as_str().to_string()),
                        _ => None,
                    })
                })
                .or_else(|| {
                    self.interfaces.get(name).and_then(|decls| {
                        decls.iter().find_map(|d| {
                            d.extends.iter().find_map(|ext| {
                                let base = ts_type_name_str(&ext.type_name);
                                self.class_ids.contains_key(&base).then_some(base)
                            })
                        })
                    })
                });
            if let Some(pname) = parent_name
                && let Some(&parent_cid) = self.class_ids.get(&pname)
            {
                let linked_cid = self
                    .solver
                    .as_mut()
                    .arena
                    .alloc_class(name.clone(), Some(parent_cid));
                self.class_ids.insert(name.clone(), linked_cid);
            }
        }

        // Pass 2: Lower imports first so referenced imported values/classes are available.
        for stmt in &self.program.body {
            self.lower_import_stmt(stmt);
        }

        // Pass 3: Lower all top-level value declarations, exports, namespaces, and `declare global`.
        // Group overloaded function declarations by name first.
        let mut top_fn_overloads: BTreeMap<String, (Vec<&'a Function<'a>>, bool, Span)> =
            BTreeMap::new();
        for stmt in &self.program.body {
            match stmt {
                Statement::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id {
                        let name = id.name.as_str().to_string();
                        let sp = to_span(id.span);
                        let entry = top_fn_overloads
                            .entry(name)
                            .or_insert_with(|| (Vec::new(), false, sp));
                        entry.0.push(f.as_ref());
                    }
                }
                Statement::ExportDeclaration(exp) => {
                    if let Declaration::FunctionDeclaration(f) = &exp.declaration
                        && let Some(id) = &f.id
                    {
                        let name = id.name.as_str().to_string();
                        let sp = to_span(id.span);
                        let entry = top_fn_overloads
                            .entry(name)
                            .or_insert_with(|| (Vec::new(), true, sp));
                        entry.0.push(f.as_ref());
                        entry.1 = true;
                    }
                }
                _ => {}
            }
        }

        for (name, (overloads, is_exported, span)) in top_fn_overloads {
            let entry = self.lower_function_overloads(&overloads, None);
            self.record_top_value(&name, entry, span, is_exported);
        }

        for stmt in &self.program.body {
            self.lower_value_stmt(stmt, false);
        }

        // Lower merged namespaces.
        let ns_names: Vec<String> = self.namespaces_ast.keys().cloned().collect();
        for ns_name in ns_names {
            let decls = self
                .namespaces_ast
                .get(&ns_name)
                .cloned()
                .unwrap_or_default();
            if decls.is_empty() {
                continue;
            }
            let span = to_span(decls[0].id.span);
            let is_exported = self.is_namespace_exported(&ns_name);
            let ns_ty = self.lower_namespace_group(&decls);
            // If a function or class already shares this name (TS declaration merging), intersect!
            let merged = match self.local_values.get(&ns_name).copied() {
                Some(BindingEntry::Mono(existing)) => {
                    BindingEntry::Mono(self.merge_value_types(existing, ns_ty))
                }
                Some(BindingEntry::Poly(scheme)) => BindingEntry::Poly(TypeScheme {
                    level: scheme.level,
                    body: self.merge_value_types(scheme.body, ns_ty),
                }),
                None => BindingEntry::Mono(ns_ty),
            };
            self.record_top_value(&ns_name, merged, span, is_exported);
        }

        // Pass 4: Handle re-exports (`export { a, b as c }`, `export * from ...`, `export default`, `export = ...`).
        for stmt in &self.program.body {
            self.lower_export_clauses(stmt);
        }

        let mut all_classes = self.user_classes.clone();
        for (k, v) in &self.exported_classes {
            all_classes.insert(k.clone(), *v);
        }

        let no_predicates = BTreeMap::new();
        ModuleSummary::compact_from(
            self.solver.as_ref(),
            &self.exported_named,
            self.exported_default,
            &self.cjs_named,
            &self.user_globals,
            &all_classes,
            self.default_class,
            &self.class_meta,
            &no_predicates,
            BTreeSet::new(),
            self.export_spans.clone(),
            self.global_spans.clone(),
        )
    }

    fn is_namespace_exported(&self, name: &str) -> bool {
        self.program.body.iter().any(|stmt| {
            matches!(
                stmt,
                Statement::ExportDeclaration(exp)
                    if matches!(
                        &exp.declaration,
                        Declaration::TSNamespaceDeclaration(ns) if ns.id.name.as_str() == name
                    )
            )
        })
    }

    fn collect_type_decl_stmt(&mut self, stmt: &'a Statement<'a>) {
        match stmt {
            Statement::TSInterfaceDeclaration(iface) => {
                self.interfaces
                    .entry(iface.id.name.as_str().to_string())
                    .or_default()
                    .push(iface);
            }
            Statement::TSTypeAliasDeclaration(alias) => {
                self.type_aliases
                    .insert(alias.id.name.as_str().to_string(), alias);
            }
            Statement::ClassDeclaration(cls) => {
                if let Some(id) = &cls.id {
                    self.classes_ast.insert(id.name.as_str().to_string(), cls);
                }
            }
            Statement::TSEnumDeclaration(en) => {
                self.enum_names.insert(en.id.name.as_str().to_string());
            }
            Statement::TSNamespaceDeclaration(ns) => {
                self.namespaces_ast
                    .entry(ns.id.name.as_str().to_string())
                    .or_default()
                    .push(ns);
            }
            Statement::TSGlobalDeclaration(glob) => {
                for s in &glob.body.body {
                    self.collect_type_decl_stmt(s);
                }
            }
            Statement::ExportDeclaration(exp) => {
                self.collect_type_decl_declaration(&exp.declaration);
            }
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::ClassDeclaration(cls) => {
                    if let Some(id) = &cls.id {
                        self.classes_ast.insert(id.name.as_str().to_string(), cls);
                    }
                }
                ExportDefaultDeclarationKind::TSInterfaceDeclaration(iface) => {
                    self.interfaces
                        .entry(iface.id.name.as_str().to_string())
                        .or_default()
                        .push(iface);
                }
                _ => {}
            },
            _ => {}
        }
    }

    fn collect_type_decl_declaration(&mut self, decl: &'a Declaration<'a>) {
        match decl {
            Declaration::TSInterfaceDeclaration(iface) => {
                self.interfaces
                    .entry(iface.id.name.as_str().to_string())
                    .or_default()
                    .push(iface);
            }
            Declaration::TSTypeAliasDeclaration(alias) => {
                self.type_aliases
                    .insert(alias.id.name.as_str().to_string(), alias);
            }
            Declaration::ClassDeclaration(cls) => {
                if let Some(id) = &cls.id {
                    self.classes_ast.insert(id.name.as_str().to_string(), cls);
                }
            }
            Declaration::TSEnumDeclaration(en) => {
                self.enum_names.insert(en.id.name.as_str().to_string());
            }
            Declaration::TSNamespaceDeclaration(ns) => {
                self.namespaces_ast
                    .entry(ns.id.name.as_str().to_string())
                    .or_default()
                    .push(ns);
            }
            Declaration::TSGlobalDeclaration(glob) => {
                for s in &glob.body.body {
                    self.collect_type_decl_stmt(s);
                }
            }
            _ => {}
        }
    }

    fn lower_import_stmt(&mut self, stmt: &'a Statement<'a>) {
        let Statement::ImportDeclaration(imp) = stmt else {
            return;
        };
        let Some(spec) = imp.source.value.as_str() else {
            return;
        };
        let Some(&summary) = self.imports.get(spec) else {
            return;
        };
        let Some(specifiers) = &imp.specifiers else {
            return;
        };

        let mut map = jscheck_types::GraftMap::new();
        for s in specifiers {
            match s {
                oxc_ast::ast::ImportDeclarationSpecifier::ImportSpecifier(named) => {
                    let local = named.local.name.as_str().to_string();
                    let imported = module_export_name_str(&named.imported).unwrap_or_default();
                    if let Some(&entry) = summary.named.get(&imported) {
                        let grafted = crate::infer::graft_binding_entry(
                            self.solver.as_mut(),
                            &summary.solver,
                            entry,
                            &mut map,
                        );
                        self.local_values.insert(local.clone(), grafted);
                    }
                    if let Some(&cid) = summary.classes.get(&imported) {
                        let mapped =
                            self.solver
                                .as_mut()
                                .graft_class(&summary.solver, cid, &mut map);
                        self.class_ids.insert(local, mapped);
                    }
                }
                oxc_ast::ast::ImportDeclarationSpecifier::ImportDefaultSpecifier(def) => {
                    let local = def.local.name.as_str().to_string();
                    if let Some(entry) = summary.default {
                        let grafted = crate::infer::graft_binding_entry(
                            self.solver.as_mut(),
                            &summary.solver,
                            entry,
                            &mut map,
                        );
                        self.local_values.insert(local.clone(), grafted);
                    }
                    if let Some(cid) = summary.default_class {
                        let mapped =
                            self.solver
                                .as_mut()
                                .graft_class(&summary.solver, cid, &mut map);
                        self.class_ids.insert(local, mapped);
                    }
                }
                oxc_ast::ast::ImportDeclarationSpecifier::ImportNamespaceSpecifier(ns) => {
                    let local = ns.local.name.as_str().to_string();
                    let mut fields = BTreeMap::new();
                    for (k, &v) in &summary.named {
                        let grafted = crate::infer::graft_binding_entry(
                            self.solver.as_mut(),
                            &summary.solver,
                            v,
                            &mut map,
                        );
                        let ty = match grafted {
                            BindingEntry::Mono(t) => t,
                            BindingEntry::Poly(s) => s.body,
                        };
                        fields.insert(k.clone(), ty);
                    }
                    let ns_obj = self.solver.as_mut().arena.object(fields, true);
                    self.local_values.insert(local, BindingEntry::Mono(ns_obj));
                }
            }
        }
        self.solver
            .as_mut()
            .finish_graft(&summary.solver, &mut map, true);
    }

    fn lower_value_stmt(&mut self, stmt: &'a Statement<'a>, force_global: bool) {
        match stmt {
            Statement::VariableDeclaration(var_decl) => {
                self.lower_var_decl(var_decl, false, force_global);
            }
            Statement::ClassDeclaration(cls) => {
                if let Some(id) = &cls.id {
                    let name = id.name.as_str().to_string();
                    let span = to_span(id.span);
                    let (entry, cid) = self.lower_class_decl(&name, cls);
                    self.record_top_class(&name, entry, cid, span, false, force_global);
                }
            }
            Statement::TSEnumDeclaration(en) => {
                let name = en.id.name.as_str().to_string();
                let span = to_span(en.id.span);
                let ty = self.lower_enum_decl(en);
                self.record_top_value_scoped(
                    &name,
                    BindingEntry::Mono(ty),
                    span,
                    false,
                    force_global,
                );
            }
            Statement::TSGlobalDeclaration(glob) => {
                // Collect global function overloads inside `declare global { ... }`.
                let mut glob_fns: BTreeMap<String, (Vec<&'a Function<'a>>, Span)> = BTreeMap::new();
                for s in &glob.body.body {
                    if let Statement::FunctionDeclaration(f) = s
                        && let Some(id) = &f.id
                    {
                        let name = id.name.as_str().to_string();
                        let sp = to_span(id.span);
                        glob_fns
                            .entry(name)
                            .or_insert_with(|| (Vec::new(), sp))
                            .0
                            .push(f);
                    } else {
                        self.lower_value_stmt(s, true);
                    }
                }
                for (name, (overloads, span)) in glob_fns {
                    let entry = self.lower_function_overloads(&overloads, None);
                    self.record_top_value_scoped(&name, entry, span, false, true);
                }
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::VariableDeclaration(var_decl) => {
                    self.lower_var_decl(var_decl, true, force_global);
                }
                Declaration::ClassDeclaration(cls) => {
                    if let Some(id) = &cls.id {
                        let name = id.name.as_str().to_string();
                        let span = to_span(id.span);
                        let (entry, cid) = self.lower_class_decl(&name, cls.as_ref());
                        self.record_top_class(&name, entry, cid, span, true, force_global);
                    }
                }
                Declaration::TSEnumDeclaration(en) => {
                    let name = en.id.name.as_str().to_string();
                    let span = to_span(en.id.span);
                    let ty = self.lower_enum_decl(en.as_ref());
                    self.record_top_value_scoped(
                        &name,
                        BindingEntry::Mono(ty),
                        span,
                        true,
                        force_global,
                    );
                }
                _ => {}
            },
            _ => {}
        }
    }

    fn lower_var_decl(
        &mut self,
        var_decl: &'a oxc_ast::ast::VariableDeclaration<'a>,
        is_exported: bool,
        force_global: bool,
    ) {
        let empty_params = HashMap::new();
        for decl in &var_decl.declarations {
            let BindingPattern::BindingIdentifier(id) = &decl.id else {
                continue;
            };
            let name = id.name.as_str().to_string();
            let span = to_span(id.span);
            let ty = match &decl.type_annotation {
                Some(ann) => self.lower_type(&ann.type_annotation, &empty_params, None, 0),
                None => self.solver.as_mut().arena.dynamic(),
            };

            // If this `declare var Name: { new(...): Name; prototype: Name; ... }` pairs with an
            // `interface Name` (the standard `lib.dom.d.ts` class pattern!), register its nominal
            // `ClassId` in `user_classes` / `exported_classes` so `x instanceof Name` works!
            if self.interfaces.contains_key(&name) {
                let cid = match self.class_ids.get(&name).copied() {
                    Some(c) => c,
                    None => {
                        let c = self.solver.as_mut().arena.alloc_class(name.clone(), None);
                        self.class_ids.insert(name.clone(), c);
                        c
                    }
                };
                if force_global || !self.is_module {
                    self.user_classes.insert(name.clone(), cid);
                }
                if is_exported {
                    self.exported_classes.insert(name.clone(), cid);
                }
            }

            let entry = if self.type_has_higher_level_var(ty, self.base_level) {
                BindingEntry::Poly(TypeScheme {
                    level: self.base_level,
                    body: ty,
                })
            } else {
                BindingEntry::Mono(ty)
            };

            self.record_top_value_scoped(&name, entry, span, is_exported, force_global);
        }
    }

    fn lower_export_clauses(&mut self, stmt: &'a Statement<'a>) {
        match stmt {
            Statement::ExportFromDeclaration(exp) => {
                // `export { a, b as c } from "./other"`
                if let Some(spec) = exp.source.value.as_str()
                    && let Some(&summary) = self.imports.get(spec)
                {
                    let mut map = jscheck_types::GraftMap::new();
                    for s in &exp.specifiers {
                        let local = module_export_name_str(&s.local).unwrap_or_default();
                        let exported = module_export_name_str(&s.exported).unwrap_or_default();
                        if let Some(&entry) = summary.named.get(&local) {
                            let grafted = crate::infer::graft_binding_entry(
                                self.solver.as_mut(),
                                &summary.solver,
                                entry,
                                &mut map,
                            );
                            self.exported_named.insert(exported.clone(), grafted);
                            self.export_spans.insert(exported.clone(), to_span(s.span));
                        }
                        if let Some(&cid) = summary.classes.get(&local) {
                            let mapped =
                                self.solver
                                    .as_mut()
                                    .graft_class(&summary.solver, cid, &mut map);
                            self.exported_classes.insert(exported, mapped);
                        }
                    }
                    self.solver
                        .as_mut()
                        .finish_graft(&summary.solver, &mut map, true);
                }
            }
            Statement::ExportNamedDeclaration(exp) => {
                // `export { a, b as c }`
                for s in &exp.specifiers {
                    let local = module_export_name_str(&s.local).unwrap_or_default();
                    let exported = module_export_name_str(&s.exported).unwrap_or_default();
                    if let Some(&entry) = self.local_values.get(&local) {
                        self.exported_named.insert(exported.clone(), entry);
                        let sp = self
                            .local_spans
                            .get(&local)
                            .copied()
                            .unwrap_or_else(|| to_span(s.span));
                        self.export_spans.insert(exported.clone(), sp);
                    }
                    if let Some(&cid) = self.class_ids.get(&local) {
                        self.exported_classes.insert(exported, cid);
                    }
                }
            }
            Statement::ExportAllDeclaration(exp) => {
                if let Some(spec) = exp.source.value.as_str()
                    && let Some(&summary) = self.imports.get(spec)
                {
                    let mut map = jscheck_types::GraftMap::new();
                    for (k, &v) in &summary.named {
                        let grafted = crate::infer::graft_binding_entry(
                            self.solver.as_mut(),
                            &summary.solver,
                            v,
                            &mut map,
                        );
                        self.exported_named.insert(k.clone(), grafted);
                    }
                    for (k, &cid) in &summary.classes {
                        let mapped =
                            self.solver
                                .as_mut()
                                .graft_class(&summary.solver, cid, &mut map);
                        self.exported_classes.insert(k.clone(), mapped);
                    }
                    self.solver
                        .as_mut()
                        .finish_graft(&summary.solver, &mut map, true);
                }
            }
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    let entry = self.lower_function_overloads(&[f], None);
                    self.exported_default = Some(entry);
                    self.export_spans
                        .insert("default".to_string(), to_span(f.span));
                }
                ExportDefaultDeclarationKind::ClassDeclaration(cls) => {
                    let name = cls
                        .id
                        .as_ref()
                        .map(|id| id.name.as_str().to_string())
                        .unwrap_or_else(|| "default".to_string());
                    let (entry, cid) = self.lower_class_decl(&name, cls);
                    self.exported_default = Some(entry);
                    self.default_class = Some(cid);
                    self.export_spans
                        .insert("default".to_string(), to_span(cls.span));
                }
                _ => {
                    if let Some(Expression::Identifier(id)) = exp.declaration.as_expression() {
                        let name = id.name.as_str();
                        if let Some(&entry) = self.local_values.get(name) {
                            self.exported_default = Some(entry);
                            let sp = self
                                .local_spans
                                .get(name)
                                .copied()
                                .unwrap_or_else(|| to_span(id.span));
                            self.export_spans.insert("default".to_string(), sp);
                        }
                        if let Some(&cid) = self.class_ids.get(name) {
                            self.default_class = Some(cid);
                        }
                    }
                }
            },
            Statement::TSExportAssignment(exp) => {
                if let Expression::Identifier(id) = &exp.expression {
                    let name = id.name.as_str();
                    if let Some(&entry) = self.local_values.get(name) {
                        self.exported_default = Some(entry);
                        let sp = self
                            .local_spans
                            .get(name)
                            .copied()
                            .unwrap_or_else(|| to_span(id.span));
                        self.export_spans.insert("default".to_string(), sp);

                        // Also expose object/namespace properties as CJS named exports so
                        // `const { foo } = require("pkg")` works seamlessly!
                        let ty = match entry {
                            BindingEntry::Mono(t) => t,
                            BindingEntry::Poly(s) => s.body,
                        };
                        if let TypeData::Object { fields, .. } = self.solver.as_ref().arena.get(ty)
                        {
                            for (k, &v) in fields.clone().iter() {
                                self.cjs_named
                                    .entry(k.clone())
                                    .or_insert(BindingEntry::Mono(v));
                            }
                        }
                    }
                    if let Some(&cid) = self.class_ids.get(name) {
                        self.default_class = Some(cid);
                    }
                }
            }
            _ => {}
        }
    }

    fn record_top_value(&mut self, name: &str, entry: BindingEntry, span: Span, is_exported: bool) {
        self.record_top_value_scoped(name, entry, span, is_exported, false);
    }

    fn record_top_value_scoped(
        &mut self,
        name: &str,
        entry: BindingEntry,
        span: Span,
        is_exported: bool,
        force_global: bool,
    ) {
        self.local_values.insert(name.to_string(), entry);
        self.local_spans.entry(name.to_string()).or_insert(span);

        if is_exported {
            self.exported_named.insert(name.to_string(), entry);
            self.export_spans.entry(name.to_string()).or_insert(span);
        }
        if force_global || !self.is_module {
            self.user_globals.insert(name.to_string(), entry);
            self.global_spans.entry(name.to_string()).or_insert(span);
        }
    }

    fn record_top_class(
        &mut self,
        name: &str,
        entry: BindingEntry,
        cid: ClassId,
        span: Span,
        is_exported: bool,
        force_global: bool,
    ) {
        self.record_top_value_scoped(name, entry, span, is_exported, force_global);
        if is_exported {
            self.exported_classes.insert(name.to_string(), cid);
        }
        if force_global || !self.is_module {
            self.user_classes.insert(name.to_string(), cid);
        }
    }

    fn lower_namespace_group(&mut self, decls: &[&'a TSNamespaceDeclaration<'a>]) -> TypeId {
        let mut fields: BTreeMap<String, TypeId> = BTreeMap::new();
        let mut fn_groups: BTreeMap<String, Vec<&'a Function<'a>>> = BTreeMap::new();

        for decl in decls {
            self.collect_namespace_body(&decl.body, &mut fields, &mut fn_groups);
        }

        for (name, overloads) in fn_groups {
            let entry = self.lower_function_overloads(&overloads, None);
            let ty = match entry {
                BindingEntry::Mono(t) => t,
                BindingEntry::Poly(s) => s.body,
            };
            fields.insert(name, ty);
        }

        self.solver.as_mut().arena.object(fields, true)
    }

    fn collect_namespace_body(
        &mut self,
        body: &'a TSNamespaceDeclarationBody<'a>,
        fields: &mut BTreeMap<String, TypeId>,
        fn_groups: &mut BTreeMap<String, Vec<&'a Function<'a>>>,
    ) {
        match body {
            TSNamespaceDeclarationBody::TSNamespaceDeclaration(nested) => {
                let nested_ty = self.lower_namespace_group(&[nested]);
                let name = nested.id.name.as_str().to_string();
                let merged = match fields.get(&name).copied() {
                    Some(prev) => self.merge_value_types(prev, nested_ty),
                    None => nested_ty,
                };
                fields.insert(name, merged);
            }
            TSNamespaceDeclarationBody::TSModuleBlock(block) => {
                let empty_params = HashMap::new();
                for stmt in &block.body {
                    match stmt {
                        Statement::FunctionDeclaration(f) => {
                            if let Some(id) = &f.id {
                                fn_groups
                                    .entry(id.name.as_str().to_string())
                                    .or_default()
                                    .push(f);
                            }
                        }
                        Statement::VariableDeclaration(var_decl) => {
                            for d in &var_decl.declarations {
                                if let BindingPattern::BindingIdentifier(id) = &d.id {
                                    let ty = match &d.type_annotation {
                                        Some(ann) => self.lower_type(
                                            &ann.type_annotation,
                                            &empty_params,
                                            None,
                                            0,
                                        ),
                                        None => self.solver.as_mut().arena.dynamic(),
                                    };
                                    fields.insert(id.name.as_str().to_string(), ty);
                                }
                            }
                        }
                        Statement::ClassDeclaration(cls) => {
                            if let Some(id) = &cls.id {
                                let name = id.name.as_str().to_string();
                                let (entry, _) = self.lower_class_decl(&name, cls);
                                let ty = match entry {
                                    BindingEntry::Mono(t) => t,
                                    BindingEntry::Poly(s) => s.body,
                                };
                                fields.insert(name, ty);
                            }
                        }
                        Statement::TSEnumDeclaration(en) => {
                            let ty = self.lower_enum_decl(en);
                            fields.insert(en.id.name.as_str().to_string(), ty);
                        }
                        Statement::TSNamespaceDeclaration(nested) => {
                            let nested_ty = self.lower_namespace_group(&[nested]);
                            let name = nested.id.name.as_str().to_string();
                            let merged = match fields.get(&name).copied() {
                                Some(prev) => self.merge_value_types(prev, nested_ty),
                                None => nested_ty,
                            };
                            fields.insert(name, merged);
                        }
                        Statement::ExportDeclaration(exp) => match &exp.declaration {
                            Declaration::FunctionDeclaration(f) => {
                                if let Some(id) = &f.id {
                                    fn_groups
                                        .entry(id.name.as_str().to_string())
                                        .or_default()
                                        .push(f.as_ref());
                                }
                            }
                            Declaration::VariableDeclaration(var_decl) => {
                                for d in &var_decl.declarations {
                                    if let BindingPattern::BindingIdentifier(id) = &d.id {
                                        let ty = match &d.type_annotation {
                                            Some(ann) => self.lower_type(
                                                &ann.type_annotation,
                                                &empty_params,
                                                None,
                                                0,
                                            ),
                                            None => self.solver.as_mut().arena.dynamic(),
                                        };
                                        fields.insert(id.name.as_str().to_string(), ty);
                                    }
                                }
                            }
                            Declaration::ClassDeclaration(cls) => {
                                if let Some(id) = &cls.id {
                                    let name = id.name.as_str().to_string();
                                    let (entry, _) = self.lower_class_decl(&name, cls.as_ref());
                                    let ty = match entry {
                                        BindingEntry::Mono(t) => t,
                                        BindingEntry::Poly(s) => s.body,
                                    };
                                    fields.insert(name, ty);
                                }
                            }
                            Declaration::TSEnumDeclaration(en) => {
                                let ty = self.lower_enum_decl(en.as_ref());
                                fields.insert(en.id.name.as_str().to_string(), ty);
                            }
                            Declaration::TSNamespaceDeclaration(nested) => {
                                let nested_ty = self.lower_namespace_group(&[nested.as_ref()]);
                                let name = nested.id.name.as_str().to_string();
                                let merged = match fields.get(&name).copied() {
                                    Some(prev) => self.merge_value_types(prev, nested_ty),
                                    None => nested_ty,
                                };
                                fields.insert(name, merged);
                            }
                            _ => {}
                        },
                        _ => {}
                    }
                }
            }
        }
    }

    fn lower_enum_decl(&mut self, en: &'a oxc_ast::ast::TSEnumDeclaration<'a>) -> TypeId {
        let mut fields = BTreeMap::new();
        for member in &en.body.members {
            let key = match &member.id {
                oxc_ast::ast::TSEnumMemberName::Identifier(id) => id.name.as_str().to_string(),
                oxc_ast::ast::TSEnumMemberName::String(s) => {
                    s.value.as_str().unwrap_or_default().to_string()
                }
                oxc_ast::ast::TSEnumMemberName::ComputedString(s) => {
                    s.value.as_str().unwrap_or_default().to_string()
                }
                oxc_ast::ast::TSEnumMemberName::ComputedTemplateString(_) => continue,
            };
            let val_ty = match &member.initializer {
                Some(Expression::StringLiteral(s)) => {
                    if let Some(sv) = s.value.as_str() {
                        self.solver.as_mut().arena.literal_str(sv)
                    } else {
                        self.solver.as_mut().arena.string()
                    }
                }
                _ => self.solver.as_mut().arena.number(),
            };
            fields.insert(key, val_ty);
        }
        self.solver.as_mut().arena.object(fields, false)
    }

    fn lower_class_decl(&mut self, name: &str, cls: &'a Class<'a>) -> (BindingEntry, ClassId) {
        let cid = match self.class_ids.get(name).copied() {
            Some(c) => c,
            None => {
                let c = self
                    .solver
                    .as_mut()
                    .arena
                    .alloc_class(name.to_string(), None);
                self.class_ids.insert(name.to_string(), c);
                c
            }
        };

        let mut class_type_params: HashMap<String, TypeId> = HashMap::new();
        let has_generics = cls
            .type_parameters
            .as_ref()
            .is_some_and(|tp| !tp.params.is_empty());
        if let Some(tp) = &cls.type_parameters {
            self.bind_type_params(tp, self.base_level + 1, &mut class_type_params);
        }

        let mut instance_fields: BTreeMap<String, TypeId> = BTreeMap::new();
        let mut static_fields: BTreeMap<String, TypeId> = BTreeMap::new();
        let mut open_instance = false;

        // Inherit superclass instance fields if known.
        if let Some(h) = &cls.heritage
            && let Expression::Identifier(sup_id) = &h.expression
        {
            let sup_name = sup_id.name.as_str();
            let sup_ty = self.resolve_named_type(sup_name, &[], 0);
            self.extract_object_fields(sup_ty, &mut instance_fields, &mut open_instance);
        }

        // Also merge any same-name `interface` declaration fields (TS declaration merging).
        if self.interfaces.contains_key(name) {
            let args: Vec<TypeId> = cls
                .type_parameters
                .as_ref()
                .map(|tp| {
                    tp.params
                        .iter()
                        .filter_map(|p| class_type_params.get(p.name.name.as_str()).copied())
                        .collect()
                })
                .unwrap_or_default();
            let iface_ty = self.lower_interface_named(name, &args, 0);
            self.extract_object_fields(iface_ty, &mut instance_fields, &mut open_instance);
        }

        // Create a `this` placeholder so methods returning `this` resolve cleanly.
        let (this_var, this_placeholder) = self.solver.as_mut().arena.fresh_var(
            self.base_level + if has_generics { 1 } else { 0 },
            Span::default(),
        );

        let mut ctor_sigs: Vec<(Vec<TypeId>, Option<TypeId>, bool)> = Vec::new();
        let mut method_overloads: BTreeMap<(bool, String), Vec<&'a Function<'a>>> = BTreeMap::new();

        for elem in &cls.body.body {
            match elem {
                ClassElement::TSIndexSignature(_) => {
                    open_instance = true;
                }
                ClassElement::PropertyDefinition(prop) => {
                    let Some(key) = static_property_key(&prop.key) else {
                        continue;
                    };
                    let mut field_ty = match &prop.type_annotation {
                        Some(ann) => self.lower_type(
                            &ann.type_annotation,
                            &class_type_params,
                            Some(this_placeholder),
                            0,
                        ),
                        None => self.solver.as_mut().arena.dynamic(),
                    };
                    if prop.optional {
                        let undef = self.solver.as_ref().arena.undefined();
                        field_ty = self.solver.as_mut().arena.union(vec![field_ty, undef]);
                    }
                    if prop.r#static {
                        static_fields.insert(key, field_ty);
                    } else {
                        instance_fields.insert(key, field_ty);
                    }
                }
                ClassElement::AccessorProperty(acc) => {
                    let Some(key) = static_property_key(&acc.key) else {
                        continue;
                    };
                    let field_ty = match &acc.type_annotation {
                        Some(ann) => self.lower_type(
                            &ann.type_annotation,
                            &class_type_params,
                            Some(this_placeholder),
                            0,
                        ),
                        None => self.solver.as_mut().arena.dynamic(),
                    };
                    if acc.r#static {
                        static_fields.insert(key, field_ty);
                    } else {
                        instance_fields.insert(key, field_ty);
                    }
                }
                ClassElement::MethodDefinition(method) => match method.kind {
                    MethodDefinitionKind::Constructor => {
                        let (params, rest) = self.lower_formal_params(
                            &method.value.params,
                            &class_type_params,
                            Some(this_placeholder),
                            0,
                        );
                        ctor_sigs.push((params, rest, has_generics));
                    }
                    MethodDefinitionKind::Get => {
                        let Some(key) = static_property_key(&method.key) else {
                            continue;
                        };
                        let ret_ty = match &method.value.return_type {
                            Some(ann) => self.lower_type(
                                &ann.type_annotation,
                                &class_type_params,
                                Some(this_placeholder),
                                0,
                            ),
                            None => self.solver.as_mut().arena.dynamic(),
                        };
                        if method.r#static {
                            static_fields.insert(key, ret_ty);
                        } else {
                            instance_fields.insert(key, ret_ty);
                        }
                    }
                    MethodDefinitionKind::Set => {}
                    MethodDefinitionKind::Method => {
                        let Some(key) = static_property_key(&method.key) else {
                            continue;
                        };
                        method_overloads
                            .entry((method.r#static, key))
                            .or_default()
                            .push(&method.value);
                    }
                },
                ClassElement::StaticBlock(_) => {}
            }
        }

        for ((is_static, key), funcs) in method_overloads {
            let method_ty =
                self.lower_method_overloads(&funcs, &class_type_params, Some(this_placeholder));
            if is_static {
                static_fields.insert(key, method_ty);
            } else {
                instance_fields.insert(key, method_ty);
            }
        }

        let instance_ty = self.solver.as_mut().arena.class_instance_open(
            instance_fields.clone(),
            cid,
            open_instance,
        );
        // Bind `this` placeholder to the concrete instance shape.
        self.solver
            .as_mut()
            .arena
            .var_mut(this_var)
            .lower_bounds
            .push(instance_ty);

        let ctor_fn = if ctor_sigs.is_empty() {
            let unknown = self.solver.as_ref().arena.unknown();
            self.solver
                .as_mut()
                .arena
                .func_with_rest(vec![], Some(unknown), instance_ty)
        } else {
            let merged_params_list: Vec<(Vec<TypeId>, Option<TypeId>, TypeId)> = ctor_sigs
                .into_iter()
                .map(|(p, r, _)| (p, r, instance_ty))
                .collect();
            self.merge_func_signatures(&merged_params_list)
        };

        let full_ctor = if static_fields.is_empty() {
            ctor_fn
        } else {
            let static_obj = self.solver.as_mut().arena.object(static_fields, false);
            self.solver.as_mut().arena.inter(vec![ctor_fn, static_obj])
        };

        let ctor_scheme = TypeScheme {
            level: self.base_level,
            body: ctor_fn,
        };
        self.class_meta.insert(
            cid,
            ClassMeta {
                ctor_scheme,
                proto_fields: instance_fields,
                open: open_instance,
            },
        );

        let entry = if has_generics || self.type_has_higher_level_var(full_ctor, self.base_level) {
            BindingEntry::Poly(TypeScheme {
                level: self.base_level,
                body: full_ctor,
            })
        } else {
            BindingEntry::Mono(full_ctor)
        };

        (entry, cid)
    }

    fn lower_function_overloads(
        &mut self,
        overloads: &[&'a Function<'a>],
        this_ty: Option<TypeId>,
    ) -> BindingEntry {
        let mut sigs = Vec::with_capacity(overloads.len());
        let mut any_generic = false;
        for f in overloads {
            let mut type_params = HashMap::new();
            if let Some(tp) = &f.type_parameters
                && !tp.params.is_empty()
            {
                any_generic = true;
                self.bind_type_params(tp, self.base_level + 1, &mut type_params);
            }
            let (params, rest) = self.lower_formal_params(&f.params, &type_params, this_ty, 0);
            let ret = match &f.return_type {
                Some(ann) => self.lower_type(&ann.type_annotation, &type_params, this_ty, 0),
                None => self.solver.as_mut().arena.dynamic(),
            };
            sigs.push((params, rest, ret));
        }
        let merged = self.merge_func_signatures(&sigs);
        if any_generic || self.type_has_higher_level_var(merged, self.base_level) {
            BindingEntry::Poly(TypeScheme {
                level: self.base_level,
                body: merged,
            })
        } else {
            BindingEntry::Mono(merged)
        }
    }

    fn lower_method_overloads(
        &mut self,
        overloads: &[&'a Function<'a>],
        outer_type_params: &HashMap<String, TypeId>,
        this_ty: Option<TypeId>,
    ) -> TypeId {
        let mut sigs = Vec::with_capacity(overloads.len());
        for f in overloads {
            let mut type_params = outer_type_params.clone();
            if let Some(tp) = &f.type_parameters
                && !tp.params.is_empty()
            {
                self.bind_type_params(tp, self.base_level + 1, &mut type_params);
            }
            let (params, rest) = self.lower_formal_params(&f.params, &type_params, this_ty, 0);
            let ret = match &f.return_type {
                Some(ann) => self.lower_type(&ann.type_annotation, &type_params, this_ty, 0),
                None => self.solver.as_mut().arena.dynamic(),
            };
            sigs.push((params, rest, ret));
        }
        self.merge_func_signatures(&sigs)
    }

    fn bind_type_params(
        &mut self,
        tp: &'a TSTypeParameterDeclaration<'a>,
        level: u32,
        out: &mut HashMap<String, TypeId>,
    ) {
        for param in &tp.params {
            let (_, var_ty) = self
                .solver
                .as_mut()
                .arena
                .fresh_var(level, to_span(param.span));
            out.insert(param.name.name.as_str().to_string(), var_ty);
        }
    }

    fn lower_formal_params(
        &mut self,
        formal: &'a FormalParameters<'a>,
        type_params: &HashMap<String, TypeId>,
        this_ty: Option<TypeId>,
        depth: u32,
    ) -> (Vec<TypeId>, Option<TypeId>) {
        let mut params = Vec::with_capacity(formal.items.len());
        for item in &formal.items {
            let mut pty = match &item.type_annotation {
                Some(ann) => self.lower_type(&ann.type_annotation, type_params, this_ty, depth + 1),
                None => self.solver.as_mut().arena.unknown(),
            };
            if item.optional || item.initializer.is_some() {
                let undef = self.solver.as_ref().arena.undefined();
                pty = self.solver.as_mut().arena.union(vec![pty, undef]);
            }
            params.push(pty);
        }

        let rest = formal.rest.as_ref().map(|r| {
            let raw = match &r.type_annotation {
                Some(ann) => self.lower_type(&ann.type_annotation, type_params, this_ty, depth + 1),
                None => self.solver.as_mut().arena.unknown(),
            };
            // Rest parameter annotation is an array type (`...args: T[]`) — unwrap element type.
            match self.solver.as_ref().arena.get(raw) {
                TypeData::Array(elem) => *elem,
                _ => raw,
            }
        });

        (params, rest)
    }

    fn merge_func_signatures(&mut self, sigs: &[(Vec<TypeId>, Option<TypeId>, TypeId)]) -> TypeId {
        if sigs.is_empty() {
            let dyn_ty = self.solver.as_ref().arena.dynamic();
            let unk = self.solver.as_ref().arena.unknown();
            return self
                .solver
                .as_mut()
                .arena
                .func_with_rest(vec![], Some(unk), dyn_ty);
        }
        if sigs.len() == 1 {
            let (params, rest, ret) = &sigs[0];
            return self
                .solver
                .as_mut()
                .arena
                .func_with_rest(params.clone(), *rest, *ret);
        }

        let max_params = sigs.iter().map(|(p, _, _)| p.len()).max().unwrap_or(0);
        let min_params = sigs.iter().map(|(p, _, _)| p.len()).min().unwrap_or(0);
        let undef = self.solver.as_ref().arena.undefined();

        let mut merged_params = Vec::with_capacity(max_params);
        for i in 0..max_params {
            let mut col = Vec::new();
            let mut missing_in_some = false;
            for (p, r, _) in sigs {
                if let Some(&ty) = p.get(i) {
                    if !col.contains(&ty) {
                        col.push(ty);
                    }
                } else if let Some(rest_ty) = r {
                    if !col.contains(rest_ty) {
                        col.push(*rest_ty);
                    }
                } else {
                    missing_in_some = true;
                }
            }
            if missing_in_some && !col.contains(&undef) {
                col.push(undef);
            }
            let col_ty = self.solver.as_mut().arena.union(col);
            merged_params.push(col_ty);
        }

        let mut rest_tys = Vec::new();
        for (_, r, _) in sigs {
            if let Some(rt) = r
                && !rest_tys.contains(rt)
            {
                rest_tys.push(*rt);
            }
        }
        let merged_rest = if !rest_tys.is_empty() {
            Some(self.solver.as_mut().arena.union(rest_tys))
        } else if min_params != max_params {
            Some(self.solver.as_ref().arena.unknown())
        } else {
            None
        };

        let mut ret_tys = Vec::new();
        for (_, _, ret) in sigs {
            if !ret_tys.contains(ret) {
                ret_tys.push(*ret);
            }
        }
        let merged_ret = self.solver.as_mut().arena.union(ret_tys);
        self.solver
            .as_mut()
            .arena
            .func_with_rest(merged_params, merged_rest, merged_ret)
    }

    fn lower_type(
        &mut self,
        ty: &'a TSType<'a>,
        type_params: &HashMap<String, TypeId>,
        this_ty: Option<TypeId>,
        depth: u32,
    ) -> TypeId {
        if depth > MAX_TYPE_DEPTH {
            return self.solver.as_ref().arena.dynamic();
        }

        match ty {
            TSType::TSStringKeyword(_) | TSType::TSTemplateLiteralType(_) => {
                self.solver.as_ref().arena.string()
            }
            TSType::TSNumberKeyword(_) => self.solver.as_ref().arena.number(),
            TSType::TSBooleanKeyword(_) | TSType::TSTypePredicate(_) => {
                self.solver.as_ref().arena.boolean()
            }
            TSType::TSNullKeyword(_) => self.solver.as_ref().arena.null(),
            TSType::TSUndefinedKeyword(_) | TSType::TSVoidKeyword(_) => {
                self.solver.as_ref().arena.undefined()
            }
            TSType::TSNeverKeyword(_) => self.solver.as_ref().arena.never(),
            TSType::TSSymbolKeyword(_) => self.solver.as_ref().arena.symbol(),
            TSType::TSBigIntKeyword(_) => self.solver.as_ref().arena.bigint(),
            TSType::TSAnyKeyword(_) | TSType::TSIntrinsicKeyword(_) => {
                self.solver.as_ref().arena.dynamic()
            }
            TSType::TSUnknownKeyword(_) | TSType::JSDocUnknownType(_) => {
                self.solver.as_ref().arena.unknown()
            }
            TSType::TSObjectKeyword(_) => self.solver.as_mut().arena.object(BTreeMap::new(), true),
            TSType::TSThisType(_) => {
                this_ty.unwrap_or_else(|| self.solver.as_ref().arena.dynamic())
            }

            TSType::TSLiteralType(lit) => match &lit.literal {
                TSLiteral::StringLiteral(s) => match s.value.as_str() {
                    Some(v) => self.solver.as_mut().arena.literal_str(v),
                    None => self.solver.as_ref().arena.string(),
                },
                TSLiteral::TemplateLiteral(_) => self.solver.as_ref().arena.string(),
                TSLiteral::NumericLiteral(_) | TSLiteral::UnaryExpression(_) => {
                    self.solver.as_ref().arena.number()
                }
                TSLiteral::BooleanLiteral(b) => self.solver.as_mut().arena.literal_bool(b.value),
                TSLiteral::BigIntLiteral(_) => self.solver.as_ref().arena.bigint(),
            },

            TSType::TSParenthesizedType(p) => {
                self.lower_type(&p.type_annotation, type_params, this_ty, depth + 1)
            }
            TSType::JSDocNullableType(n) => {
                let inner = self.lower_type(&n.type_annotation, type_params, this_ty, depth + 1);
                let null_ty = self.solver.as_ref().arena.null();
                self.solver.as_mut().arena.union(vec![inner, null_ty])
            }
            TSType::JSDocNonNullableType(n) => {
                let inner = self.lower_type(&n.type_annotation, type_params, this_ty, depth + 1);
                self.strip_nullish(inner)
            }
            TSType::TSTypeOperatorType(op) => match op.operator {
                TSTypeOperatorOperator::Keyof => self.solver.as_ref().arena.string(),
                TSTypeOperatorOperator::Readonly => {
                    self.lower_type(&op.type_annotation, type_params, this_ty, depth + 1)
                }
                TSTypeOperatorOperator::Unique => self.solver.as_ref().arena.symbol(),
            },

            TSType::TSArrayType(arr) => {
                let elem = self.lower_type(&arr.element_type, type_params, this_ty, depth + 1);
                self.solver.as_mut().arena.array(elem)
            }
            TSType::TSTupleType(tup) => {
                let mut elems = Vec::new();
                for el in &tup.element_types {
                    let t = self.lower_tuple_elem(el, type_params, this_ty, depth + 1);
                    if !elems.contains(&t) {
                        elems.push(t);
                    }
                }
                let elem_ty = if elems.is_empty() {
                    self.solver.as_ref().arena.unknown()
                } else {
                    self.solver.as_mut().arena.union(elems)
                };
                self.solver.as_mut().arena.array(elem_ty)
            }
            TSType::TSNamedTupleMember(named) => {
                self.lower_tuple_elem(&named.element_type, type_params, this_ty, depth + 1)
            }

            TSType::TSUnionType(u) => {
                let mut members = Vec::with_capacity(u.types.len());
                for m in &u.types {
                    let mt = self.lower_type(m, type_params, this_ty, depth + 1);
                    if !members.contains(&mt) {
                        members.push(mt);
                    }
                }
                self.solver.as_mut().arena.union(members)
            }
            TSType::TSIntersectionType(inter) => {
                let mut members = Vec::with_capacity(inter.types.len());
                for m in &inter.types {
                    members.push(self.lower_type(m, type_params, this_ty, depth + 1));
                }
                self.merge_intersection_members(&members)
            }

            TSType::TSTypeLiteral(lit) => {
                self.lower_signatures(&lit.members, type_params, this_ty, depth + 1, None)
            }

            TSType::TSFunctionType(f) => {
                let mut inner_params = type_params.clone();
                if let Some(tp) = &f.type_parameters
                    && !tp.params.is_empty()
                {
                    self.bind_type_params(tp, self.base_level + 1, &mut inner_params);
                }
                let (params, rest) =
                    self.lower_formal_params(&f.params, &inner_params, this_ty, depth + 1);
                let ret = self.lower_type(
                    &f.return_type.type_annotation,
                    &inner_params,
                    this_ty,
                    depth + 1,
                );
                self.solver.as_mut().arena.func_with_rest(params, rest, ret)
            }
            TSType::TSConstructorType(c) => {
                let mut inner_params = type_params.clone();
                if let Some(tp) = &c.type_parameters
                    && !tp.params.is_empty()
                {
                    self.bind_type_params(tp, self.base_level + 1, &mut inner_params);
                }
                let (params, rest) =
                    self.lower_formal_params(&c.params, &inner_params, this_ty, depth + 1);
                let ret = self.lower_type(
                    &c.return_type.type_annotation,
                    &inner_params,
                    this_ty,
                    depth + 1,
                );
                self.solver.as_mut().arena.func_with_rest(params, rest, ret)
            }

            TSType::TSTypeReference(tr) => {
                let name = ts_type_name_str(&tr.type_name);
                // 1. Check active generic type parameter bindings first.
                if let Some(&param_ty) = type_params.get(&name) {
                    return param_ty;
                }

                let args: Vec<TypeId> = tr
                    .type_arguments
                    .as_ref()
                    .map(|ta| {
                        ta.params
                            .iter()
                            .map(|p| self.lower_type(p, type_params, this_ty, depth + 1))
                            .collect()
                    })
                    .unwrap_or_default();

                self.resolve_named_type(&name, &args, depth + 1)
            }

            TSType::TSTypeQuery(q) => {
                if let TSTypeQueryExprName::IdentifierReference(id) = &q.expr_name
                    && let Some(&entry) = self.local_values.get(id.name.as_str())
                {
                    return match entry {
                        BindingEntry::Mono(t) => t,
                        BindingEntry::Poly(s) => s.body,
                    };
                }
                self.solver.as_ref().arena.dynamic()
            }

            // Exotic TypeScript type-level programming constructs gracefully degrade to `Dynamic`.
            TSType::TSConditionalType(_)
            | TSType::TSMappedType(_)
            | TSType::TSInferType(_)
            | TSType::TSIndexedAccessType(_)
            | TSType::TSImportType(_) => self.solver.as_ref().arena.dynamic(),
        }
    }

    fn lower_tuple_elem(
        &mut self,
        el: &'a TSTupleElement<'a>,
        type_params: &HashMap<String, TypeId>,
        this_ty: Option<TypeId>,
        depth: u32,
    ) -> TypeId {
        match el {
            TSTupleElement::TSOptionalType(opt) => {
                let inner = self.lower_type(&opt.type_annotation, type_params, this_ty, depth + 1);
                let undef = self.solver.as_ref().arena.undefined();
                self.solver.as_mut().arena.union(vec![inner, undef])
            }
            TSTupleElement::TSRestType(rest) => {
                let inner = self.lower_type(&rest.type_annotation, type_params, this_ty, depth + 1);
                match self.solver.as_ref().arena.get(inner) {
                    TypeData::Array(elem) => *elem,
                    _ => inner,
                }
            }
            _ => {
                if let Some(ts_ty) = el.as_ts_type() {
                    self.lower_type(ts_ty, type_params, this_ty, depth + 1)
                } else {
                    self.solver.as_ref().arena.dynamic()
                }
            }
        }
    }

    fn lower_signatures(
        &mut self,
        members: &'a [TSSignature<'a>],
        type_params: &HashMap<String, TypeId>,
        this_ty: Option<TypeId>,
        depth: u32,
        class_id: Option<ClassId>,
    ) -> TypeId {
        let mut fields = BTreeMap::new();
        let mut open = false;
        let mut call_sigs = Vec::new();
        let mut method_groups: BTreeMap<String, Vec<FuncSig>> = BTreeMap::new();

        for sig in members {
            match sig {
                TSSignature::TSIndexSignature(_) => {
                    open = true;
                }
                TSSignature::TSPropertySignature(prop) => {
                    let Some(key) = static_property_key(&prop.key) else {
                        continue;
                    };
                    let mut fty = match &prop.type_annotation {
                        Some(ann) => {
                            self.lower_type(&ann.type_annotation, type_params, this_ty, depth + 1)
                        }
                        None => self.solver.as_ref().arena.dynamic(),
                    };
                    if prop.optional {
                        let undef = self.solver.as_ref().arena.undefined();
                        fty = self.solver.as_mut().arena.union(vec![fty, undef]);
                    }
                    fields.insert(key, fty);
                }
                TSSignature::TSMethodSignature(method) => {
                    let Some(key) = static_property_key(&method.key) else {
                        continue;
                    };
                    match method.kind {
                        TSMethodSignatureKind::Get => {
                            let ret = match &method.return_type {
                                Some(ann) => self.lower_type(
                                    &ann.type_annotation,
                                    type_params,
                                    this_ty,
                                    depth + 1,
                                ),
                                None => self.solver.as_ref().arena.dynamic(),
                            };
                            fields.insert(key, ret);
                        }
                        TSMethodSignatureKind::Set => {}
                        TSMethodSignatureKind::Method => {
                            let mut inner_tp = type_params.clone();
                            if let Some(tp) = &method.type_parameters
                                && !tp.params.is_empty()
                            {
                                self.bind_type_params(tp, self.base_level + 1, &mut inner_tp);
                            }
                            let (params, rest) = self.lower_formal_params(
                                &method.params,
                                &inner_tp,
                                this_ty,
                                depth + 1,
                            );
                            let ret = match &method.return_type {
                                Some(ann) => self.lower_type(
                                    &ann.type_annotation,
                                    &inner_tp,
                                    this_ty,
                                    depth + 1,
                                ),
                                None => self.solver.as_ref().arena.dynamic(),
                            };
                            method_groups
                                .entry(key)
                                .or_default()
                                .push((params, rest, ret));
                        }
                    }
                }
                TSSignature::TSCallSignatureDeclaration(call) => {
                    let mut inner_tp = type_params.clone();
                    if let Some(tp) = &call.type_parameters
                        && !tp.params.is_empty()
                    {
                        self.bind_type_params(tp, self.base_level + 1, &mut inner_tp);
                    }
                    let (params, rest) =
                        self.lower_formal_params(&call.params, &inner_tp, this_ty, depth + 1);
                    let ret = match &call.return_type {
                        Some(ann) => {
                            self.lower_type(&ann.type_annotation, &inner_tp, this_ty, depth + 1)
                        }
                        None => self.solver.as_ref().arena.dynamic(),
                    };
                    call_sigs.push((params, rest, ret));
                }
                TSSignature::TSConstructSignatureDeclaration(ctor) => {
                    let mut inner_tp = type_params.clone();
                    if let Some(tp) = &ctor.type_parameters
                        && !tp.params.is_empty()
                    {
                        self.bind_type_params(tp, self.base_level + 1, &mut inner_tp);
                    }
                    let (params, rest) =
                        self.lower_formal_params(&ctor.params, &inner_tp, this_ty, depth + 1);
                    let ret = match &ctor.return_type {
                        Some(ann) => {
                            self.lower_type(&ann.type_annotation, &inner_tp, this_ty, depth + 1)
                        }
                        None => self.solver.as_ref().arena.dynamic(),
                    };
                    call_sigs.push((params, rest, ret));
                }
            }
        }

        for (key, sigs) in method_groups {
            let fn_ty = self.merge_func_signatures(&sigs);
            fields.insert(key, fn_ty);
        }

        let obj_ty = if let Some(cid) = class_id {
            self.solver
                .as_mut()
                .arena
                .class_instance_open(fields, cid, open)
        } else {
            self.solver.as_mut().arena.object(fields, open)
        };

        if call_sigs.is_empty() {
            obj_ty
        } else {
            let fn_ty = self.merge_func_signatures(&call_sigs);
            // Put callable first so function calls match cleanly, intersected with object fields.
            self.solver.as_mut().arena.inter(vec![fn_ty, obj_ty])
        }
    }

    fn resolve_named_type(&mut self, name: &str, args: &[TypeId], depth: u32) -> TypeId {
        if depth > MAX_TYPE_DEPTH {
            return self.solver.as_ref().arena.dynamic();
        }

        // 1. Standard built-in TypeScript utility & collection types.
        match name {
            "Array" | "ReadonlyArray" => {
                let elem = args
                    .first()
                    .copied()
                    .unwrap_or_else(|| self.solver.as_ref().arena.unknown());
                return self.solver.as_mut().arena.array(elem);
            }
            "Promise" | "PromiseLike" => {
                let inner = args
                    .first()
                    .copied()
                    .unwrap_or_else(|| self.solver.as_ref().arena.unknown());
                return self.solver.as_mut().arena.promise(inner);
            }
            "Record" => {
                return self.solver.as_mut().arena.object(BTreeMap::new(), true);
            }
            "Readonly" | "Required" => {
                return args
                    .first()
                    .copied()
                    .unwrap_or_else(|| self.solver.as_ref().arena.dynamic());
            }
            "Partial" => {
                let Some(&inner) = args.first() else {
                    return self.solver.as_ref().arena.dynamic();
                };
                return self.make_partial(inner);
            }
            "NonNullable" => {
                let Some(&inner) = args.first() else {
                    return self.solver.as_ref().arena.dynamic();
                };
                return self.strip_nullish(inner);
            }
            "Awaited" => {
                let Some(&inner) = args.first() else {
                    return self.solver.as_ref().arena.dynamic();
                };
                return match self.solver.as_ref().arena.get(inner) {
                    TypeData::Promise(u) => *u,
                    _ => inner,
                };
            }
            "ReturnType" => {
                let Some(&inner) = args.first() else {
                    return self.solver.as_ref().arena.dynamic();
                };
                return match self.solver.as_ref().arena.get(inner) {
                    TypeData::Func { ret, .. } => *ret,
                    _ => self.solver.as_ref().arena.dynamic(),
                };
            }
            "Pick" | "Omit" => {
                if let Some(&target) = args.first() {
                    return target;
                }
                return self.solver.as_ref().arena.dynamic();
            }
            "Function" => {
                let unk = self.solver.as_ref().arena.unknown();
                let dyn_ty = self.solver.as_ref().arena.dynamic();
                return self
                    .solver
                    .as_mut()
                    .arena
                    .func_with_rest(vec![], Some(unk), dyn_ty);
            }
            "Object" => {
                return self.solver.as_mut().arena.object(BTreeMap::new(), true);
            }
            "String" => return self.solver.as_ref().arena.string(),
            "Number" => return self.solver.as_ref().arena.number(),
            "Boolean" => return self.solver.as_ref().arena.boolean(),
            "Symbol" => return self.solver.as_ref().arena.symbol(),
            "BigInt" => return self.solver.as_ref().arena.bigint(),
            _ => {}
        }

        // 2. External aliases (used by JSDoc `@typedef`).
        if let Some(&alias_ty) = self.external_aliases.get(name) {
            return alias_ty;
        }

        // 3. Local interface / type alias / class / enum declarations.
        if self.interfaces.contains_key(name) {
            return self.lower_interface_named(name, args, depth);
        }
        if self.type_aliases.contains_key(name) {
            return self.lower_type_alias_named(name, args, depth);
        }
        if self.classes_ast.contains_key(name) {
            return self.lower_class_instance_type(name, args, depth);
        }
        if self.enum_names.contains(name) {
            let num = self.solver.as_ref().arena.number();
            let str_ty = self.solver.as_ref().arena.string();
            return self.solver.as_mut().arena.union(vec![num, str_ty]);
        }

        // 4. Common JS built-in collection/platform types if not declared in this `.d.ts` file.
        if let Some(builtin_ty) = self.synthesize_builtin_type_ref(name, args) {
            return builtin_ty;
        }

        // 5. Known external nominal class (e.g. from host scope in JSDoc `@type {HTMLElement}`).
        if let Some(&cid) = self.class_ids.get(name) {
            return self
                .solver
                .as_mut()
                .arena
                .class_instance_open(BTreeMap::new(), cid, true);
        }

        self.solver.as_ref().arena.dynamic()
    }

    fn lower_interface_named(&mut self, name: &str, args: &[TypeId], depth: u32) -> TypeId {
        let key = (name.to_string(), args.to_vec());
        if let Some(&cached) = self.type_cache.get(&key) {
            return cached;
        }
        if let Some(entry) = self.in_progress.get_mut(&key) {
            entry.2 = true; // mark cycle detected
            return entry.1;
        }

        let Some(decls) = self.interfaces.get(name).cloned() else {
            return self.solver.as_ref().arena.dynamic();
        };

        let (var_id, placeholder) = self
            .solver
            .as_mut()
            .arena
            .fresh_var(self.base_level, Span::default());
        self.in_progress
            .insert(key.clone(), (var_id, placeholder, false));

        let mut fields = BTreeMap::new();
        let mut open = false;
        let mut call_sigs = Vec::new();
        let mut method_groups: BTreeMap<String, Vec<FuncSig>> = BTreeMap::new();

        for decl in decls {
            let mut type_params = HashMap::new();
            if let Some(tp) = &decl.type_parameters {
                for (idx, param) in tp.params.iter().enumerate() {
                    let bound = args.get(idx).copied().unwrap_or_else(|| {
                        if let Some(default_ty) = &param.default {
                            self.lower_type(default_ty, &type_params, Some(placeholder), depth + 1)
                        } else {
                            self.solver.as_ref().arena.unknown()
                        }
                    });
                    type_params.insert(param.name.name.as_str().to_string(), bound);
                }
            }

            // Inherit fields from `extends` bases.
            for ext in &decl.extends {
                let base_name = ts_type_name_str(&ext.type_name);
                let base_args: Vec<TypeId> = ext
                    .type_arguments
                    .as_ref()
                    .map(|ta| {
                        ta.params
                            .iter()
                            .map(|p| self.lower_type(p, &type_params, Some(placeholder), depth + 1))
                            .collect()
                    })
                    .unwrap_or_default();
                let base_ty = self.resolve_named_type(&base_name, &base_args, depth + 1);
                self.extract_object_fields(base_ty, &mut fields, &mut open);
            }

            // Collect members from this interface declaration block.
            for sig in &decl.body.body {
                match sig {
                    TSSignature::TSIndexSignature(_) => {
                        open = true;
                    }
                    TSSignature::TSPropertySignature(prop) => {
                        let Some(k) = static_property_key(&prop.key) else {
                            continue;
                        };
                        let mut fty = match &prop.type_annotation {
                            Some(ann) => self.lower_type(
                                &ann.type_annotation,
                                &type_params,
                                Some(placeholder),
                                depth + 1,
                            ),
                            None => self.solver.as_ref().arena.dynamic(),
                        };
                        if prop.optional {
                            let undef = self.solver.as_ref().arena.undefined();
                            fty = self.solver.as_mut().arena.union(vec![fty, undef]);
                        }
                        fields.insert(k, fty);
                    }
                    TSSignature::TSMethodSignature(method) => {
                        let Some(k) = static_property_key(&method.key) else {
                            continue;
                        };
                        match method.kind {
                            TSMethodSignatureKind::Get => {
                                let ret = match &method.return_type {
                                    Some(ann) => self.lower_type(
                                        &ann.type_annotation,
                                        &type_params,
                                        Some(placeholder),
                                        depth + 1,
                                    ),
                                    None => self.solver.as_ref().arena.dynamic(),
                                };
                                fields.insert(k, ret);
                            }
                            TSMethodSignatureKind::Set => {}
                            TSMethodSignatureKind::Method => {
                                let mut inner_tp = type_params.clone();
                                if let Some(tp) = &method.type_parameters
                                    && !tp.params.is_empty()
                                {
                                    self.bind_type_params(tp, self.base_level + 1, &mut inner_tp);
                                }
                                let (params, rest) = self.lower_formal_params(
                                    &method.params,
                                    &inner_tp,
                                    Some(placeholder),
                                    depth + 1,
                                );
                                let ret = match &method.return_type {
                                    Some(ann) => self.lower_type(
                                        &ann.type_annotation,
                                        &inner_tp,
                                        Some(placeholder),
                                        depth + 1,
                                    ),
                                    None => self.solver.as_ref().arena.dynamic(),
                                };
                                method_groups
                                    .entry(k)
                                    .or_default()
                                    .push((params, rest, ret));
                            }
                        }
                    }
                    TSSignature::TSCallSignatureDeclaration(call) => {
                        let mut inner_tp = type_params.clone();
                        if let Some(tp) = &call.type_parameters
                            && !tp.params.is_empty()
                        {
                            self.bind_type_params(tp, self.base_level + 1, &mut inner_tp);
                        }
                        let (params, rest) = self.lower_formal_params(
                            &call.params,
                            &inner_tp,
                            Some(placeholder),
                            depth + 1,
                        );
                        let ret = match &call.return_type {
                            Some(ann) => self.lower_type(
                                &ann.type_annotation,
                                &inner_tp,
                                Some(placeholder),
                                depth + 1,
                            ),
                            None => self.solver.as_ref().arena.dynamic(),
                        };
                        call_sigs.push((params, rest, ret));
                    }
                    TSSignature::TSConstructSignatureDeclaration(ctor) => {
                        let mut inner_tp = type_params.clone();
                        if let Some(tp) = &ctor.type_parameters
                            && !tp.params.is_empty()
                        {
                            self.bind_type_params(tp, self.base_level + 1, &mut inner_tp);
                        }
                        let (params, rest) = self.lower_formal_params(
                            &ctor.params,
                            &inner_tp,
                            Some(placeholder),
                            depth + 1,
                        );
                        let ret = match &ctor.return_type {
                            Some(ann) => self.lower_type(
                                &ann.type_annotation,
                                &inner_tp,
                                Some(placeholder),
                                depth + 1,
                            ),
                            None => self.solver.as_ref().arena.dynamic(),
                        };
                        call_sigs.push((params, rest, ret));
                    }
                }
            }
        }

        for (k, sigs) in method_groups {
            let fn_ty = self.merge_func_signatures(&sigs);
            fields.insert(k, fn_ty);
        }

        let cid = self.class_ids.get(name).copied();
        let obj_ty = if let Some(cid) = cid {
            self.solver
                .as_mut()
                .arena
                .class_instance_open(fields, cid, open)
        } else {
            self.solver.as_mut().arena.object(fields, open)
        };
        let body_ty = if call_sigs.is_empty() {
            obj_ty
        } else {
            let fn_ty = self.merge_func_signatures(&call_sigs);
            self.solver.as_mut().arena.inter(vec![fn_ty, obj_ty])
        };

        let (_, _, was_cyclic) = self.in_progress.remove(&key).expect("in_progress balanced");

        let final_ty = if was_cyclic {
            self.solver
                .as_mut()
                .arena
                .var_mut(var_id)
                .lower_bounds
                .push(body_ty);
            placeholder
        } else {
            body_ty
        };

        self.type_cache.insert(key, final_ty);
        final_ty
    }

    fn lower_type_alias_named(&mut self, name: &str, args: &[TypeId], depth: u32) -> TypeId {
        let key = (name.to_string(), args.to_vec());
        if let Some(&cached) = self.type_cache.get(&key) {
            return cached;
        }
        if let Some(entry) = self.in_progress.get_mut(&key) {
            entry.2 = true;
            return entry.1;
        }

        let Some(&alias) = self.type_aliases.get(name) else {
            return self.solver.as_ref().arena.dynamic();
        };

        let (var_id, placeholder) = self
            .solver
            .as_mut()
            .arena
            .fresh_var(self.base_level, Span::default());
        self.in_progress
            .insert(key.clone(), (var_id, placeholder, false));

        let mut type_params = HashMap::new();
        if let Some(tp) = &alias.type_parameters {
            for (idx, param) in tp.params.iter().enumerate() {
                let bound = args.get(idx).copied().unwrap_or_else(|| {
                    if let Some(default_ty) = &param.default {
                        self.lower_type(default_ty, &type_params, None, depth + 1)
                    } else {
                        self.solver.as_ref().arena.unknown()
                    }
                });
                type_params.insert(param.name.name.as_str().to_string(), bound);
            }
        }

        let body_ty = self.lower_type(&alias.type_annotation, &type_params, None, depth + 1);
        let (_, _, was_cyclic) = self.in_progress.remove(&key).expect("in_progress balanced");

        let final_ty = if was_cyclic {
            self.solver
                .as_mut()
                .arena
                .var_mut(var_id)
                .lower_bounds
                .push(body_ty);
            placeholder
        } else {
            body_ty
        };

        self.type_cache.insert(key, final_ty);
        final_ty
    }

    fn lower_class_instance_type(&mut self, name: &str, args: &[TypeId], depth: u32) -> TypeId {
        let key = (format!("class:{name}"), args.to_vec());
        if let Some(&cached) = self.type_cache.get(&key) {
            return cached;
        }
        if let Some(entry) = self.in_progress.get_mut(&key) {
            entry.2 = true;
            return entry.1;
        }

        let Some(&cls) = self.classes_ast.get(name) else {
            return self.solver.as_ref().arena.dynamic();
        };
        let cid = self.class_ids.get(name).copied();

        let (var_id, placeholder) = self
            .solver
            .as_mut()
            .arena
            .fresh_var(self.base_level, Span::default());
        self.in_progress
            .insert(key.clone(), (var_id, placeholder, false));

        let mut type_params = HashMap::new();
        if let Some(tp) = &cls.type_parameters {
            for (idx, param) in tp.params.iter().enumerate() {
                let bound = args.get(idx).copied().unwrap_or_else(|| {
                    if let Some(default_ty) = &param.default {
                        self.lower_type(default_ty, &type_params, Some(placeholder), depth + 1)
                    } else {
                        self.solver.as_ref().arena.unknown()
                    }
                });
                type_params.insert(param.name.name.as_str().to_string(), bound);
            }
        }

        let mut fields = BTreeMap::new();
        let mut open = false;
        if let Some(h) = &cls.heritage
            && let Expression::Identifier(sup_id) = &h.expression
        {
            let sup_ty = self.resolve_named_type(sup_id.name.as_str(), &[], depth + 1);
            self.extract_object_fields(sup_ty, &mut fields, &mut open);
        }

        let mut method_overloads: BTreeMap<String, Vec<&'a Function<'a>>> = BTreeMap::new();
        for elem in &cls.body.body {
            match elem {
                ClassElement::TSIndexSignature(_) => open = true,
                ClassElement::PropertyDefinition(prop) if !prop.r#static => {
                    if let Some(k) = static_property_key(&prop.key) {
                        let mut fty = match &prop.type_annotation {
                            Some(ann) => self.lower_type(
                                &ann.type_annotation,
                                &type_params,
                                Some(placeholder),
                                depth + 1,
                            ),
                            None => self.solver.as_ref().arena.dynamic(),
                        };
                        if prop.optional {
                            let undef = self.solver.as_ref().arena.undefined();
                            fty = self.solver.as_mut().arena.union(vec![fty, undef]);
                        }
                        fields.insert(k, fty);
                    }
                }
                ClassElement::AccessorProperty(acc) if !acc.r#static => {
                    if let Some(k) = static_property_key(&acc.key) {
                        let fty = match &acc.type_annotation {
                            Some(ann) => self.lower_type(
                                &ann.type_annotation,
                                &type_params,
                                Some(placeholder),
                                depth + 1,
                            ),
                            None => self.solver.as_ref().arena.dynamic(),
                        };
                        fields.insert(k, fty);
                    }
                }
                ClassElement::MethodDefinition(method) if !method.r#static => match method.kind {
                    MethodDefinitionKind::Get => {
                        if let Some(k) = static_property_key(&method.key) {
                            let ret = match &method.value.return_type {
                                Some(ann) => self.lower_type(
                                    &ann.type_annotation,
                                    &type_params,
                                    Some(placeholder),
                                    depth + 1,
                                ),
                                None => self.solver.as_ref().arena.dynamic(),
                            };
                            fields.insert(k, ret);
                        }
                    }
                    MethodDefinitionKind::Method => {
                        if let Some(k) = static_property_key(&method.key) {
                            method_overloads.entry(k).or_default().push(&method.value);
                        }
                    }
                    _ => {}
                },
                _ => {}
            }
        }
        for (k, funcs) in method_overloads {
            let fn_ty = self.lower_method_overloads(&funcs, &type_params, Some(placeholder));
            fields.insert(k, fn_ty);
        }

        let body_ty = if let Some(cid) = cid {
            self.solver
                .as_mut()
                .arena
                .class_instance_open(fields, cid, open)
        } else {
            self.solver.as_mut().arena.object(fields, open)
        };

        let (_, _, was_cyclic) = self.in_progress.remove(&key).expect("in_progress balanced");

        let final_ty = if was_cyclic {
            self.solver
                .as_mut()
                .arena
                .var_mut(var_id)
                .lower_bounds
                .push(body_ty);
            placeholder
        } else {
            body_ty
        };

        self.type_cache.insert(key, final_ty);
        final_ty
    }

    fn synthesize_builtin_type_ref(&mut self, name: &str, args: &[TypeId]) -> Option<TypeId> {
        let num = self.solver.as_ref().arena.number();
        let str_ty = self.solver.as_ref().arena.string();
        let bool_ty = self.solver.as_ref().arena.boolean();
        let undef = self.solver.as_ref().arena.undefined();
        let unk = self.solver.as_ref().arena.unknown();
        match name {
            "Map" | "ReadonlyMap" => {
                let k = args.first().copied().unwrap_or(unk);
                let v = args.get(1).copied().unwrap_or(unk);
                let v_or_undef = self.solver.as_mut().arena.union(vec![v, undef]);
                let mut fields = BTreeMap::new();
                fields.insert("size".to_string(), num);
                fields.insert(
                    "get".to_string(),
                    self.solver.as_mut().arena.func(vec![k], v_or_undef),
                );
                fields.insert(
                    "has".to_string(),
                    self.solver.as_mut().arena.func(vec![k], bool_ty),
                );
                fields.insert(
                    "delete".to_string(),
                    self.solver.as_mut().arena.func(vec![k], bool_ty),
                );
                fields.insert(
                    "clear".to_string(),
                    self.solver.as_mut().arena.func(vec![], undef),
                );
                fields.insert(
                    "set".to_string(),
                    self.solver.as_mut().arena.func(vec![k, v], unk),
                );
                Some(self.solver.as_mut().arena.object(fields, true))
            }
            "Set" | "ReadonlySet" => {
                let v = args.first().copied().unwrap_or(unk);
                let mut fields = BTreeMap::new();
                fields.insert("size".to_string(), num);
                fields.insert(
                    "has".to_string(),
                    self.solver.as_mut().arena.func(vec![v], bool_ty),
                );
                fields.insert(
                    "delete".to_string(),
                    self.solver.as_mut().arena.func(vec![v], bool_ty),
                );
                fields.insert(
                    "clear".to_string(),
                    self.solver.as_mut().arena.func(vec![], undef),
                );
                fields.insert(
                    "add".to_string(),
                    self.solver.as_mut().arena.func(vec![v], unk),
                );
                Some(self.solver.as_mut().arena.object(fields, true))
            }
            "Date" => {
                let mut fields = BTreeMap::new();
                fields.insert(
                    "getTime".to_string(),
                    self.solver.as_mut().arena.func(vec![], num),
                );
                fields.insert(
                    "toISOString".to_string(),
                    self.solver.as_mut().arena.func(vec![], str_ty),
                );
                fields.insert(
                    "toString".to_string(),
                    self.solver.as_mut().arena.func(vec![], str_ty),
                );
                Some(self.solver.as_mut().arena.object(fields, true))
            }
            "RegExp" => {
                let mut fields = BTreeMap::new();
                fields.insert("source".to_string(), str_ty);
                fields.insert("flags".to_string(), str_ty);
                fields.insert(
                    "test".to_string(),
                    self.solver.as_mut().arena.func(vec![str_ty], bool_ty),
                );
                Some(self.solver.as_mut().arena.object(fields, true))
            }
            "Error" => {
                let mut fields = BTreeMap::new();
                fields.insert("name".to_string(), str_ty);
                fields.insert("message".to_string(), str_ty);
                fields.insert(
                    "stack".to_string(),
                    self.solver.as_mut().arena.union(vec![str_ty, undef]),
                );
                Some(self.solver.as_mut().arena.object(fields, true))
            }
            "Uint8Array" | "Uint16Array" | "Uint32Array" | "Int8Array" | "Int16Array"
            | "Int32Array" | "Float32Array" | "Float64Array" | "Uint8ClampedArray" => {
                Some(self.solver.as_mut().arena.array(num))
            }
            "ArrayBuffer" | "SharedArrayBuffer" => {
                let mut fields = BTreeMap::new();
                fields.insert("byteLength".to_string(), num);
                Some(self.solver.as_mut().arena.object(fields, true))
            }
            _ => None,
        }
    }

    fn extract_object_fields(
        &self,
        ty: TypeId,
        out: &mut BTreeMap<String, TypeId>,
        open: &mut bool,
    ) {
        let mut visited = BTreeSet::new();
        self.extract_object_fields_rec(ty, out, open, &mut visited);
    }

    fn extract_object_fields_rec(
        &self,
        ty: TypeId,
        out: &mut BTreeMap<String, TypeId>,
        open: &mut bool,
        visited: &mut BTreeSet<TypeId>,
    ) {
        if !visited.insert(ty) {
            return;
        }
        match self.solver.as_ref().arena.get(ty) {
            TypeData::Object {
                fields,
                open: obj_open,
                ..
            } => {
                *open |= *obj_open;
                for (k, &v) in fields {
                    out.insert(k.clone(), v);
                }
            }
            TypeData::Inter(ms) => {
                for &m in ms {
                    self.extract_object_fields_rec(m, out, open, visited);
                }
            }
            TypeData::Var(v) => {
                for &lb in &self.solver.as_ref().arena.var(*v).lower_bounds {
                    self.extract_object_fields_rec(lb, out, open, visited);
                }
            }
            TypeData::Dynamic => {
                *open = true;
            }
            _ => {}
        }
    }

    fn merge_intersection_members(&mut self, members: &[TypeId]) -> TypeId {
        let mut obj_fields = BTreeMap::new();
        let mut obj_open = false;
        let mut has_obj = false;
        let mut class_id = None;
        let mut others = Vec::new();

        for &m in members {
            match self.solver.as_ref().arena.get(m).clone() {
                TypeData::Object {
                    fields,
                    open,
                    class_id: cid,
                } => {
                    has_obj = true;
                    obj_open |= open;
                    if class_id.is_none() {
                        class_id = cid;
                    }
                    for (k, v) in fields {
                        obj_fields.insert(k, v);
                    }
                }
                _ => {
                    if !others.contains(&m) {
                        others.push(m);
                    }
                }
            }
        }

        if has_obj {
            let merged_obj = if let Some(cid) = class_id {
                self.solver
                    .as_mut()
                    .arena
                    .class_instance_open(obj_fields, cid, obj_open)
            } else {
                self.solver.as_mut().arena.object(obj_fields, obj_open)
            };
            others.push(merged_obj);
        }

        self.solver.as_mut().arena.inter(others)
    }

    fn merge_value_types(&mut self, a: TypeId, b: TypeId) -> TypeId {
        self.merge_intersection_members(&[a, b])
    }

    fn make_partial(&mut self, ty: TypeId) -> TypeId {
        let TypeData::Object {
            fields,
            open,
            class_id,
        } = self.solver.as_ref().arena.get(ty).clone()
        else {
            return ty;
        };
        let undef = self.solver.as_ref().arena.undefined();
        let mut new_fields = BTreeMap::new();
        for (k, v) in fields {
            let opt = self.solver.as_mut().arena.union(vec![v, undef]);
            new_fields.insert(k, opt);
        }
        if let Some(cid) = class_id {
            self.solver
                .as_mut()
                .arena
                .class_instance_open(new_fields, cid, open)
        } else {
            self.solver.as_mut().arena.object(new_fields, open)
        }
    }

    fn strip_nullish(&mut self, ty: TypeId) -> TypeId {
        match self.solver.as_ref().arena.get(ty).clone() {
            TypeData::Union(ms) => {
                let kept: Vec<TypeId> = ms
                    .into_iter()
                    .filter(|&m| {
                        !matches!(
                            self.solver.as_ref().arena.get(m),
                            TypeData::Prim(
                                jscheck_types::Prim::Null | jscheck_types::Prim::Undefined
                            )
                        )
                    })
                    .collect();
                if kept.is_empty() {
                    self.solver.as_ref().arena.never()
                } else {
                    self.solver.as_mut().arena.union(kept)
                }
            }
            _ => ty,
        }
    }

    fn type_has_higher_level_var(&self, ty: TypeId, level: u32) -> bool {
        self.solver.as_ref().arena.type_level(ty) > level
    }
}

fn to_span(s: oxc_span::Span) -> Span {
    Span::new(s.start, s.end)
}

fn ts_type_name_str(name: &TSTypeName<'_>) -> String {
    match name {
        TSTypeName::IdentifierReference(id) => id.name.as_str().to_string(),
        TSTypeName::QualifiedName(q) => {
            format!("{}.{}", ts_type_name_str(&q.left), q.right.name.as_str())
        }
        TSTypeName::ThisExpression(_) => "this".to_string(),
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

fn module_export_name_str(name: &ModuleExportName<'_>) -> Option<String> {
    match name {
        ModuleExportName::IdentifierName(id) => Some(id.name.as_str().to_string()),
        ModuleExportName::IdentifierReference(id) => Some(id.name.as_str().to_string()),
        ModuleExportName::StringLiteral(s) => s.value.as_str().map(str::to_string),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analyze_module_with_imports;

    fn binding_type(res: &crate::AnalysisResult, name: &str) -> String {
        res.bindings
            .iter()
            .find(|b| b.name == name)
            .map(|b| b.inferred_type.clone())
            .unwrap_or_else(|| panic!("binding `{name}` not found in {:?}", res.bindings))
    }

    #[test]
    fn lowers_dts_generics_interfaces_classes_namespaces_and_overloads() {
        let dts = r#"
export interface BaseEntity {
    id: number;
}

export interface User extends BaseEntity {
    name: string;
    email?: string;
}

export function wrap<T>(value: T): T[];
export function getUser(id: number): User;
export function parse(input: string): number;
export function parse(input: number): string;

export declare class Store<T> {
    constructor(initial: T);
    value: T;
    get(): T;
    static version: string;
}

export declare namespace MathExt {
    export function clamp(x: number, lo: number, hi: number): number;
    export const TAU: number;
}
"#;
        let summary = analyze_dts_source(dts, "lib.d.ts");
        assert!(summary.export_span("wrap").is_some());
        assert!(summary.export_span("Store").is_some());

        let js = r#"
import { wrap, getUser, parse, Store, MathExt } from "./lib";

const a = wrap("hello");
const b = wrap(42);
const u = getUser(1);
const userId = u.id;
const userName = u.name;
const p = parse("10");

const s1 = new Store("abc");
const v1 = s1.get();
const s2 = new Store(99);
const v2 = s2.get();
const ver = Store.version;

const c = MathExt.clamp(5, 0, 10);
const tau = MathExt.TAU;
"#;
        let mut imports = HashMap::new();
        imports.insert("./lib".to_string(), &summary);
        let (res, _) = analyze_module_with_imports(js, "app.js", &imports, false);
        assert!(
            res.diagnostics.is_empty(),
            "unexpected diagnostics: {:?}",
            res.diagnostics
        );
        assert_eq!(binding_type(&res, "a"), "string[]");
        assert_eq!(binding_type(&res, "b"), "number[]");
        assert_eq!(binding_type(&res, "userId"), "number");
        assert_eq!(binding_type(&res, "userName"), "string");
        assert_eq!(binding_type(&res, "p"), "number | string");
        assert_eq!(binding_type(&res, "v1"), "string");
        assert_eq!(binding_type(&res, "v2"), "number");
        assert_eq!(binding_type(&res, "ver"), "string");
        assert_eq!(binding_type(&res, "c"), "number");
        assert_eq!(binding_type(&res, "tau"), "number");
    }

    #[test]
    fn terminates_safely_on_recursive_dts_interfaces_and_exotic_types() {
        let dts = r#"
export interface TreeNode {
    label: string;
    parent: TreeNode | null;
    children: TreeNode[];
}

export type DeepPartial<T> = T extends object ? { [K in keyof T]?: DeepPartial<T[K]> } : T;
export type JsonValue = string | number | boolean | null | JsonValue[] | { [k: string]: JsonValue };

export function rootNode(): TreeNode;
export function exotic(x: DeepPartial<TreeNode>): JsonValue;
"#;
        let summary = analyze_dts_source(dts, "tree.d.ts");
        let js = r#"
import { rootNode, exotic } from "./tree";

const r = rootNode();
const lbl = r.label;
const kids = r.children;
const ex = exotic({ label: "ok" });
"#;
        let mut imports = HashMap::new();
        imports.insert("./tree".to_string(), &summary);
        let (res, _) = analyze_module_with_imports(js, "use_tree.js", &imports, false);
        assert!(
            res.diagnostics.is_empty(),
            "unexpected diagnostics: {:?}",
            res.diagnostics
        );
        assert_eq!(binding_type(&res, "lbl"), "string");
        assert!(!binding_type(&res, "kids").is_empty());
        assert!(!binding_type(&res, "ex").is_empty());
    }

    #[test]
    fn supports_ambient_dts_declaration_merging_and_lib_dom_style_ctors() {
        let dts = r#"
interface MyWidget {
    width: number;
}
interface MyWidget {
    height: number;
    render(): void;
}
declare var MyWidget: {
    prototype: MyWidget;
    new (w: number, h: number): MyWidget;
    readonly defaultWidth: number;
};
declare function makeWidget(): MyWidget;
"#;
        let summary = analyze_dts_source(dts, "globals.d.ts");
        assert!(summary.global_span("MyWidget").is_some());
        assert!(summary.global_span("makeWidget").is_some());

        let html = r#"<!doctype html>
<script src="./globals.d.ts"></script>
<script>
const w = new MyWidget(100, 200);
const area = w.width * w.height;
const dw = MyWidget.defaultWidth;
const w2 = makeWidget();
const h2 = w2.height;
</script>
"#;
        let mut ext = HashMap::new();
        ext.insert("./globals.d.ts".to_string(), &summary);
        let empty = HashMap::new();
        let res = crate::analyze_html_with_deps(html, &ext, &empty);
        assert!(
            res.diagnostics.is_empty(),
            "unexpected diagnostics: {:?}",
            res.diagnostics
        );
        assert_eq!(binding_type(&res, "area"), "number");
        assert_eq!(binding_type(&res, "dw"), "number");
        assert_eq!(binding_type(&res, "h2"), "number");
    }

    #[test]
    fn catches_provable_runtime_crash_from_dts_signature() {
        let dts = r#"
export const PORT: number;
export function getName(): string;
"#;
        let summary = analyze_dts_source(dts, "cfg.d.ts");
        let js = r#"
import { PORT } from "./cfg";
PORT();
"#;
        let mut imports = HashMap::new();
        imports.insert("./cfg".to_string(), &summary);
        let (res, _) = analyze_module_with_imports(js, "bad.js", &imports, false);
        assert_eq!(res.diagnostics.len(), 1);
        assert!(
            res.diagnostics[0]
                .message
                .contains("cannot call value of type `number`"),
            "got: {:?}",
            res.diagnostics
        );
    }

    #[test]
    fn lowers_standalone_ts_type_expressions_for_jsdoc() {
        let mut solver = Solver::new();
        let aliases = BTreeMap::new();
        let classes = HashMap::new();
        let ty = lower_ts_type_str(
            &mut solver,
            "{ id: number, tags: string[] } | null",
            0,
            &aliases,
            &classes,
        )
        .expect("expected lowered type");
        let rendered = jscheck_types::format_type(&solver.arena, ty);
        assert_eq!(rendered, "null | { id: number, tags: string[] }");
    }
}
