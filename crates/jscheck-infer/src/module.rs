//! Compact per-file module/script export summaries and static dependency extraction.
//!
//! # Attribution
//! - Compact per-file export summaries with signature-based incremental invalidation follow
//!   the **Types-First / Module Signature** architecture pioneered by Flow (Meta).
//!   See `docs/REFERENCES.md`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use jscheck_types::{
    ClassId, GraftMap, GuardKind, Polarity, Solver, Span, TypeScheme, format_type_with_polarity,
};
use oxc_allocator::Allocator;
use oxc_ast::ast::{Expression, ImportDeclarationSpecifier, ModuleExportName, Statement};
use oxc_parser::Parser;

use crate::frontend::source_type_for_filename;
use crate::infer::{BindingEntry, ClassMeta};

/// Summary of which exported symbols changed between an old and new [`ModuleSummary`].
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ChangedExports {
    /// Specific export names (including `"default"`) that were added, removed, or changed.
    pub names: BTreeSet<String>,
    /// True if classic top-level `globals` changed (affects classic `<script src>` / ambient `.d.ts`).
    pub globals_changed: bool,
    /// True if `open_proto_classes` changed (affects all importers, including side-effect imports).
    pub open_proto_changed: bool,
}

impl ChangedExports {
    pub fn is_empty(&self) -> bool {
        self.names.is_empty() && !self.globals_changed && !self.open_proto_changed
    }
}

/// Which exports a file consumes from a single dependency specifier.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ImportedNames {
    /// Specific imported export names (including `"default"` for default imports).
    pub names: BTreeSet<String>,
    /// True for `import * as ns`, `export * from`, CommonJS `require(...)`, classic HTML
    /// `<script src>`, or ambient `.d.ts` globals — sensitive to any export addition/change/removal.
    pub wildcard: bool,
}

impl ImportedNames {
    pub fn wildcard() -> Self {
        Self {
            names: BTreeSet::new(),
            wildcard: true,
        }
    }

    pub fn merge(&mut self, other: Self) {
        self.wildcard |= other.wildcard;
        self.names.extend(other.names);
    }

    /// Returns `true` if a file with this import usage must be invalidated when `changed` occurs.
    pub fn is_affected_by(&self, changed: &ChangedExports) -> bool {
        if changed.open_proto_changed {
            return true;
        }
        if self.wildcard {
            return changed.globals_changed || !changed.names.is_empty();
        }
        !self.names.is_disjoint(&changed.names)
    }
}

/// Compact, self-contained, lifetime-free export summary for a JS module or classic script.
///
/// Only the reachable type/constraint subgraph from this file's exports and top-level
/// script declarations is retained. Consumers graft this summary losslessly into their own
/// [`Solver`], preserving full Simple-sub polymorphism across file boundaries.
#[derive(Clone, Debug, Default)]
pub struct ModuleSummary {
    pub(crate) solver: Solver,
    /// ESM named exports (`export const/function/class`, `export { a, b as c }`, re-exports).
    pub(crate) named: BTreeMap<String, BindingEntry>,
    /// ESM `export default ...` or CJS `module.exports = ...`.
    pub(crate) default: Option<BindingEntry>,
    /// CJS `exports.foo = ...` / `module.exports.foo = ...`.
    pub(crate) cjs_named: BTreeMap<String, BindingEntry>,
    /// Top-level user declarations for classic `<script src="...">` document-scope sharing.
    pub(crate) globals: BTreeMap<String, BindingEntry>,
    /// Exported / top-level nominal classes mapped to their `ClassId` inside `self.solver`.
    pub(crate) classes: BTreeMap<String, ClassId>,
    /// Optional nominal class ID for the default export (`export default class Foo {}`).
    pub(crate) default_class: Option<ClassId>,
    /// Constructor/prototype metadata for classes retained in this summary.
    pub(crate) class_meta: BTreeMap<ClassId, ClassMeta>,
    /// Auto-inferred exported type-guard predicate functions (`export const isStr = x => typeof x === "string"`).
    pub(crate) exported_predicates: BTreeMap<String, (usize, GuardKind)>,
    /// Class names whose `.prototype` was dynamically mutated in this module or a dependency
    /// (e.g. `Object.setPrototypeOf(Node.prototype, ...)` or `Cls.prototype[k] = ...`).
    pub(crate) open_proto_classes: BTreeSet<String>,
    /// Declaration byte spans of exported names (and `"default"`) in the defining file.
    pub export_spans: BTreeMap<String, Span>,
    /// Declaration byte spans of top-level classic script globals in the defining file.
    pub global_spans: BTreeMap<String, Span>,
    /// Leading JSDoc Markdown documentation for exported symbols (including `"default"`).
    pub export_docs: BTreeMap<String, String>,
    /// Leading JSDoc Markdown documentation for top-level classic script / ambient globals.
    pub global_docs: BTreeMap<String, String>,
    /// Deterministic structural signature of all exported and global types.
    ///
    /// When a file is re-analyzed after an edit and `fingerprint` is unchanged, dependent
    /// files do not need to be re-analyzed.
    pub fingerprint: String,
    /// Per-export structural fingerprints keyed by export name (including `"default"`),
    /// enabling fine-grained invalidation of only importers that consume changed names.
    pub export_fingerprints: BTreeMap<String, String>,
    /// Fingerprint of top-level classic `<script>` / ambient `.d.ts` globals.
    pub globals_fingerprint: String,
    /// Fingerprint of dynamically extended prototype classes (`open_proto_classes`).
    pub open_proto_fingerprint: String,
}

impl ModuleSummary {
    /// Extract a compacted, self-contained [`ModuleSummary`] from a completed analysis solver.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn compact_from(
        src_solver: &Solver,
        named: &BTreeMap<String, BindingEntry>,
        default: Option<BindingEntry>,
        cjs_named: &BTreeMap<String, BindingEntry>,
        globals: &BTreeMap<String, BindingEntry>,
        classes: &BTreeMap<String, ClassId>,
        default_class: Option<ClassId>,
        src_class_meta: &std::collections::HashMap<ClassId, ClassMeta>,
        src_predicates: &BTreeMap<String, (usize, GuardKind)>,
        open_proto_classes: BTreeSet<String>,
        export_spans: BTreeMap<String, Span>,
        global_spans: BTreeMap<String, Span>,
    ) -> Self {
        let mut solver = Solver::new();
        let mut map = GraftMap::new();

        let graft_entry = |dst: &mut Solver, map: &mut GraftMap, entry: BindingEntry| match entry {
            BindingEntry::Mono(ty) => BindingEntry::Mono(dst.graft_type(src_solver, ty, map, true)),
            BindingEntry::Poly(scheme) => BindingEntry::Poly(TypeScheme {
                level: scheme.level,
                body: dst.graft_type(src_solver, scheme.body, map, true),
            }),
        };

        let mut out_named = BTreeMap::new();
        for (k, &v) in named {
            out_named.insert(k.clone(), graft_entry(&mut solver, &mut map, v));
        }

        let out_default = default.map(|v| graft_entry(&mut solver, &mut map, v));

        let mut out_cjs_named = BTreeMap::new();
        for (k, &v) in cjs_named {
            out_cjs_named.insert(k.clone(), graft_entry(&mut solver, &mut map, v));
        }

        let mut out_globals = BTreeMap::new();
        for (k, &v) in globals {
            out_globals.insert(k.clone(), graft_entry(&mut solver, &mut map, v));
        }

        let mut out_classes = BTreeMap::new();
        let mut out_class_meta = BTreeMap::new();

        let mut copy_class = |cid: ClassId| -> ClassId {
            let mapped_cid = solver.graft_class(src_solver, cid, &mut map);
            if !out_class_meta.contains_key(&mapped_cid)
                && let Some(meta) = src_class_meta.get(&cid)
            {
                let ctor_body =
                    solver.graft_type(src_solver, meta.ctor_scheme.body, &mut map, true);
                let mut proto_fields = BTreeMap::new();
                for (fk, &fv) in &meta.proto_fields {
                    proto_fields.insert(
                        fk.clone(),
                        solver.graft_type(src_solver, fv, &mut map, true),
                    );
                }
                out_class_meta.insert(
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
        };

        for (name, &cid) in classes {
            let mapped = copy_class(cid);
            out_classes.insert(name.clone(), mapped);
        }
        let out_default_class = default_class.map(copy_class);

        solver.finish_graft(src_solver, &mut map, true);

        let mut out_predicates = BTreeMap::new();
        for (name, (param_idx, guard)) in src_predicates {
            out_predicates.insert(
                name.clone(),
                (*param_idx, solver.graft_guard(src_solver, guard, &mut map)),
            );
        }

        for cls_name in &open_proto_classes {
            solver.mark_class_proto_open(cls_name.clone());
        }

        let mut fingerprint = compute_fingerprint(
            &solver,
            &out_named,
            out_default,
            &out_cjs_named,
            &out_globals,
            &out_classes,
        );
        for (name, (pidx, g)) in &out_predicates {
            let _ = writeln!(fingerprint, "pred:{name}={pidx}:{g:?}");
        }
        for cls_name in &open_proto_classes {
            let _ = writeln!(fingerprint, "open_proto:{cls_name}");
        }

        let (export_fingerprints, globals_fingerprint, open_proto_fingerprint) =
            compute_export_fingerprints(
                &solver,
                &out_named,
                out_default,
                &out_cjs_named,
                &out_globals,
                &out_classes,
                out_default_class,
                &out_predicates,
                &open_proto_classes,
            );

        Self {
            solver,
            named: out_named,
            default: out_default,
            cjs_named: out_cjs_named,
            globals: out_globals,
            classes: out_classes,
            default_class: out_default_class,
            class_meta: out_class_meta,
            exported_predicates: out_predicates,
            open_proto_classes,
            export_spans,
            global_spans,
            export_docs: BTreeMap::new(),
            global_docs: BTreeMap::new(),
            fingerprint,
            export_fingerprints,
            globals_fingerprint,
            open_proto_fingerprint,
        }
    }

    /// Compute the exact set of exports and file-wide side effects that changed between `self`
    /// (old summary) and `new` (updated summary).
    pub fn changed_exports(&self, new: &ModuleSummary) -> ChangedExports {
        let mut changed = ChangedExports {
            names: BTreeSet::new(),
            globals_changed: self.globals_fingerprint != new.globals_fingerprint,
            open_proto_changed: self.open_proto_fingerprint != new.open_proto_fingerprint,
        };
        for (name, old_fp) in &self.export_fingerprints {
            if new.export_fingerprints.get(name) != Some(old_fp) {
                changed.names.insert(name.clone());
            }
        }
        for name in new.export_fingerprints.keys() {
            if !self.export_fingerprints.contains_key(name) {
                changed.names.insert(name.clone());
            }
        }
        changed
    }

    /// Look up the declaration span of an exported symbol (including `"default"`).
    pub fn export_span(&self, name: &str) -> Option<Span> {
        self.export_spans.get(name).copied()
    }

    /// Look up the declaration span of a top-level classic script global.
    pub fn global_span(&self, name: &str) -> Option<Span> {
        self.global_spans.get(name).copied()
    }

    /// Look up leading JSDoc Markdown documentation for an exported symbol.
    pub fn export_doc(&self, name: &str) -> Option<&str> {
        self.export_docs.get(name).map(String::as_str)
    }

    /// Look up leading JSDoc Markdown documentation for a classic script or ambient global.
    pub fn global_doc(&self, name: &str) -> Option<&str> {
        self.global_docs.get(name).map(String::as_str)
    }

    /// Names of ESM named exports captured in this summary.
    pub fn named_export_names(&self) -> Vec<&str> {
        self.named.keys().map(String::as_str).collect()
    }

    /// Whether this summary has a default or `module.exports` export.
    pub fn has_default_export(&self) -> bool {
        self.default.is_some()
    }

    /// Names of classic top-level script globals captured in this summary.
    pub fn global_names(&self) -> Vec<&str> {
        self.globals.keys().map(String::as_str).collect()
    }

    /// Returns `true` if this summary exposes ambient global declarations (e.g. from a
    /// script-mode `.d.ts` file or `declare global { ... }` block).
    pub fn has_ambient_globals(&self) -> bool {
        !self.globals.is_empty()
    }
}

fn format_entry(solver: &Solver, entry: BindingEntry) -> String {
    let ty = match entry {
        BindingEntry::Mono(t) => t,
        BindingEntry::Poly(s) => s.body,
    };
    format_type_with_polarity(&solver.arena, ty, Polarity::Positive)
}

fn compute_fingerprint(
    solver: &Solver,
    named: &BTreeMap<String, BindingEntry>,
    default: Option<BindingEntry>,
    cjs_named: &BTreeMap<String, BindingEntry>,
    globals: &BTreeMap<String, BindingEntry>,
    classes: &BTreeMap<String, ClassId>,
) -> String {
    let mut out = String::new();
    if let Some(def) = default {
        let _ = writeln!(out, "default={}", format_entry(solver, def));
    }
    for (k, &v) in named {
        let _ = writeln!(out, "named:{k}={}", format_entry(solver, v));
    }
    for (k, &v) in cjs_named {
        let _ = writeln!(out, "cjs:{k}={}", format_entry(solver, v));
    }
    for (k, &v) in globals {
        let _ = writeln!(out, "global:{k}={}", format_entry(solver, v));
    }
    for (k, &cid) in classes {
        let _ = writeln!(out, "class:{k}={}", solver.arena.class_def(cid).name);
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn compute_export_fingerprints(
    solver: &Solver,
    named: &BTreeMap<String, BindingEntry>,
    default: Option<BindingEntry>,
    cjs_named: &BTreeMap<String, BindingEntry>,
    globals: &BTreeMap<String, BindingEntry>,
    classes: &BTreeMap<String, ClassId>,
    default_class: Option<ClassId>,
    predicates: &BTreeMap<String, (usize, GuardKind)>,
    open_proto_classes: &BTreeSet<String>,
) -> (BTreeMap<String, String>, String, String) {
    let mut per_export: BTreeMap<String, String> = BTreeMap::new();

    if let Some(def) = default {
        let entry = per_export.entry("default".to_string()).or_default();
        let _ = writeln!(entry, "val={}", format_entry(solver, def));
    }
    if let Some(cid) = default_class {
        let entry = per_export.entry("default".to_string()).or_default();
        let _ = writeln!(entry, "cls={}", solver.arena.class_def(cid).name);
    }
    for (k, &v) in named {
        let entry = per_export.entry(k.clone()).or_default();
        let _ = writeln!(entry, "named={}", format_entry(solver, v));
    }
    for (k, &v) in cjs_named {
        let entry = per_export.entry(k.clone()).or_default();
        let _ = writeln!(entry, "cjs={}", format_entry(solver, v));
    }
    for (k, &cid) in classes {
        let entry = per_export.entry(k.clone()).or_default();
        let _ = writeln!(entry, "cls={}", solver.arena.class_def(cid).name);
    }
    for (k, (pidx, g)) in predicates {
        let entry = per_export.entry(k.clone()).or_default();
        let _ = writeln!(entry, "pred={pidx}:{g:?}");
    }

    let mut globals_fp = String::new();
    for (k, &v) in globals {
        let _ = writeln!(globals_fp, "global:{k}={}", format_entry(solver, v));
    }
    let mut open_proto_fp = String::new();
    for cls_name in open_proto_classes {
        let _ = writeln!(open_proto_fp, "open_proto:{cls_name}");
    }

    (per_export, globals_fp, open_proto_fp)
}

/// Extract all static ESM (`import ... from`, `export ... from`) and CommonJS (`require("...")`)
/// module specifiers referenced by a JavaScript source string, in deterministic order.
pub fn extract_js_specifiers(source: &str, filename: &str) -> Vec<String> {
    extract_js_import_names(source, filename)
        .into_keys()
        .collect()
}

/// Extract every static dependency specifier in `source` together with the exact exported names
/// (or wildcard/side-effect flag) consumed from that dependency.
pub fn extract_js_import_names(source: &str, filename: &str) -> BTreeMap<String, ImportedNames> {
    let allocator = Allocator::default();
    let source_type = source_type_for_filename(filename);
    let parsed = Parser::new(&allocator, source, source_type).parse();
    let mut map: BTreeMap<String, ImportedNames> = BTreeMap::new();

    for stmt in &parsed.program.body {
        collect_stmt_import_names(stmt, &mut map);
    }

    map
}

fn export_name_str(name: &ModuleExportName<'_>) -> Option<String> {
    match name {
        ModuleExportName::IdentifierName(id) => Some(id.name.as_str().to_string()),
        ModuleExportName::IdentifierReference(id) => Some(id.name.as_str().to_string()),
        ModuleExportName::StringLiteral(s) => s.value.as_str().map(str::to_string),
    }
}

fn collect_stmt_import_names(stmt: &Statement<'_>, map: &mut BTreeMap<String, ImportedNames>) {
    match stmt {
        Statement::ImportDeclaration(decl) => {
            let Some(spec) = decl.source.value.as_str() else {
                return;
            };
            let entry = map.entry(spec.to_string()).or_default();
            if let Some(specifiers) = &decl.specifiers {
                for s in specifiers {
                    match s {
                        ImportDeclarationSpecifier::ImportSpecifier(named) => {
                            if let Some(name) = export_name_str(&named.imported) {
                                entry.names.insert(name);
                            } else {
                                entry.wildcard = true;
                            }
                        }
                        ImportDeclarationSpecifier::ImportDefaultSpecifier(_) => {
                            entry.names.insert("default".to_string());
                        }
                        ImportDeclarationSpecifier::ImportNamespaceSpecifier(_) => {
                            entry.wildcard = true;
                        }
                    }
                }
            }
            // Note: side-effect `import './x'` has `specifiers == None` (empty `names`,
            // `wildcard == false`), so it is invalidated ONLY when `side_effects_changed` is true!
        }
        Statement::ExportFromDeclaration(decl) => {
            let Some(spec) = decl.source.value.as_str() else {
                return;
            };
            let entry = map.entry(spec.to_string()).or_default();
            for s in &decl.specifiers {
                if let Some(name) = export_name_str(&s.local) {
                    entry.names.insert(name);
                } else {
                    entry.wildcard = true;
                }
            }
        }
        Statement::ExportAllDeclaration(decl) => {
            if let Some(spec) = decl.source.value.as_str() {
                map.entry(spec.to_string()).or_default().wildcard = true;
            }
        }
        Statement::VariableDeclaration(decl) => {
            for d in &decl.declarations {
                if let Some(init) = &d.init {
                    collect_expr_import_names(init, map);
                }
            }
        }
        Statement::ExpressionStatement(expr_stmt) => {
            collect_expr_import_names(&expr_stmt.expression, map);
        }
        Statement::ExportDeclaration(export) => match &export.declaration {
            oxc_ast::ast::Declaration::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(init) = &d.init {
                        collect_expr_import_names(init, map);
                    }
                }
            }
            oxc_ast::ast::Declaration::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    for s in &body.statements {
                        collect_stmt_import_names(s, map);
                    }
                }
            }
            _ => {}
        },
        Statement::ExportDefaultDeclaration(export) => {
            if let Some(expr) = export.declaration.as_expression() {
                collect_expr_import_names(expr, map);
            }
        }
        Statement::BlockStatement(block) => {
            for s in &block.body {
                collect_stmt_import_names(s, map);
            }
        }
        Statement::IfStatement(if_stmt) => {
            collect_expr_import_names(&if_stmt.test, map);
            collect_stmt_import_names(&if_stmt.consequent, map);
            if let Some(alt) = &if_stmt.alternate {
                collect_stmt_import_names(alt, map);
            }
        }
        Statement::FunctionDeclaration(f) => {
            if let Some(body) = &f.body {
                for s in &body.statements {
                    collect_stmt_import_names(s, map);
                }
            }
        }
        Statement::ReturnStatement(ret) => {
            if let Some(arg) = &ret.argument {
                collect_expr_import_names(arg, map);
            }
        }
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                collect_stmt_import_names(s, map);
            }
            if let Some(handler) = &t.handler {
                for s in &handler.body.body {
                    collect_stmt_import_names(s, map);
                }
            }
            if let Some(fin) = &t.finalizer {
                for s in &fin.body {
                    collect_stmt_import_names(s, map);
                }
            }
        }
        _ => {}
    }
}

fn collect_expr_import_names(expr: &Expression<'_>, map: &mut BTreeMap<String, ImportedNames>) {
    match expr {
        Expression::CallExpression(call) => {
            if let Expression::Identifier(id) = &call.callee
                && id.name.as_str() == "require"
                && let Some(arg) = call.arguments.first().and_then(|a| a.as_expression())
                && let Expression::StringLiteral(lit) = arg
                && let Some(spec) = lit.value.as_str()
            {
                map.entry(spec.to_string()).or_default().wildcard = true;
            }
            collect_expr_import_names(&call.callee, map);
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    collect_expr_import_names(e, map);
                }
            }
        }
        Expression::AssignmentExpression(a) => collect_expr_import_names(&a.right, map),
        Expression::StaticMemberExpression(m) => collect_expr_import_names(&m.object, map),
        Expression::ComputedMemberExpression(m) => {
            collect_expr_import_names(&m.object, map);
            collect_expr_import_names(&m.expression, map);
        }
        Expression::ParenthesizedExpression(p) => collect_expr_import_names(&p.expression, map),
        Expression::AwaitExpression(a) => collect_expr_import_names(&a.argument, map),
        Expression::LogicalExpression(l) => {
            collect_expr_import_names(&l.left, map);
            collect_expr_import_names(&l.right, map);
        }
        Expression::ConditionalExpression(c) => {
            collect_expr_import_names(&c.test, map);
            collect_expr_import_names(&c.consequent, map);
            collect_expr_import_names(&c.alternate, map);
        }
        Expression::ObjectExpression(o) => {
            for prop in &o.properties {
                if let oxc_ast::ast::ObjectPropertyKind::ObjectProperty(p) = prop {
                    collect_expr_import_names(&p.value, map);
                }
            }
        }
        Expression::ArrayExpression(arr) => {
            for elem in &arr.elements {
                if let Some(e) = elem.as_expression() {
                    collect_expr_import_names(e, map);
                }
            }
        }
        Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
            oxc_ast::ast::ArrowFunctionBody::FunctionBody(body) => {
                for s in &body.statements {
                    collect_stmt_import_names(s, map);
                }
            }
            _ => {
                if let Some(e) = arrow.body.as_expression() {
                    collect_expr_import_names(e, map);
                }
            }
        },
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                for s in &body.statements {
                    collect_stmt_import_names(s, map);
                }
            }
        }
        _ => {}
    }
}
