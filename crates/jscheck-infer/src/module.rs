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
use oxc_ast::ast::{Expression, Statement};
use oxc_parser::Parser;

use crate::frontend::source_type_for_filename;
use crate::infer::{BindingEntry, ClassMeta};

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
        }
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

/// Extract all static ESM (`import ... from`, `export ... from`) and CommonJS (`require("...")`)
/// module specifiers referenced by a JavaScript source string, in deterministic order.
pub fn extract_js_specifiers(source: &str, filename: &str) -> Vec<String> {
    let allocator = Allocator::default();
    let source_type = source_type_for_filename(filename);
    let parsed = Parser::new(&allocator, source, source_type).parse();
    let mut seen = BTreeSet::new();
    let mut specs = Vec::new();

    for stmt in &parsed.program.body {
        collect_stmt_specifiers(stmt, &mut seen, &mut specs);
    }

    specs
}

fn push_spec(spec: &str, seen: &mut BTreeSet<String>, out: &mut Vec<String>) {
    if seen.insert(spec.to_string()) {
        out.push(spec.to_string());
    }
}

fn collect_stmt_specifiers(
    stmt: &Statement<'_>,
    seen: &mut BTreeSet<String>,
    out: &mut Vec<String>,
) {
    match stmt {
        Statement::ImportDeclaration(decl) => {
            if let Some(s) = decl.source.value.as_str() {
                push_spec(s, seen, out);
            }
        }
        Statement::ExportFromDeclaration(decl) => {
            if let Some(s) = decl.source.value.as_str() {
                push_spec(s, seen, out);
            }
        }
        Statement::ExportAllDeclaration(decl) => {
            if let Some(s) = decl.source.value.as_str() {
                push_spec(s, seen, out);
            }
        }
        Statement::VariableDeclaration(decl) => {
            for d in &decl.declarations {
                if let Some(init) = &d.init {
                    collect_expr_specifiers(init, seen, out);
                }
            }
        }
        Statement::ExpressionStatement(expr_stmt) => {
            collect_expr_specifiers(&expr_stmt.expression, seen, out);
        }
        Statement::ExportDeclaration(export) => match &export.declaration {
            oxc_ast::ast::Declaration::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(init) = &d.init {
                        collect_expr_specifiers(init, seen, out);
                    }
                }
            }
            oxc_ast::ast::Declaration::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    for s in &body.statements {
                        collect_stmt_specifiers(s, seen, out);
                    }
                }
            }
            _ => {}
        },
        Statement::ExportDefaultDeclaration(export) => {
            if let Some(expr) = export.declaration.as_expression() {
                collect_expr_specifiers(expr, seen, out);
            }
        }
        Statement::BlockStatement(block) => {
            for s in &block.body {
                collect_stmt_specifiers(s, seen, out);
            }
        }
        Statement::IfStatement(if_stmt) => {
            collect_expr_specifiers(&if_stmt.test, seen, out);
            collect_stmt_specifiers(&if_stmt.consequent, seen, out);
            if let Some(alt) = &if_stmt.alternate {
                collect_stmt_specifiers(alt, seen, out);
            }
        }
        Statement::FunctionDeclaration(f) => {
            if let Some(body) = &f.body {
                for s in &body.statements {
                    collect_stmt_specifiers(s, seen, out);
                }
            }
        }
        Statement::ReturnStatement(ret) => {
            if let Some(arg) = &ret.argument {
                collect_expr_specifiers(arg, seen, out);
            }
        }
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                collect_stmt_specifiers(s, seen, out);
            }
            if let Some(handler) = &t.handler {
                for s in &handler.body.body {
                    collect_stmt_specifiers(s, seen, out);
                }
            }
            if let Some(fin) = &t.finalizer {
                for s in &fin.body {
                    collect_stmt_specifiers(s, seen, out);
                }
            }
        }
        _ => {}
    }
}

fn collect_expr_specifiers(
    expr: &Expression<'_>,
    seen: &mut BTreeSet<String>,
    out: &mut Vec<String>,
) {
    match expr {
        Expression::CallExpression(call) => {
            if let Expression::Identifier(id) = &call.callee
                && id.name.as_str() == "require"
                && let Some(arg) = call.arguments.first().and_then(|a| a.as_expression())
                && let Expression::StringLiteral(lit) = arg
                && let Some(spec) = lit.value.as_str()
            {
                push_spec(spec, seen, out);
            }
            collect_expr_specifiers(&call.callee, seen, out);
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    collect_expr_specifiers(e, seen, out);
                }
            }
        }
        Expression::AssignmentExpression(a) => collect_expr_specifiers(&a.right, seen, out),
        Expression::StaticMemberExpression(m) => collect_expr_specifiers(&m.object, seen, out),
        Expression::ComputedMemberExpression(m) => {
            collect_expr_specifiers(&m.object, seen, out);
            collect_expr_specifiers(&m.expression, seen, out);
        }
        Expression::ParenthesizedExpression(p) => collect_expr_specifiers(&p.expression, seen, out),
        Expression::AwaitExpression(a) => collect_expr_specifiers(&a.argument, seen, out),
        Expression::LogicalExpression(l) => {
            collect_expr_specifiers(&l.left, seen, out);
            collect_expr_specifiers(&l.right, seen, out);
        }
        Expression::ConditionalExpression(c) => {
            collect_expr_specifiers(&c.test, seen, out);
            collect_expr_specifiers(&c.consequent, seen, out);
            collect_expr_specifiers(&c.alternate, seen, out);
        }
        Expression::ObjectExpression(o) => {
            for prop in &o.properties {
                if let oxc_ast::ast::ObjectPropertyKind::ObjectProperty(p) = prop {
                    collect_expr_specifiers(&p.value, seen, out);
                }
            }
        }
        Expression::ArrayExpression(arr) => {
            for elem in &arr.elements {
                if let Some(e) = elem.as_expression() {
                    collect_expr_specifiers(e, seen, out);
                }
            }
        }
        Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
            oxc_ast::ast::ArrowFunctionBody::FunctionBody(body) => {
                for s in &body.statements {
                    collect_stmt_specifiers(s, seen, out);
                }
            }
            _ => {
                if let Some(e) = arrow.body.as_expression() {
                    collect_expr_specifiers(e, seen, out);
                }
            }
        },
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                for s in &body.statements {
                    collect_stmt_specifiers(s, seen, out);
                }
            }
        }
        _ => {}
    }
}
