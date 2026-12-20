//! Pure, lifetime-free IDE structure queries (document symbols, inlay hints, signature context,
//! folding ranges, semantic tokens, and AST refactor helpers) for JavaScript, `.d.ts`, and HTML.
//!
//! Keeps all syntax/semantic extraction inside `jscheck-infer` so `jscheck-lsp` stays a thin
//! protocol adapter (AGENTS.md §1.6).

use std::collections::HashMap;

use jscheck_types::Span;
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    BindingPattern, Class, ClassElement, Declaration, ExportDefaultDeclarationKind, Expression,
    MethodDefinitionKind, ObjectPropertyKind, PropertyKey, Statement, VariableDeclarationKind,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType};

use crate::BindingInfo;
use crate::frontend::source_type_for_filename;
use crate::html::{ScriptEntry, ScriptKind, extract_html_scripts, is_html_filename};

/// Category of an outline / workspace symbol.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
pub enum OutlineKind {
    Function,
    Class,
    Method,
    Property,
    Variable,
    Constant,
    Interface,
    Namespace,
}

/// Hierarchical outline entry for `textDocument/documentSymbol` and `workspace/symbol`.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct DocumentSymbolInfo {
    pub name: String,
    pub detail: Option<String>,
    pub kind: OutlineKind,
    pub span: Span,
    pub selection_span: Span,
    pub children: Vec<DocumentSymbolInfo>,
}

/// Extract hierarchical outline symbols from a JS, `.d.ts`, or HTML file (with exact host byte
/// offsets for embedded `<script>` blocks). Enriches symbols with inferred types from `bindings`
/// when available.
pub fn extract_document_symbols(
    source: &str,
    filename: &str,
    bindings: &[BindingInfo],
) -> Vec<DocumentSymbolInfo> {
    let type_by_span: HashMap<Span, &str> = bindings
        .iter()
        .map(|b| (b.span, b.inferred_type.as_str()))
        .collect();

    if is_html_filename(filename) {
        let extracted = extract_html_scripts(source);
        let mut out = Vec::new();
        for entry in extracted.entries {
            if let ScriptEntry::Inline(script) = entry {
                let st = match script.kind {
                    ScriptKind::Classic => SourceType::script(),
                    ScriptKind::Module => SourceType::mjs(),
                };
                extract_js_symbols(
                    script.content,
                    st,
                    script.base_offset,
                    &type_by_span,
                    &mut out,
                );
            }
        }
        return out;
    }

    let mut out = Vec::new();
    let st = source_type_for_filename(filename);
    extract_js_symbols(source, st, 0, &type_by_span, &mut out);
    out
}

fn extract_js_symbols(
    source: &str,
    source_type: SourceType,
    base_offset: u32,
    type_by_span: &HashMap<Span, &str>,
    out: &mut Vec<DocumentSymbolInfo>,
) {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, source_type).parse();
    if parsed.fatal_error {
        return;
    }
    collect_stmt_symbols(&parsed.program.body, base_offset, type_by_span, out);
}

fn shift(raw: oxc_span::Span, base: u32) -> Span {
    Span::new(raw.start.saturating_add(base), raw.end.saturating_add(base))
}

fn prop_key_name(key: &PropertyKey<'_>) -> Option<(String, oxc_span::Span)> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some((id.name.as_str().to_string(), id.span)),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(|v| (v.to_string(), s.span)),
        PropertyKey::NumericLiteral(n) => Some((n.value.to_string(), n.span)),
        _ => None,
    }
}

fn collect_stmt_symbols(
    stmts: &[Statement<'_>],
    base: u32,
    type_by_span: &HashMap<Span, &str>,
    out: &mut Vec<DocumentSymbolInfo>,
) {
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id {
                    let sel = shift(id.span, base);
                    let mut children = Vec::new();
                    if let Some(body) = &f.body {
                        collect_stmt_symbols(&body.statements, base, type_by_span, &mut children);
                    }
                    out.push(DocumentSymbolInfo {
                        name: id.name.as_str().to_string(),
                        detail: type_by_span.get(&sel).map(|s| (*s).to_string()),
                        kind: OutlineKind::Function,
                        span: shift(f.span, base),
                        selection_span: sel,
                        children,
                    });
                }
            }
            Statement::ClassDeclaration(c) => {
                if let Some(sym) = extract_class_symbol(c, base, type_by_span) {
                    out.push(sym);
                }
            }
            Statement::VariableDeclaration(v) => {
                collect_var_symbols(v, base, type_by_span, out);
            }
            Statement::TSInterfaceDeclaration(iface) => {
                let sel = shift(iface.id.span, base);
                out.push(DocumentSymbolInfo {
                    name: iface.id.name.as_str().to_string(),
                    detail: None,
                    kind: OutlineKind::Interface,
                    span: shift(iface.span, base),
                    selection_span: sel,
                    children: Vec::new(),
                });
            }
            Statement::TSTypeAliasDeclaration(alias) => {
                let sel = shift(alias.id.span, base);
                out.push(DocumentSymbolInfo {
                    name: alias.id.name.as_str().to_string(),
                    detail: None,
                    kind: OutlineKind::Interface,
                    span: shift(alias.span, base),
                    selection_span: sel,
                    children: Vec::new(),
                });
            }
            Statement::TSNamespaceDeclaration(ns) => {
                let sel = shift(ns.id.span, base);
                let mut children = Vec::new();
                if let oxc_ast::ast::TSNamespaceDeclarationBody::TSModuleBlock(blk) = &ns.body {
                    collect_stmt_symbols(&blk.body, base, type_by_span, &mut children);
                }
                out.push(DocumentSymbolInfo {
                    name: ns.id.name.as_str().to_string(),
                    detail: None,
                    kind: OutlineKind::Namespace,
                    span: shift(ns.span, base),
                    selection_span: sel,
                    children,
                });
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id {
                        let sel = shift(id.span, base);
                        let mut children = Vec::new();
                        if let Some(body) = &f.body {
                            collect_stmt_symbols(
                                &body.statements,
                                base,
                                type_by_span,
                                &mut children,
                            );
                        }
                        out.push(DocumentSymbolInfo {
                            name: id.name.as_str().to_string(),
                            detail: type_by_span.get(&sel).map(|s| (*s).to_string()),
                            kind: OutlineKind::Function,
                            span: shift(exp.span, base),
                            selection_span: sel,
                            children,
                        });
                    }
                }
                Declaration::ClassDeclaration(c) => {
                    if let Some(mut sym) = extract_class_symbol(c, base, type_by_span) {
                        sym.span = shift(exp.span, base);
                        out.push(sym);
                    }
                }
                Declaration::VariableDeclaration(v) => {
                    collect_var_symbols(v, base, type_by_span, out);
                }
                Declaration::TSInterfaceDeclaration(iface) => {
                    let sel = shift(iface.id.span, base);
                    out.push(DocumentSymbolInfo {
                        name: iface.id.name.as_str().to_string(),
                        detail: None,
                        kind: OutlineKind::Interface,
                        span: shift(exp.span, base),
                        selection_span: sel,
                        children: Vec::new(),
                    });
                }
                Declaration::TSTypeAliasDeclaration(alias) => {
                    let sel = shift(alias.id.span, base);
                    out.push(DocumentSymbolInfo {
                        name: alias.id.name.as_str().to_string(),
                        detail: None,
                        kind: OutlineKind::Interface,
                        span: shift(exp.span, base),
                        selection_span: sel,
                        children: Vec::new(),
                    });
                }
                Declaration::TSNamespaceDeclaration(ns) => {
                    let sel = shift(ns.id.span, base);
                    let mut children = Vec::new();
                    if let oxc_ast::ast::TSNamespaceDeclarationBody::TSModuleBlock(blk) = &ns.body {
                        collect_stmt_symbols(&blk.body, base, type_by_span, &mut children);
                    }
                    out.push(DocumentSymbolInfo {
                        name: ns.id.name.as_str().to_string(),
                        detail: None,
                        kind: OutlineKind::Namespace,
                        span: shift(exp.span, base),
                        selection_span: sel,
                        children,
                    });
                }
                _ => {}
            },
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    let (name, sel) = match &f.id {
                        Some(id) => (id.name.as_str().to_string(), shift(id.span, base)),
                        None => ("default".to_string(), shift(f.span, base)),
                    };
                    let mut children = Vec::new();
                    if let Some(body) = &f.body {
                        collect_stmt_symbols(&body.statements, base, type_by_span, &mut children);
                    }
                    out.push(DocumentSymbolInfo {
                        name,
                        detail: type_by_span.get(&sel).map(|s| (*s).to_string()),
                        kind: OutlineKind::Function,
                        span: shift(exp.span, base),
                        selection_span: sel,
                        children,
                    });
                }
                ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                    if let Some(mut sym) = extract_class_symbol(c, base, type_by_span) {
                        sym.span = shift(exp.span, base);
                        out.push(sym);
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
}

fn extract_class_symbol(
    cls: &Class<'_>,
    base: u32,
    type_by_span: &HashMap<Span, &str>,
) -> Option<DocumentSymbolInfo> {
    let id = cls.id.as_ref()?;
    let sel = shift(id.span, base);
    let mut children = Vec::new();
    for elem in &cls.body.body {
        match elem {
            ClassElement::MethodDefinition(m) => {
                if let Some((name, key_span)) = prop_key_name(&m.key) {
                    let kind = match m.kind {
                        MethodDefinitionKind::Get | MethodDefinitionKind::Set => {
                            OutlineKind::Property
                        }
                        MethodDefinitionKind::Constructor | MethodDefinitionKind::Method => {
                            OutlineKind::Method
                        }
                    };
                    children.push(DocumentSymbolInfo {
                        name,
                        detail: None,
                        kind,
                        span: shift(m.span, base),
                        selection_span: shift(key_span, base),
                        children: Vec::new(),
                    });
                }
            }
            ClassElement::PropertyDefinition(p) => {
                if let Some((name, key_span)) = prop_key_name(&p.key) {
                    children.push(DocumentSymbolInfo {
                        name,
                        detail: None,
                        kind: OutlineKind::Property,
                        span: shift(p.span, base),
                        selection_span: shift(key_span, base),
                        children: Vec::new(),
                    });
                }
            }
            ClassElement::AccessorProperty(a) => {
                if let Some((name, key_span)) = prop_key_name(&a.key) {
                    children.push(DocumentSymbolInfo {
                        name,
                        detail: None,
                        kind: OutlineKind::Property,
                        span: shift(a.span, base),
                        selection_span: shift(key_span, base),
                        children: Vec::new(),
                    });
                }
            }
            _ => {}
        }
    }
    Some(DocumentSymbolInfo {
        name: id.name.as_str().to_string(),
        detail: type_by_span.get(&sel).map(|s| (*s).to_string()),
        kind: OutlineKind::Class,
        span: shift(cls.span, base),
        selection_span: sel,
        children,
    })
}

fn collect_var_symbols(
    v: &oxc_ast::ast::VariableDeclaration<'_>,
    base: u32,
    type_by_span: &HashMap<Span, &str>,
    out: &mut Vec<DocumentSymbolInfo>,
) {
    let base_kind = if v.kind == VariableDeclarationKind::Const {
        OutlineKind::Constant
    } else {
        OutlineKind::Variable
    };
    for d in &v.declarations {
        let BindingPattern::BindingIdentifier(id) = &d.id else {
            continue;
        };
        let sel = shift(id.span, base);
        let mut kind = base_kind;
        let mut children = Vec::new();
        if let Some(init) = &d.init {
            match init {
                Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_) => {
                    kind = OutlineKind::Function;
                }
                Expression::ClassExpression(c) => {
                    kind = OutlineKind::Class;
                    for elem in &c.body.body {
                        if let ClassElement::MethodDefinition(m) = elem
                            && let Some((mname, kspan)) = prop_key_name(&m.key)
                        {
                            children.push(DocumentSymbolInfo {
                                name: mname,
                                detail: None,
                                kind: OutlineKind::Method,
                                span: shift(m.span, base),
                                selection_span: shift(kspan, base),
                                children: Vec::new(),
                            });
                        }
                    }
                }
                Expression::ObjectExpression(obj) => {
                    for prop in &obj.properties {
                        match prop {
                            ObjectPropertyKind::ObjectProperty(p) => {
                                if let Some((pname, kspan)) = prop_key_name(&p.key) {
                                    let pkind = if matches!(
                                        p.value,
                                        Expression::ArrowFunctionExpression(_)
                                            | Expression::FunctionExpression(_)
                                    ) {
                                        OutlineKind::Method
                                    } else {
                                        OutlineKind::Property
                                    };
                                    children.push(DocumentSymbolInfo {
                                        name: pname,
                                        detail: None,
                                        kind: pkind,
                                        span: shift(p.span, base),
                                        selection_span: shift(kspan, base),
                                        children: Vec::new(),
                                    });
                                }
                            }
                            ObjectPropertyKind::MethodProperty(m) => {
                                if let Some((pname, kspan)) = prop_key_name(&m.key) {
                                    children.push(DocumentSymbolInfo {
                                        name: pname,
                                        detail: None,
                                        kind: OutlineKind::Method,
                                        span: shift(m.span, base),
                                        selection_span: shift(kspan, base),
                                        children: Vec::new(),
                                    });
                                }
                            }
                            ObjectPropertyKind::SpreadProperty(_) => {}
                        }
                    }
                }
                _ => {}
            }
        }
        out.push(DocumentSymbolInfo {
            name: id.name.as_str().to_string(),
            detail: type_by_span.get(&sel).map(|s| (*s).to_string()),
            kind,
            span: shift(d.span(), base),
            selection_span: sel,
            children,
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analyze_source;

    #[test]
    fn extracts_hierarchical_document_symbols_for_js_and_html() {
        let js = r#"
class Counter {
  constructor(n) { this.n = n; }
  inc() { return this.n + 1; }
}
function wrap(x) {
  return [x];
}
const api = {
  version: "1.0",
  run() { return wrap(1); },
};
"#;
        let res = analyze_source(js, "app.js");
        let syms = extract_document_symbols(js, "app.js", &res.bindings);
        assert_eq!(syms.len(), 3);
        assert_eq!(syms[0].name, "Counter");
        assert_eq!(syms[0].kind, OutlineKind::Class);
        assert_eq!(syms[0].children.len(), 2);
        assert_eq!(syms[0].children[1].name, "inc");
        assert_eq!(syms[1].name, "wrap");
        assert_eq!(syms[1].kind, OutlineKind::Function);
        assert_eq!(syms[2].name, "api");
        assert_eq!(syms[2].children.len(), 2);
        assert_eq!(syms[2].children[1].kind, OutlineKind::Method);

        let html = "<!doctype html>\n<script>\nfunction hello() { return 1; }\n</script>\n";
        let hres = analyze_source(html, "index.html");
        let hsyms = extract_document_symbols(html, "index.html", &hres.bindings);
        assert_eq!(hsyms.len(), 1);
        assert_eq!(hsyms[0].name, "hello");
        assert_eq!(
            &html[hsyms[0].selection_span.start as usize..hsyms[0].selection_span.end as usize],
            "hello"
        );
    }
}
