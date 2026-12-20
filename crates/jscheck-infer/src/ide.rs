//! Pure, lifetime-free IDE structure queries (document symbols, inlay hints, signature context,
//! folding ranges, semantic tokens, and AST refactor helpers) for JavaScript, `.d.ts`, and HTML.
//!
//! Keeps all syntax/semantic extraction inside `jscheck-infer` so `jscheck-lsp` stays a thin
//! protocol adapter (AGENTS.md §1.6).

use std::collections::{BTreeSet, HashMap};

use jscheck_types::Span;
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    BindingPattern, Class, ClassElement, Declaration, ExportDefaultDeclarationKind, Expression,
    ImportDeclarationSpecifier, MethodDefinitionKind, ModuleExportName, ObjectPropertyKind,
    PropertyKey, Statement, VariableDeclarationKind,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType};

use crate::frontend::source_type_for_filename;
use crate::html::{ScriptEntry, ScriptKind, extract_html_scripts, is_html_filename};
use crate::jsdoc::JsdocIndex;
use crate::{AnalysisResult, BindingInfo};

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

/// A single byte-span replacement edit produced by IDE actions and auto-imports.
#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Debug)]
pub struct IdeTextEdit {
    pub span: Span,
    pub new_text: String,
}

/// Fast syntactic export descriptor used for auto-import completions and quick fixes.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct ExportedSymbolInfo {
    pub name: String,
    pub kind: OutlineKind,
    pub is_default: bool,
    pub doc: Option<String>,
}

/// Fast syntactic extraction of top-level ESM exports from a JS or `.d.ts` file.
pub fn extract_module_exports(source: &str, filename: &str) -> Vec<ExportedSymbolInfo> {
    if is_html_filename(filename) {
        return Vec::new();
    }
    let allocator = Allocator::default();
    let st = source_type_for_filename(filename);
    let parsed = Parser::new(&allocator, source, st).parse();
    if parsed.fatal_error {
        return Vec::new();
    }
    let jsdoc = if parsed.program.comments.is_empty() {
        JsdocIndex::default()
    } else {
        JsdocIndex::from_comments(source, &parsed.program.comments)
    };

    let mut out = Vec::new();
    let mut seen = BTreeSet::new();

    for stmt in &parsed.program.body {
        let stmt_doc = jsdoc.markdown_at(stmt.span().start);
        match stmt {
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id {
                        let name = id.name.as_str().to_string();
                        if seen.insert((name.clone(), false)) {
                            out.push(ExportedSymbolInfo {
                                name,
                                kind: OutlineKind::Function,
                                is_default: false,
                                doc: stmt_doc.or_else(|| jsdoc.markdown_at(f.span.start)),
                            });
                        }
                    }
                }
                Declaration::ClassDeclaration(c) => {
                    if let Some(id) = &c.id {
                        let name = id.name.as_str().to_string();
                        if seen.insert((name.clone(), false)) {
                            out.push(ExportedSymbolInfo {
                                name,
                                kind: OutlineKind::Class,
                                is_default: false,
                                doc: stmt_doc.or_else(|| jsdoc.markdown_at(c.span.start)),
                            });
                        }
                    }
                }
                Declaration::VariableDeclaration(v) => {
                    let kind = if v.kind == VariableDeclarationKind::Const {
                        OutlineKind::Constant
                    } else {
                        OutlineKind::Variable
                    };
                    for d in &v.declarations {
                        if let BindingPattern::BindingIdentifier(id) = &d.id {
                            let name = id.name.as_str().to_string();
                            let dkind = match &d.init {
                                Some(
                                    Expression::ArrowFunctionExpression(_)
                                    | Expression::FunctionExpression(_),
                                ) => OutlineKind::Function,
                                Some(Expression::ClassExpression(_)) => OutlineKind::Class,
                                _ => kind,
                            };
                            if seen.insert((name.clone(), false)) {
                                out.push(ExportedSymbolInfo {
                                    name,
                                    kind: dkind,
                                    is_default: false,
                                    doc: jsdoc
                                        .markdown_at(d.span.start)
                                        .or_else(|| stmt_doc.clone()),
                                });
                            }
                        }
                    }
                }
                _ => {}
            },
            Statement::ExportNamedDeclaration(exp) => {
                for spec in &exp.specifiers {
                    if let Some(name) = export_name_str(&spec.exported)
                        && seen.insert((name.clone(), false))
                    {
                        out.push(ExportedSymbolInfo {
                            name,
                            kind: OutlineKind::Variable,
                            is_default: false,
                            doc: None,
                        });
                    }
                }
            }
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id {
                        let name = id.name.as_str().to_string();
                        if seen.insert((name.clone(), true)) {
                            out.push(ExportedSymbolInfo {
                                name,
                                kind: OutlineKind::Function,
                                is_default: true,
                                doc: stmt_doc,
                            });
                        }
                    }
                }
                ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                    if let Some(id) = &c.id {
                        let name = id.name.as_str().to_string();
                        if seen.insert((name.clone(), true)) {
                            out.push(ExportedSymbolInfo {
                                name,
                                kind: OutlineKind::Class,
                                is_default: true,
                                doc: stmt_doc,
                            });
                        }
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }

    out
}

fn export_name_str(name: &ModuleExportName<'_>) -> Option<String> {
    match name {
        ModuleExportName::IdentifierName(id) => Some(id.name.as_str().to_string()),
        ModuleExportName::IdentifierReference(id) => Some(id.name.as_str().to_string()),
        ModuleExportName::StringLiteral(s) => s.value.as_str().map(str::to_string),
    }
}

/// Plan a minimal edit inserting or merging an ESM `import` statement into a JS file or an
/// inline `<script type="module">` block inside an HTML document.
pub fn plan_import_edit(
    source: &str,
    filename: &str,
    cursor_offset: u32,
    symbol_name: &str,
    specifier: &str,
    is_default: bool,
) -> Option<IdeTextEdit> {
    if is_html_filename(filename) {
        let extracted = extract_html_scripts(source);
        for entry in extracted.entries {
            if let ScriptEntry::Inline(script) = entry
                && script.kind == ScriptKind::Module
            {
                let start = script.base_offset;
                let end = start + script.content.len() as u32;
                if cursor_offset >= start && cursor_offset <= end {
                    return plan_js_import_edit(
                        script.content,
                        SourceType::mjs(),
                        start,
                        symbol_name,
                        specifier,
                        is_default,
                    );
                }
            }
        }
        return None;
    }

    if filename.ends_with(".cjs") {
        return None;
    }

    plan_js_import_edit(
        source,
        source_type_for_filename(filename),
        0,
        symbol_name,
        specifier,
        is_default,
    )
}

fn plan_js_import_edit(
    slice: &str,
    source_type: SourceType,
    base: u32,
    symbol_name: &str,
    specifier: &str,
    is_default: bool,
) -> Option<IdeTextEdit> {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, slice, source_type).parse();

    let mut last_import_end: Option<u32> = None;
    let mut last_import_start: Option<u32> = None;

    for stmt in &parsed.program.body {
        if let Statement::ImportDeclaration(imp) = stmt {
            last_import_start = Some(imp.span.start);
            last_import_end = Some(imp.span.end);
            if !is_default
                && imp.source.value.as_str() == Some(specifier)
                && let Some(specs) = &imp.specifiers
            {
                let mut last_named_end: Option<u32> = None;
                for s in specs {
                    if let ImportDeclarationSpecifier::ImportSpecifier(named) = s {
                        if named.local.name.as_str() == symbol_name {
                            // Already imported!
                            return None;
                        }
                        last_named_end = Some(named.span.end);
                    }
                }
                if let Some(pos) = last_named_end {
                    let abs = pos.saturating_add(base);
                    return Some(IdeTextEdit {
                        span: Span::new(abs, abs),
                        new_text: format!(", {symbol_name}"),
                    });
                }
            }
        }
    }

    let import_line = if is_default {
        format!("import {symbol_name} from \"{specifier}\";")
    } else {
        format!("import {{ {symbol_name} }} from \"{specifier}\";")
    };

    if let Some(end_off) = last_import_end {
        let indent = last_import_start
            .map(|start| {
                let line_start = slice[..start as usize]
                    .rfind('\n')
                    .map(|i| i + 1)
                    .unwrap_or(0);
                leading_indent(&slice[line_start..start as usize])
            })
            .unwrap_or("");
        let abs = end_off.saturating_add(base);
        Some(IdeTextEdit {
            span: Span::new(abs, abs),
            new_text: format!("\n{indent}{import_line}"),
        })
    } else {
        // Insert at start of slice (skipping a single leading newline inside HTML `<script type="module">\n`).
        let mut insert_rel = 0usize;
        if base > 0 && slice.starts_with('\n') {
            insert_rel = 1;
        }
        let indent = leading_indent(&slice[insert_rel..]);
        let abs = (insert_rel as u32).saturating_add(base);
        Some(IdeTextEdit {
            span: Span::new(abs, abs),
            new_text: format!("{indent}{import_line}\n"),
        })
    }
}

fn leading_indent(s: &str) -> &str {
    let len = s.bytes().take_while(|&b| b == b' ' || b == b'\t').count();
    &s[..len]
}

/// Generate a JSDoc comment with inferred `@param` and `@returns` types if `cursor` sits on a
/// function declaration that does not already have JSDoc.
pub fn plan_generate_jsdoc_edit(
    source: &str,
    filename: &str,
    cursor: u32,
    bindings: &[BindingInfo],
) -> Option<(String, IdeTextEdit)> {
    let type_by_span: HashMap<Span, &str> = bindings
        .iter()
        .map(|b| (b.span, b.inferred_type.as_str()))
        .collect();

    if is_html_filename(filename) {
        let extracted = extract_html_scripts(source);
        for entry in extracted.entries {
            if let ScriptEntry::Inline(script) = entry {
                let start = script.base_offset;
                let end = start + script.content.len() as u32;
                if cursor >= start && cursor <= end {
                    let st = match script.kind {
                        ScriptKind::Classic => SourceType::script(),
                        ScriptKind::Module => SourceType::mjs(),
                    };
                    if let Some(res) =
                        plan_js_jsdoc_edit(source, script.content, st, start, cursor, &type_by_span)
                    {
                        return Some(res);
                    }
                }
            }
        }
        return None;
    }

    plan_js_jsdoc_edit(
        source,
        source,
        source_type_for_filename(filename),
        0,
        cursor,
        &type_by_span,
    )
}

fn plan_js_jsdoc_edit(
    full_source: &str,
    slice: &str,
    source_type: SourceType,
    base: u32,
    cursor: u32,
    type_by_span: &HashMap<Span, &str>,
) -> Option<(String, IdeTextEdit)> {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, slice, source_type).parse();
    if parsed.fatal_error {
        return None;
    }
    let jsdoc = JsdocIndex::from_comments(slice, &parsed.program.comments);

    for stmt in &parsed.program.body {
        let (fn_name, id_span, params, stmt_start, stmt_end, header_end) = match stmt {
            Statement::FunctionDeclaration(f) => (
                f.id.as_ref()
                    .map(|id| id.name.as_str())
                    .unwrap_or("function"),
                f.id.as_ref().map(|id| shift(id.span, base)),
                Some(&f.params),
                stmt.span().start,
                f.span.end,
                f.body.as_ref().map(|b| b.span.start).unwrap_or(f.span.end),
            ),
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => (
                    f.id.as_ref()
                        .map(|id| id.name.as_str())
                        .unwrap_or("function"),
                    f.id.as_ref().map(|id| shift(id.span, base)),
                    Some(&f.params),
                    stmt.span().start,
                    f.span.end,
                    f.body.as_ref().map(|b| b.span.start).unwrap_or(f.span.end),
                ),
                _ => ("", None, None, 0, 0, 0),
            },
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => (
                    f.id.as_ref()
                        .map(|id| id.name.as_str())
                        .unwrap_or("default"),
                    f.id.as_ref().map(|id| shift(id.span, base)),
                    Some(&f.params),
                    stmt.span().start,
                    f.span.end,
                    f.body.as_ref().map(|b| b.span.start).unwrap_or(f.span.end),
                ),
                _ => ("", None, None, 0, 0, 0),
            },
            Statement::VariableDeclaration(v) if v.declarations.len() == 1 => {
                let d = &v.declarations[0];
                match (&d.id, &d.init) {
                    (
                        BindingPattern::BindingIdentifier(id),
                        Some(Expression::ArrowFunctionExpression(a)),
                    ) => (
                        id.name.as_str(),
                        Some(shift(id.span, base)),
                        Some(&a.params),
                        stmt.span().start,
                        stmt.span().end,
                        a.params.span.end,
                    ),
                    (
                        BindingPattern::BindingIdentifier(id),
                        Some(Expression::FunctionExpression(f)),
                    ) => (
                        id.name.as_str(),
                        Some(shift(id.span, base)),
                        Some(&f.params),
                        stmt.span().start,
                        stmt.span().end,
                        f.body.as_ref().map(|b| b.span.start).unwrap_or(f.span.end),
                    ),
                    _ => ("", None, None, 0, 0, 0),
                }
            }
            _ => ("", None, None, 0, 0, 0),
        };
        let Some(params) = params else { continue };
        let abs_start = stmt_start.saturating_add(base);
        let abs_end = stmt_end.saturating_add(base);
        let abs_header_end = header_end.saturating_add(base);
        if cursor < abs_start || cursor > abs_end {
            continue;
        }
        // Only trigger when cursor is on the function header (before body `{`), and no JSDoc yet.
        if cursor > abs_header_end || jsdoc.block_at(stmt_start).is_some() {
            continue;
        }

        let sig = id_span.and_then(|s| type_by_span.get(&s).copied());
        let (sig_params, sig_ret) = sig
            .and_then(split_function_signature)
            .unwrap_or_else(|| (Vec::new(), String::new()));

        let line_start = full_source[..abs_start as usize]
            .rfind('\n')
            .map(|i| i + 1)
            .unwrap_or(0);
        let indent = leading_indent(&full_source[line_start..abs_start as usize]);

        let mut lines = vec!["/**".to_string()];
        for (idx, item) in params.items.iter().enumerate() {
            let pname = match &item.pattern {
                BindingPattern::BindingIdentifier(id) => id.name.as_str().to_string(),
                BindingPattern::AssignmentPattern(a) => match &a.left {
                    BindingPattern::BindingIdentifier(id) => format!("[{}]", id.name.as_str()),
                    _ => format!("[param{idx}]"),
                },
                BindingPattern::ObjectPattern(_) => "options".to_string(),
                BindingPattern::ArrayPattern(_) => "items".to_string(),
            };
            let pty = match &item.pattern {
                BindingPattern::BindingIdentifier(id) => type_by_span
                    .get(&shift(id.span, base))
                    .copied()
                    .filter(|t| is_informative_hint_type(t)),
                _ => None,
            }
            .or_else(|| {
                sig_params
                    .get(idx)
                    .map(String::as_str)
                    .filter(|t| is_informative_hint_type(t))
            })
            .unwrap_or("any");
            lines.push(format!("{indent} * @param {{{pty}}} {pname}"));
        }
        if is_informative_hint_type(&sig_ret) {
            lines.push(format!("{indent} * @returns {{{sig_ret}}}"));
        }
        lines.push(format!("{indent} */\n{indent}"));

        return Some((
            format!("Generate JSDoc for `{fn_name}`"),
            IdeTextEdit {
                span: Span::new(abs_start, abs_start),
                new_text: lines.join("\n"),
            },
        ));
    }
    None
}

/// Plan `source.organizeImports` (remove unused named import specifiers, sort specifiers inside
/// `{ ... }`, and sort ESM `import` declarations cleanly: bare packages first, then relative).
pub fn plan_organize_imports_edit(
    source: &str,
    filename: &str,
    referenced_decl_spans: &BTreeSet<Span>,
) -> Option<IdeTextEdit> {
    if is_html_filename(filename) || filename.ends_with(".cjs") {
        return None;
    }
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, source_type_for_filename(filename)).parse();
    if parsed.fatal_error {
        return None;
    }

    let mut import_stmts = Vec::new();
    for stmt in &parsed.program.body {
        if let Statement::ImportDeclaration(imp) = stmt {
            import_stmts.push(imp.as_ref());
        } else if !import_stmts.is_empty() {
            // Stop at the first non-import statement to avoid touching interleaved side-effect code.
            break;
        }
    }
    if import_stmts.is_empty() {
        return None;
    }

    let block_start = import_stmts.first()?.span.start;
    let mut block_end = import_stmts.last()?.span.end as usize;
    if source.as_bytes().get(block_end) == Some(&b'\r') {
        block_end += 1;
    }
    if source.as_bytes().get(block_end) == Some(&b'\n') {
        block_end += 1;
    }

    struct RebuiltImport {
        is_relative: bool,
        specifier: String,
        line: String,
    }

    let mut rebuilt = Vec::new();
    for imp in import_stmts {
        let spec = imp.source.value.as_str().unwrap_or("").to_string();
        let is_relative = spec.starts_with('.');
        let Some(specifiers) = &imp.specifiers else {
            // Side-effect import `import "./poly.js";` — preserve verbatim.
            let raw = &source[imp.span.start as usize..imp.span.end as usize];
            rebuilt.push(RebuiltImport {
                is_relative,
                specifier: spec,
                line: raw.to_string(),
            });
            continue;
        };

        let mut default_part: Option<String> = None;
        let mut ns_part: Option<String> = None;
        let mut named_parts: Vec<String> = Vec::new();

        for s in specifiers {
            match s {
                ImportDeclarationSpecifier::ImportDefaultSpecifier(d) => {
                    let sp = Span::new(d.local.span.start, d.local.span.end);
                    if referenced_decl_spans.contains(&sp) {
                        default_part = Some(d.local.name.as_str().to_string());
                    }
                }
                ImportDeclarationSpecifier::ImportNamespaceSpecifier(n) => {
                    let sp = Span::new(n.local.span.start, n.local.span.end);
                    if referenced_decl_spans.contains(&sp) {
                        ns_part = Some(format!("* as {}", n.local.name.as_str()));
                    }
                }
                ImportDeclarationSpecifier::ImportSpecifier(named) => {
                    let sp = Span::new(named.local.span.start, named.local.span.end);
                    if referenced_decl_spans.contains(&sp) {
                        let imported = export_name_str(&named.imported)
                            .unwrap_or_else(|| named.local.name.as_str().to_string());
                        let local = named.local.name.as_str();
                        if imported == local {
                            named_parts.push(local.to_string());
                        } else {
                            named_parts.push(format!("{imported} as {local}"));
                        }
                    }
                }
            }
        }

        named_parts.sort();
        named_parts.dedup();

        let mut clauses = Vec::new();
        if let Some(def) = default_part {
            clauses.push(def);
        }
        if let Some(ns) = ns_part {
            clauses.push(ns);
        }
        if !named_parts.is_empty() {
            clauses.push(format!("{{ {} }}", named_parts.join(", ")));
        }
        if clauses.is_empty() {
            // Every binding in this import was unused -> drop it!
            continue;
        }
        rebuilt.push(RebuiltImport {
            is_relative,
            specifier: spec.clone(),
            line: format!("import {} from \"{spec}\";", clauses.join(", ")),
        });
    }

    rebuilt.sort_by(|a, b| {
        a.is_relative
            .cmp(&b.is_relative)
            .then_with(|| a.specifier.cmp(&b.specifier))
            .then_with(|| a.line.cmp(&b.line))
    });

    let new_text = if rebuilt.is_empty() {
        String::new()
    } else {
        let mut s = rebuilt
            .into_iter()
            .map(|r| r.line)
            .collect::<Vec<_>>()
            .join("\n");
        s.push('\n');
        s
    };

    let orig_slice = &source[block_start as usize..block_end];
    if new_text == orig_slice {
        return None;
    }

    Some(IdeTextEdit {
        span: Span::new(block_start, block_end as u32),
        new_text,
    })
}

/// Enclosing call site context for `textDocument/signatureHelp`.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct CallContext {
    /// Byte offset of the `(` opening this call.
    pub open_paren: u32,
    /// Byte offset of the last byte of the callee expression immediately before `(`.
    pub callee_offset: u32,
    /// Zero-based active parameter index (count of top-level commas before the cursor).
    pub active_parameter: u32,
}

/// Find the innermost unclosed call `(` enclosing `cursor` (handling strings, nested calls,
/// arrays, and object literals even when the call is incomplete mid-typing).
pub fn find_enclosing_call(source: &str, cursor: u32) -> Option<CallContext> {
    let end = (cursor as usize).min(source.len());
    let bytes = source.as_bytes();
    let mut paren_depth: i32 = 0;
    let mut bracket_depth: i32 = 0;
    let mut brace_depth: i32 = 0;
    let mut commas: u32 = 0;
    let mut i = end;

    while i > 0 {
        i -= 1;
        let b = bytes[i];
        // Skip backwards over string literals (`'...'`, `"..."`, `` `...` ``).
        if matches!(b, b'\'' | b'"' | b'`') {
            let quote = b;
            while i > 0 {
                i -= 1;
                if bytes[i] == quote {
                    let mut backslashes = 0usize;
                    let mut k = i;
                    while k > 0 && bytes[k - 1] == b'\\' {
                        backslashes += 1;
                        k -= 1;
                    }
                    if backslashes.is_multiple_of(2) {
                        break;
                    }
                }
            }
            continue;
        }
        match b {
            b')' => paren_depth += 1,
            b']' => bracket_depth += 1,
            b'}' => brace_depth += 1,
            b'[' => bracket_depth -= 1,
            b'{' => {
                if brace_depth == 0 {
                    // Exited an enclosing block without finding a call paren.
                    return None;
                }
                brace_depth -= 1;
            }
            b',' if paren_depth == 0 && bracket_depth == 0 && brace_depth == 0 => {
                commas += 1;
            }
            b'(' => {
                if paren_depth == 0 && bracket_depth == 0 && brace_depth == 0 {
                    let open_paren = u32::try_from(i).ok()?;
                    let mut c = i;
                    while c > 0 && bytes[c - 1].is_ascii_whitespace() {
                        c -= 1;
                    }
                    if c == 0 {
                        return None;
                    }
                    // Skip control-flow keywords (`if (`, `for (`, `while (`, `switch (`, `catch (`).
                    let mut word_start = c;
                    while word_start > 0
                        && (bytes[word_start - 1].is_ascii_alphanumeric()
                            || bytes[word_start - 1] == b'_'
                            || bytes[word_start - 1] == b'$')
                    {
                        word_start -= 1;
                    }
                    let word = &source[word_start..c];
                    if matches!(
                        word,
                        "if" | "for" | "while" | "switch" | "catch" | "return" | "typeof" | "void"
                    ) {
                        return None;
                    }
                    return Some(CallContext {
                        open_paren,
                        callee_offset: u32::try_from(c - 1).ok()?,
                        active_parameter: commas,
                    });
                }
                paren_depth -= 1;
            }
            b';' if paren_depth == 0 && bracket_depth == 0 && brace_depth == 0 => {
                return None;
            }
            _ => {}
        }
    }
    None
}

/// Split a rendered `jscheck` function type signature (e.g. `(number, string) => boolean` or
/// `'a => 'a[]`) into `(params, return_type)`.
pub fn split_function_signature(sig: &str) -> Option<(Vec<String>, String)> {
    let trimmed = sig.trim();
    let bytes = trimmed.as_bytes();
    let mut depth = 0usize;
    let mut arrow_pos = None;
    let mut i = 0;
    while i + 1 < bytes.len() {
        match bytes[i] {
            b'(' | b'{' | b'[' | b'<' => depth += 1,
            b')' | b'}' | b']' | b'>' => depth = depth.saturating_sub(1),
            b'=' if depth == 0 && bytes[i + 1] == b'>' => {
                arrow_pos = Some(i);
                break;
            }
            _ => {}
        }
        i += 1;
    }
    let arrow = arrow_pos?;
    let lhs = trimmed[..arrow].trim();
    let rhs = trimmed[arrow + 2..].trim().to_string();

    let inner = lhs
        .strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
        .unwrap_or(lhs)
        .trim();

    if inner.is_empty() {
        return Some((Vec::new(), rhs));
    }

    let mut params = Vec::new();
    let mut start = 0usize;
    let mut d = 0usize;
    for (idx, b) in inner.bytes().enumerate() {
        match b {
            b'(' | b'{' | b'[' | b'<' => d += 1,
            b')' | b'}' | b']' | b'>' => d = d.saturating_sub(1),
            b',' if d == 0 => {
                let piece = inner[start..idx].trim();
                if !piece.is_empty() {
                    params.push(piece.to_string());
                }
                start = idx + 1;
            }
            _ => {}
        }
    }
    let last = inner[start..].trim();
    if !last.is_empty() {
        params.push(last.to_string());
    }
    Some((params, rhs))
}

/// Extract parameter names for a function declaration whose identifier or body spans `decl_span`.
pub fn extract_param_names_at_decl(
    source: &str,
    filename: &str,
    decl_span: Span,
) -> Option<Vec<String>> {
    if is_html_filename(filename) {
        let extracted = extract_html_scripts(source);
        for entry in extracted.entries {
            if let ScriptEntry::Inline(script) = entry
                && decl_span.start >= script.base_offset
                && decl_span.start <= script.base_offset + script.content.len() as u32
            {
                let st = match script.kind {
                    ScriptKind::Classic => SourceType::script(),
                    ScriptKind::Module => SourceType::mjs(),
                };
                if let Some(names) =
                    find_js_param_names(script.content, st, script.base_offset, decl_span)
                {
                    return Some(names);
                }
            }
        }
        return None;
    }
    let st = source_type_for_filename(filename);
    find_js_param_names(source, st, 0, decl_span)
}

fn find_js_param_names(
    source: &str,
    source_type: SourceType,
    base: u32,
    decl_span: Span,
) -> Option<Vec<String>> {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, source_type).parse();
    if parsed.fatal_error {
        return None;
    }
    find_param_names_in_stmts(&parsed.program.body, base, decl_span)
}

fn format_formal_param_names(params: &oxc_ast::ast::FormalParameters<'_>) -> Vec<String> {
    let mut names = Vec::new();
    for item in &params.items {
        let name = match &item.pattern {
            BindingPattern::BindingIdentifier(id) => id.name.as_str().to_string(),
            BindingPattern::AssignmentPattern(assign) => match &assign.left {
                BindingPattern::BindingIdentifier(id) => format!("{}?", id.name.as_str()),
                _ => "arg?".to_string(),
            },
            BindingPattern::ObjectPattern(_) => "options".to_string(),
            BindingPattern::ArrayPattern(_) => "items".to_string(),
        };
        names.push(name);
    }
    if let Some(rest) = &params.rest {
        let rname = match &rest.rest.argument {
            BindingPattern::BindingIdentifier(id) => format!("...{}", id.name.as_str()),
            _ => "...args".to_string(),
        };
        names.push(rname);
    }
    names
}

fn find_param_names_in_stmts(
    stmts: &[Statement<'_>],
    base: u32,
    decl_span: Span,
) -> Option<Vec<String>> {
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id
                    && shift(id.span, base) == decl_span
                {
                    return Some(format_formal_param_names(&f.params));
                }
                if let Some(body) = &f.body
                    && let Some(found) =
                        find_param_names_in_stmts(&body.statements, base, decl_span)
                {
                    return Some(found);
                }
            }
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let BindingPattern::BindingIdentifier(id) = &d.id
                        && shift(id.span, base) == decl_span
                        && let Some(init) = &d.init
                    {
                        match init {
                            Expression::ArrowFunctionExpression(a) => {
                                return Some(format_formal_param_names(&a.params));
                            }
                            Expression::FunctionExpression(f) => {
                                return Some(format_formal_param_names(&f.params));
                            }
                            _ => {}
                        }
                    }
                }
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id
                        && shift(id.span, base) == decl_span
                    {
                        return Some(format_formal_param_names(&f.params));
                    }
                }
                Declaration::VariableDeclaration(v) => {
                    for d in &v.declarations {
                        if let BindingPattern::BindingIdentifier(id) = &d.id
                            && shift(id.span, base) == decl_span
                            && let Some(init) = &d.init
                        {
                            match init {
                                Expression::ArrowFunctionExpression(a) => {
                                    return Some(format_formal_param_names(&a.params));
                                }
                                Expression::FunctionExpression(f) => {
                                    return Some(format_formal_param_names(&f.params));
                                }
                                _ => {}
                            }
                        }
                    }
                }
                _ => {}
            },
            Statement::ExportDefaultDeclaration(exp) => {
                if let ExportDefaultDeclarationKind::FunctionDeclaration(f) = &exp.declaration
                    && (shift(f.span, base) == decl_span
                        || f.id
                            .as_ref()
                            .is_some_and(|id| shift(id.span, base) == decl_span))
                {
                    return Some(format_formal_param_names(&f.params));
                }
            }
            _ => {}
        }
    }
    None
}

/// Kind of an inline editor inlay hint (`textDocument/inlayHint`).
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum InlayHintKindInfo {
    Type,
    Parameter,
}

/// A single inferred inline hint positioned at a UTF-8 byte offset in the host document.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct InlayHintInfo {
    pub offset: u32,
    pub label: String,
    pub kind: InlayHintKindInfo,
}

/// Extract non-noisy inferred type inlay hints within `[range_start, range_end]` for a JS or HTML
/// document (variable call results, narrowed/evolved arrays, non-trivial parameter requirements,
/// and non-void function return types).
pub fn extract_inlay_hints(
    source: &str,
    filename: &str,
    bindings: &[BindingInfo],
    range_start: u32,
    range_end: u32,
) -> Vec<InlayHintInfo> {
    let type_by_span: HashMap<Span, &str> = bindings
        .iter()
        .map(|b| (b.span, b.inferred_type.as_str()))
        .collect();

    let mut out = Vec::new();
    if is_html_filename(filename) {
        let extracted = extract_html_scripts(source);
        for entry in extracted.entries {
            if let ScriptEntry::Inline(script) = entry {
                let st = match script.kind {
                    ScriptKind::Classic => SourceType::script(),
                    ScriptKind::Module => SourceType::mjs(),
                };
                collect_js_inlay_hints(
                    script.content,
                    st,
                    script.base_offset,
                    &type_by_span,
                    range_start,
                    range_end,
                    &mut out,
                );
            }
        }
    } else {
        let st = source_type_for_filename(filename);
        collect_js_inlay_hints(
            source,
            st,
            0,
            &type_by_span,
            range_start,
            range_end,
            &mut out,
        );
    }

    out.sort_by_key(|h| (h.offset, h.label.clone()));
    out.dedup_by(|a, b| a.offset == b.offset && a.label == b.label);
    out
}

fn collect_js_inlay_hints(
    source: &str,
    source_type: SourceType,
    base: u32,
    type_by_span: &HashMap<Span, &str>,
    range_start: u32,
    range_end: u32,
    out: &mut Vec<InlayHintInfo>,
) {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, source_type).parse();
    if parsed.fatal_error {
        return;
    }
    collect_stmt_inlay_hints(
        &parsed.program.body,
        base,
        type_by_span,
        range_start,
        range_end,
        out,
    );
}

fn is_informative_hint_type(ty: &str) -> bool {
    let t = ty.trim();
    if t.is_empty()
        || matches!(
            t,
            "unknown" | "Dynamic" | "error" | "never" | "undefined" | "null"
        )
    {
        return false;
    }
    // Skip bare unconstrained generic vars like `'a`, `'b`.
    if t.starts_with('\'') && t[1..].bytes().all(|b| b.is_ascii_alphanumeric()) {
        return false;
    }
    true
}

fn truncate_hint(ty: &str) -> String {
    const MAX_LEN: usize = 56;
    if ty.chars().count() <= MAX_LEN {
        ty.to_string()
    } else {
        let clipped: String = ty.chars().take(MAX_LEN - 1).collect();
        format!("{clipped}…")
    }
}

fn extract_return_type_from_sig(sig: &str) -> Option<&str> {
    // Find the top-level `=>` outside parentheses/braces/brackets.
    let bytes = sig.as_bytes();
    let mut depth = 0usize;
    let mut i = 0;
    while i + 1 < bytes.len() {
        match bytes[i] {
            b'(' | b'{' | b'[' => depth += 1,
            b')' | b'}' | b']' => depth = depth.saturating_sub(1),
            b'=' if depth == 0 && bytes[i + 1] == b'>' => {
                return Some(sig[i + 2..].trim());
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn is_obvious_literal_init(expr: &Expression<'_>) -> bool {
    matches!(
        expr,
        Expression::StringLiteral(_)
            | Expression::NumericLiteral(_)
            | Expression::BooleanLiteral(_)
            | Expression::NullLiteral(_)
            | Expression::BigIntLiteral(_)
            | Expression::TemplateLiteral(_)
            | Expression::ArrowFunctionExpression(_)
            | Expression::FunctionExpression(_)
            | Expression::ClassExpression(_)
            | Expression::ObjectExpression(_)
    )
}

fn collect_stmt_inlay_hints(
    stmts: &[Statement<'_>],
    base: u32,
    type_by_span: &HashMap<Span, &str>,
    range_start: u32,
    range_end: u32,
    out: &mut Vec<InlayHintInfo>,
) {
    for stmt in stmts {
        let s = shift(stmt.span(), base);
        if s.end < range_start || s.start > range_end {
            continue;
        }
        match stmt {
            Statement::FunctionDeclaration(f) => {
                collect_fn_inlay_hints(f, base, type_by_span, range_start, range_end, out);
            }
            Statement::VariableDeclaration(v) => {
                collect_var_inlay_hints(v, base, type_by_span, range_start, range_end, out);
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => {
                    collect_fn_inlay_hints(f, base, type_by_span, range_start, range_end, out);
                }
                Declaration::VariableDeclaration(v) => {
                    collect_var_inlay_hints(v, base, type_by_span, range_start, range_end, out);
                }
                _ => {}
            },
            Statement::ExportDefaultDeclaration(exp) => {
                if let ExportDefaultDeclarationKind::FunctionDeclaration(f) = &exp.declaration {
                    collect_fn_inlay_hints(f, base, type_by_span, range_start, range_end, out);
                }
            }
            Statement::BlockStatement(b) => {
                collect_stmt_inlay_hints(&b.body, base, type_by_span, range_start, range_end, out);
            }
            Statement::IfStatement(i) => {
                collect_stmt_inlay_hints(
                    std::slice::from_ref(&i.consequent),
                    base,
                    type_by_span,
                    range_start,
                    range_end,
                    out,
                );
                if let Some(alt) = &i.alternate {
                    collect_stmt_inlay_hints(
                        std::slice::from_ref(alt),
                        base,
                        type_by_span,
                        range_start,
                        range_end,
                        out,
                    );
                }
            }
            _ => {}
        }
    }
}

fn collect_fn_inlay_hints(
    f: &oxc_ast::ast::Function<'_>,
    base: u32,
    type_by_span: &HashMap<Span, &str>,
    range_start: u32,
    range_end: u32,
    out: &mut Vec<InlayHintInfo>,
) {
    // Non-trivial parameter hints (e.g. usage-constrained `{ name: ... }` or JSDoc `@param`).
    for item in &f.params.items {
        if let BindingPattern::BindingIdentifier(id) = &item.pattern {
            let pspan = shift(id.span, base);
            if pspan.end >= range_start
                && pspan.end <= range_end
                && let Some(&pty) = type_by_span.get(&pspan)
                && is_informative_hint_type(pty)
            {
                out.push(InlayHintInfo {
                    offset: pspan.end,
                    label: format!(": {}", truncate_hint(pty)),
                    kind: InlayHintKindInfo::Type,
                });
            }
        }
    }

    // Function return type hint right after the parameter list closing `)`.
    if let Some(id) = &f.id {
        let id_span = shift(id.span, base);
        let ret_off = f.params.span.end.saturating_add(base);
        if ret_off >= range_start
            && ret_off <= range_end
            && let Some(&sig) = type_by_span.get(&id_span)
            && let Some(ret_ty) = extract_return_type_from_sig(sig)
            && is_informative_hint_type(ret_ty)
        {
            out.push(InlayHintInfo {
                offset: ret_off,
                label: format!(": {}", truncate_hint(ret_ty)),
                kind: InlayHintKindInfo::Type,
            });
        }
    }

    if let Some(body) = &f.body {
        collect_stmt_inlay_hints(
            &body.statements,
            base,
            type_by_span,
            range_start,
            range_end,
            out,
        );
    }
}

fn collect_var_inlay_hints(
    v: &oxc_ast::ast::VariableDeclaration<'_>,
    base: u32,
    type_by_span: &HashMap<Span, &str>,
    range_start: u32,
    range_end: u32,
    out: &mut Vec<InlayHintInfo>,
) {
    for d in &v.declarations {
        if let Some(init) = &d.init
            && let Expression::ArrowFunctionExpression(arrow) = init
        {
            if let oxc_ast::ast::ArrowFunctionBody::FunctionBody(body) = &arrow.body {
                collect_stmt_inlay_hints(
                    &body.statements,
                    base,
                    type_by_span,
                    range_start,
                    range_end,
                    out,
                );
            }
            continue;
        }
        if let BindingPattern::BindingIdentifier(id) = &d.id {
            if let Some(init) = &d.init
                && is_obvious_literal_init(init)
            {
                continue;
            }
            let span = shift(id.span, base);
            if span.end >= range_start
                && span.end <= range_end
                && let Some(&ty) = type_by_span.get(&span)
                && is_informative_hint_type(ty)
                && !ty.contains("=>")
            {
                out.push(InlayHintInfo {
                    offset: span.end,
                    label: format!(": {}", truncate_hint(ty)),
                    kind: InlayHintKindInfo::Type,
                });
            }
        }
    }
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

    #[test]
    fn extracts_non_noisy_inferred_inlay_hints() {
        let js = r#"
function wrap(x) {
  return [x];
}
const obvious = 42;
const list = wrap("hello");
function greet(user) {
  return user.name.toUpperCase();
}
"#;
        let res = analyze_source(js, "app.js");
        let hints = extract_inlay_hints(js, "app.js", &res.bindings, 0, js.len() as u32);
        // `obvious = 42` is skipped as an obvious literal, while `list` gets `: string[]`!
        assert!(
            hints.iter().any(|h| h.label == ": string[]"),
            "expected `: string[]` hint on `list`, got: {hints:?}"
        );
        assert!(
            !hints.iter().any(|h| h.label == ": number"),
            "obvious literal `42` should not produce noisy hint: {hints:?}"
        );
        // `user` in `greet(user)` gets its inferred structural upper bound hint!
        assert!(
            hints.iter().any(|h| h.label.contains("name")),
            "expected structural hint on `user`, got: {hints:?}"
        );
    }

    #[test]
    fn finds_enclosing_call_and_splits_function_signatures() {
        let src = "outer(inner(1, 2), foo, ";
        let ctx = find_enclosing_call(src, src.len() as u32).expect("call ctx");
        assert_eq!(ctx.active_parameter, 2);
        assert_eq!(&src[..=ctx.callee_offset as usize], "outer");

        let (params, ret) =
            split_function_signature("({ a: number, b: string }, number) => string[]")
                .expect("sig split");
        assert_eq!(params, vec!["{ a: number, b: string }", "number"]);
        assert_eq!(ret, "string[]");
    }

    #[test]
    fn extracts_folding_ranges_and_semantic_tokens_for_js_and_html() {
        let js = r#"import { a } from "./a.js";
import { b } from "./b.js";

/* Multi-line
 * comment block
 */
class Counter {
  inc(step) {
    const next = step + 1;
    return Math.max(next, 0);
  }
}
"#;
        let folds = extract_folding_ranges(js, "app.js");
        assert!(
            folds
                .iter()
                .any(|f| f.kind == FoldingRangeKindInfo::Imports),
            "expected Imports fold, got: {folds:?}"
        );
        assert!(
            folds
                .iter()
                .any(|f| f.kind == FoldingRangeKindInfo::Comment),
            "expected Comment fold, got: {folds:?}"
        );
        assert!(
            folds.iter().any(|f| f.kind == FoldingRangeKindInfo::Region),
            "expected Region fold, got: {folds:?}"
        );

        let res = analyze_source(js, "app.js");
        let tokens = extract_semantic_tokens(js, "app.js", &res);
        assert!(
            tokens.iter().any(|t| {
                &js[t.span.start as usize..t.span.end as usize] == "Counter"
                    && t.kind == SemanticTokenKind::Class
                    && (t.modifiers & semantic_modifiers::DECLARATION) != 0
            }),
            "expected Class declaration token for Counter, got: {tokens:?}"
        );
        assert!(
            tokens.iter().any(|t| {
                &js[t.span.start as usize..t.span.end as usize] == "step"
                    && t.kind == SemanticTokenKind::Parameter
            }),
            "expected Parameter token for step"
        );
        assert!(
            tokens.iter().any(|t| {
                &js[t.span.start as usize..t.span.end as usize] == "Math"
                    && (t.modifiers & semantic_modifiers::DEFAULT_LIBRARY) != 0
            }),
            "expected DEFAULT_LIBRARY token for Math"
        );
        assert!(
            tokens.iter().any(|t| {
                &js[t.span.start as usize..t.span.end as usize] == "max"
                    && t.kind == SemanticTokenKind::Method
            }),
            "expected Method token for Math.max"
        );
        // Tokens must be strictly sorted and non-overlapping.
        for pair in tokens.windows(2) {
            assert!(
                pair[0].span.end <= pair[1].span.start,
                "overlapping semantic tokens: {:?} vs {:?}",
                pair[0],
                pair[1]
            );
        }
    }
}

/// Category of a folding range (`textDocument/foldingRange`).
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Debug)]
pub enum FoldingRangeKindInfo {
    Comment,
    Imports,
    Region,
}

/// A multi-line foldable byte range in the host document.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Debug)]
pub struct FoldingRangeInfo {
    pub start_offset: u32,
    pub end_offset: u32,
    pub kind: FoldingRangeKindInfo,
}

/// Extract multi-line folding ranges for imports, comments, functions, classes, blocks, objects,
/// arrays, and HTML `<script>` blocks.
pub fn extract_folding_ranges(source: &str, filename: &str) -> Vec<FoldingRangeInfo> {
    let mut out = Vec::new();
    if is_html_filename(filename) {
        let extracted = extract_html_scripts(source);
        for entry in extracted.entries {
            if let ScriptEntry::Inline(script) = entry {
                if script.content.contains('\n') {
                    out.push(FoldingRangeInfo {
                        start_offset: script.base_offset,
                        end_offset: script.base_offset + script.content.len() as u32,
                        kind: FoldingRangeKindInfo::Region,
                    });
                }
                let st = match script.kind {
                    ScriptKind::Classic => SourceType::script(),
                    ScriptKind::Module => SourceType::mjs(),
                };
                collect_js_folding_ranges(script.content, st, script.base_offset, &mut out);
            }
        }
    } else {
        collect_js_folding_ranges(source, source_type_for_filename(filename), 0, &mut out);
    }

    out.sort();
    out.dedup();
    out
}

fn push_multiline_fold(
    slice: &str,
    raw: oxc_span::Span,
    base: u32,
    kind: FoldingRangeKindInfo,
    out: &mut Vec<FoldingRangeInfo>,
) {
    let s = (raw.start as usize).min(slice.len());
    let e = (raw.end as usize).min(slice.len());
    if s < e && slice[s..e].contains('\n') {
        out.push(FoldingRangeInfo {
            start_offset: raw.start.saturating_add(base),
            end_offset: raw.end.saturating_add(base),
            kind,
        });
    }
}

fn collect_js_folding_ranges(
    slice: &str,
    source_type: SourceType,
    base: u32,
    out: &mut Vec<FoldingRangeInfo>,
) {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, slice, source_type).parse();
    if parsed.fatal_error {
        return;
    }

    for comment in &parsed.program.comments {
        push_multiline_fold(
            slice,
            comment.span,
            base,
            FoldingRangeKindInfo::Comment,
            out,
        );
    }

    // Group contiguous `import` declarations into a single `Imports` fold.
    let mut imp_run: Option<(u32, u32, usize)> = None;
    for stmt in &parsed.program.body {
        if let Statement::ImportDeclaration(imp) = stmt {
            imp_run = match imp_run {
                Some((start, _, count)) => Some((start, imp.span.end, count + 1)),
                None => Some((imp.span.start, imp.span.end, 1)),
            };
        } else if let Some((start, end, count)) = imp_run.take()
            && (count >= 2 || slice[start as usize..end as usize].contains('\n'))
        {
            push_multiline_fold(
                slice,
                oxc_span::Span::new(start, end),
                base,
                FoldingRangeKindInfo::Imports,
                out,
            );
        }
    }
    if let Some((start, end, count)) = imp_run
        && (count >= 2 || slice[start as usize..end as usize].contains('\n'))
    {
        push_multiline_fold(
            slice,
            oxc_span::Span::new(start, end),
            base,
            FoldingRangeKindInfo::Imports,
            out,
        );
    }

    collect_stmt_folds(&parsed.program.body, slice, base, out);
}

fn collect_stmt_folds(
    stmts: &[Statement<'_>],
    slice: &str,
    base: u32,
    out: &mut Vec<FoldingRangeInfo>,
) {
    for stmt in stmts {
        match stmt {
            Statement::BlockStatement(b) => {
                push_multiline_fold(slice, b.span, base, FoldingRangeKindInfo::Region, out);
                collect_stmt_folds(&b.body, slice, base, out);
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    push_multiline_fold(slice, body.span, base, FoldingRangeKindInfo::Region, out);
                    collect_stmt_folds(&body.statements, slice, base, out);
                }
            }
            Statement::ClassDeclaration(c) => {
                collect_class_folds(c, slice, base, out);
            }
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(init) = &d.init {
                        collect_expr_folds(init, slice, base, out);
                    }
                }
            }
            Statement::ExpressionStatement(e) => {
                collect_expr_folds(&e.expression, slice, base, out);
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    collect_expr_folds(arg, slice, base, out);
                }
            }
            Statement::IfStatement(i) => {
                collect_expr_folds(&i.test, slice, base, out);
                collect_stmt_folds(std::slice::from_ref(&i.consequent), slice, base, out);
                if let Some(alt) = &i.alternate {
                    collect_stmt_folds(std::slice::from_ref(alt), slice, base, out);
                }
            }
            Statement::ForStatement(f) => {
                collect_stmt_folds(std::slice::from_ref(&f.body), slice, base, out);
            }
            Statement::ForInStatement(f) => {
                collect_stmt_folds(std::slice::from_ref(&f.body), slice, base, out);
            }
            Statement::ForOfStatement(f) => {
                collect_stmt_folds(std::slice::from_ref(&f.body), slice, base, out);
            }
            Statement::WhileStatement(w) => {
                collect_stmt_folds(std::slice::from_ref(&w.body), slice, base, out);
            }
            Statement::DoWhileStatement(d) => {
                collect_stmt_folds(std::slice::from_ref(&d.body), slice, base, out);
            }
            Statement::SwitchStatement(s) => {
                push_multiline_fold(slice, s.span, base, FoldingRangeKindInfo::Region, out);
                for c in &s.cases {
                    push_multiline_fold(slice, c.span, base, FoldingRangeKindInfo::Region, out);
                    collect_stmt_folds(&c.consequent, slice, base, out);
                }
            }
            Statement::TryStatement(t) => {
                push_multiline_fold(slice, t.block.span, base, FoldingRangeKindInfo::Region, out);
                collect_stmt_folds(&t.block.body, slice, base, out);
                if let Some(h) = &t.handler {
                    push_multiline_fold(
                        slice,
                        h.body.span,
                        base,
                        FoldingRangeKindInfo::Region,
                        out,
                    );
                    collect_stmt_folds(&h.body.body, slice, base, out);
                }
                if let Some(fin) = &t.finalizer {
                    push_multiline_fold(slice, fin.span, base, FoldingRangeKindInfo::Region, out);
                    collect_stmt_folds(&fin.body, slice, base, out);
                }
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(body) = &f.body {
                        push_multiline_fold(
                            slice,
                            body.span,
                            base,
                            FoldingRangeKindInfo::Region,
                            out,
                        );
                        collect_stmt_folds(&body.statements, slice, base, out);
                    }
                }
                Declaration::ClassDeclaration(c) => collect_class_folds(c, slice, base, out),
                Declaration::VariableDeclaration(v) => {
                    for d in &v.declarations {
                        if let Some(init) = &d.init {
                            collect_expr_folds(init, slice, base, out);
                        }
                    }
                }
                Declaration::TSInterfaceDeclaration(i) => {
                    push_multiline_fold(slice, i.span, base, FoldingRangeKindInfo::Region, out);
                }
                _ => {}
            },
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if let Some(body) = &f.body {
                        push_multiline_fold(
                            slice,
                            body.span,
                            base,
                            FoldingRangeKindInfo::Region,
                            out,
                        );
                        collect_stmt_folds(&body.statements, slice, base, out);
                    }
                }
                ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                    collect_class_folds(c, slice, base, out);
                }
                _ => {
                    if let Some(e) = exp.declaration.as_expression() {
                        collect_expr_folds(e, slice, base, out);
                    }
                }
            },
            Statement::TSInterfaceDeclaration(i) => {
                push_multiline_fold(slice, i.span, base, FoldingRangeKindInfo::Region, out);
            }
            Statement::TSNamespaceDeclaration(ns) => {
                push_multiline_fold(slice, ns.span, base, FoldingRangeKindInfo::Region, out);
                if let oxc_ast::ast::TSNamespaceDeclarationBody::TSModuleBlock(blk) = &ns.body {
                    collect_stmt_folds(&blk.body, slice, base, out);
                }
            }
            _ => {}
        }
    }
}

fn collect_class_folds(cls: &Class<'_>, slice: &str, base: u32, out: &mut Vec<FoldingRangeInfo>) {
    push_multiline_fold(
        slice,
        cls.body.span,
        base,
        FoldingRangeKindInfo::Region,
        out,
    );
    for elem in &cls.body.body {
        if let ClassElement::MethodDefinition(m) = elem
            && let Some(body) = &m.value.body
        {
            push_multiline_fold(slice, body.span, base, FoldingRangeKindInfo::Region, out);
            collect_stmt_folds(&body.statements, slice, base, out);
        }
    }
}

fn collect_expr_folds(
    expr: &Expression<'_>,
    slice: &str,
    base: u32,
    out: &mut Vec<FoldingRangeInfo>,
) {
    match expr {
        Expression::ObjectExpression(obj) => {
            push_multiline_fold(slice, obj.span, base, FoldingRangeKindInfo::Region, out);
            for p in &obj.properties {
                match p {
                    ObjectPropertyKind::ObjectProperty(prop) => {
                        collect_expr_folds(&prop.value, slice, base, out);
                    }
                    ObjectPropertyKind::MethodProperty(m) => {
                        if let Some(body) = &m.value.body {
                            push_multiline_fold(
                                slice,
                                body.span,
                                base,
                                FoldingRangeKindInfo::Region,
                                out,
                            );
                            collect_stmt_folds(&body.statements, slice, base, out);
                        }
                    }
                    ObjectPropertyKind::SpreadProperty(s) => {
                        collect_expr_folds(&s.argument, slice, base, out);
                    }
                }
            }
        }
        Expression::ArrayExpression(arr) => {
            push_multiline_fold(slice, arr.span, base, FoldingRangeKindInfo::Region, out);
            for el in &arr.elements {
                if let Some(e) = el.as_expression() {
                    collect_expr_folds(e, slice, base, out);
                }
            }
        }
        Expression::ArrowFunctionExpression(a) => match &a.body {
            oxc_ast::ast::ArrowFunctionBody::FunctionBody(body) => {
                push_multiline_fold(slice, body.span, base, FoldingRangeKindInfo::Region, out);
                collect_stmt_folds(&body.statements, slice, base, out);
            }
            other => {
                if let Some(e) = other.as_expression() {
                    collect_expr_folds(e, slice, base, out);
                }
            }
        },
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                push_multiline_fold(slice, body.span, base, FoldingRangeKindInfo::Region, out);
                collect_stmt_folds(&body.statements, slice, base, out);
            }
        }
        Expression::ClassExpression(c) => collect_class_folds(c, slice, base, out),
        Expression::CallExpression(c) => {
            collect_expr_folds(&c.callee, slice, base, out);
            for arg in &c.arguments {
                if let Some(e) = arg.as_expression() {
                    collect_expr_folds(e, slice, base, out);
                }
            }
        }
        Expression::AssignmentExpression(a) => collect_expr_folds(&a.right, slice, base, out),
        Expression::ParenthesizedExpression(p) => {
            collect_expr_folds(&p.expression, slice, base, out);
        }
        Expression::AwaitExpression(a) => collect_expr_folds(&a.argument, slice, base, out),
        _ => {}
    }
}

/// Semantic token type index (matches the LSP `SemanticTokensLegend` order).
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Debug)]
#[repr(u32)]
pub enum SemanticTokenKind {
    Namespace = 0,
    Class = 1,
    Interface = 2,
    Parameter = 3,
    Variable = 4,
    Property = 5,
    Function = 6,
    Method = 7,
}

/// Bitflag modifiers for semantic tokens (matches the LSP `SemanticTokensLegend` order).
pub mod semantic_modifiers {
    pub const DECLARATION: u32 = 1 << 0;
    pub const READONLY: u32 = 1 << 1;
    pub const DEFAULT_LIBRARY: u32 = 1 << 2;
}

/// A single semantic token positioned at an exact UTF-8 byte span in the host document.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Debug)]
pub struct SemanticTokenInfo {
    pub span: Span,
    pub kind: SemanticTokenKind,
    pub modifiers: u32,
}

/// Extract sorted, non-overlapping semantic tokens for JS, `.d.ts`, or HTML `<script>` files
/// backed by both syntax declarations and inferred semantic types.
pub fn extract_semantic_tokens(
    source: &str,
    filename: &str,
    res: &AnalysisResult,
) -> Vec<SemanticTokenInfo> {
    let type_by_span: HashMap<Span, &str> = res
        .bindings
        .iter()
        .map(|b| (b.span, b.inferred_type.as_str()))
        .collect();
    let global_types: HashMap<&str, &str> = res
        .global_completions
        .iter()
        .map(|(n, t)| (n.as_str(), t.as_str()))
        .collect();

    let mut decl_kinds: HashMap<Span, (SemanticTokenKind, u32)> = HashMap::new();
    let mut raw_tokens: Vec<SemanticTokenInfo> = Vec::new();

    if is_html_filename(filename) {
        let extracted = extract_html_scripts(source);
        for entry in extracted.entries {
            if let ScriptEntry::Inline(script) = entry {
                let st = match script.kind {
                    ScriptKind::Classic => SourceType::script(),
                    ScriptKind::Module => SourceType::mjs(),
                };
                collect_js_semantic_tokens(
                    script.content,
                    st,
                    script.base_offset,
                    &type_by_span,
                    &mut decl_kinds,
                    &mut raw_tokens,
                );
            }
        }
    } else {
        collect_js_semantic_tokens(
            source,
            source_type_for_filename(filename),
            0,
            &type_by_span,
            &mut decl_kinds,
            &mut raw_tokens,
        );
    }

    // Add reference tokens inheriting their declaration's semantic kind & readonly modifier.
    for r in &res.references {
        let (kind, mods) = decl_kinds.get(&r.target_span).copied().unwrap_or_else(|| {
            let ty = type_by_span.get(&r.target_span).copied().unwrap_or("");
            (classify_semantic_kind(&r.name, ty), 0)
        });
        raw_tokens.push(SemanticTokenInfo {
            span: r.span,
            kind,
            modifiers: mods & !semantic_modifiers::DECLARATION,
        });
    }

    // Add default-library global tokens (Math, console, document, fetch, Promise, ...).
    for g in &res.global_references {
        let inferred_ty = global_types
            .get(g.name.as_str())
            .copied()
            .or_else(|| res.type_at_offset(g.span.start).map(|(t, _)| t));
        if let Some(ty) = inferred_ty
            && ty != "unknown"
            && ty != "error"
        {
            let kind = if matches!(
                g.name.as_str(),
                "Math" | "JSON" | "Reflect" | "Intl" | "Atomics" | "console"
            ) {
                SemanticTokenKind::Namespace
            } else {
                classify_semantic_kind(&g.name, ty)
            };
            raw_tokens.push(SemanticTokenInfo {
                span: g.span,
                kind,
                modifiers: semantic_modifiers::DEFAULT_LIBRARY | semantic_modifiers::READONLY,
            });
        }
    }

    // Filter to valid single-line spans, sort deterministically, and drop overlaps.
    raw_tokens.retain(|t| {
        let s = t.span.start as usize;
        let e = t.span.end as usize;
        s < e && e <= source.len() && !source[s..e].contains('\n')
    });
    raw_tokens.sort_by_key(|t| (t.span.start, t.span.end, t.kind));

    let mut out: Vec<SemanticTokenInfo> = Vec::with_capacity(raw_tokens.len());
    let mut last_end = 0u32;
    for tok in raw_tokens {
        if tok.span.start < last_end {
            continue;
        }
        last_end = tok.span.end;
        out.push(tok);
    }
    out
}

fn classify_semantic_kind(name: &str, ty: &str) -> SemanticTokenKind {
    if ty.starts_with("class ") || ty.starts_with("new ") {
        SemanticTokenKind::Class
    } else if ty.contains("=>") {
        SemanticTokenKind::Function
    } else if name.starts_with(|c: char| c.is_ascii_uppercase())
        && name.chars().any(|c| c.is_ascii_lowercase())
    {
        SemanticTokenKind::Class
    } else {
        SemanticTokenKind::Variable
    }
}

fn collect_js_semantic_tokens(
    slice: &str,
    source_type: SourceType,
    base: u32,
    type_by_span: &HashMap<Span, &str>,
    decl_kinds: &mut HashMap<Span, (SemanticTokenKind, u32)>,
    out: &mut Vec<SemanticTokenInfo>,
) {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, slice, source_type).parse();
    if parsed.fatal_error {
        return;
    }
    collect_stmt_sem_tokens(&parsed.program.body, base, type_by_span, decl_kinds, out);
}

fn record_decl_token(
    span: Span,
    kind: SemanticTokenKind,
    base_mods: u32,
    decl_kinds: &mut HashMap<Span, (SemanticTokenKind, u32)>,
    out: &mut Vec<SemanticTokenInfo>,
) {
    decl_kinds.insert(span, (kind, base_mods));
    out.push(SemanticTokenInfo {
        span,
        kind,
        modifiers: base_mods | semantic_modifiers::DECLARATION,
    });
}

fn collect_param_sem_tokens(
    params: &oxc_ast::ast::FormalParameters<'_>,
    base: u32,
    decl_kinds: &mut HashMap<Span, (SemanticTokenKind, u32)>,
    out: &mut Vec<SemanticTokenInfo>,
) {
    for item in &params.items {
        collect_binding_pattern_sem_tokens(
            &item.pattern,
            SemanticTokenKind::Parameter,
            0,
            base,
            decl_kinds,
            out,
        );
    }
    if let Some(rest) = &params.rest {
        collect_binding_pattern_sem_tokens(
            &rest.rest.argument,
            SemanticTokenKind::Parameter,
            0,
            base,
            decl_kinds,
            out,
        );
    }
}

fn collect_binding_pattern_sem_tokens(
    pat: &BindingPattern<'_>,
    kind: SemanticTokenKind,
    base_mods: u32,
    base: u32,
    decl_kinds: &mut HashMap<Span, (SemanticTokenKind, u32)>,
    out: &mut Vec<SemanticTokenInfo>,
) {
    match pat {
        BindingPattern::BindingIdentifier(id) => {
            record_decl_token(shift(id.span, base), kind, base_mods, decl_kinds, out);
        }
        BindingPattern::AssignmentPattern(a) => {
            collect_binding_pattern_sem_tokens(&a.left, kind, base_mods, base, decl_kinds, out);
        }
        BindingPattern::ObjectPattern(o) => {
            for p in &o.properties {
                collect_binding_pattern_sem_tokens(
                    &p.value, kind, base_mods, base, decl_kinds, out,
                );
            }
            if let Some(r) = &o.rest {
                collect_binding_pattern_sem_tokens(
                    &r.argument,
                    kind,
                    base_mods,
                    base,
                    decl_kinds,
                    out,
                );
            }
        }
        BindingPattern::ArrayPattern(a) => {
            for el in &a.elements {
                if let Some(pat) = el.as_binding_pattern() {
                    collect_binding_pattern_sem_tokens(pat, kind, base_mods, base, decl_kinds, out);
                }
            }
            if let Some(r) = &a.rest {
                collect_binding_pattern_sem_tokens(
                    &r.argument,
                    kind,
                    base_mods,
                    base,
                    decl_kinds,
                    out,
                );
            }
        }
    }
}

fn collect_stmt_sem_tokens(
    stmts: &[Statement<'_>],
    base: u32,
    type_by_span: &HashMap<Span, &str>,
    decl_kinds: &mut HashMap<Span, (SemanticTokenKind, u32)>,
    out: &mut Vec<SemanticTokenInfo>,
) {
    for stmt in stmts {
        match stmt {
            Statement::ImportDeclaration(imp) => {
                if let Some(specs) = &imp.specifiers {
                    for s in specs {
                        let (id_span, name, is_ns) = match s {
                            ImportDeclarationSpecifier::ImportDefaultSpecifier(d) => {
                                (shift(d.local.span, base), d.local.name.as_str(), false)
                            }
                            ImportDeclarationSpecifier::ImportNamespaceSpecifier(n) => {
                                (shift(n.local.span, base), n.local.name.as_str(), true)
                            }
                            ImportDeclarationSpecifier::ImportSpecifier(named) => (
                                shift(named.local.span, base),
                                named.local.name.as_str(),
                                false,
                            ),
                        };
                        let kind = if is_ns {
                            SemanticTokenKind::Namespace
                        } else {
                            let ty = type_by_span.get(&id_span).copied().unwrap_or("");
                            classify_semantic_kind(name, ty)
                        };
                        record_decl_token(
                            id_span,
                            kind,
                            semantic_modifiers::READONLY,
                            decl_kinds,
                            out,
                        );
                    }
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id {
                    record_decl_token(
                        shift(id.span, base),
                        SemanticTokenKind::Function,
                        semantic_modifiers::READONLY,
                        decl_kinds,
                        out,
                    );
                }
                collect_param_sem_tokens(&f.params, base, decl_kinds, out);
                if let Some(body) = &f.body {
                    collect_stmt_sem_tokens(&body.statements, base, type_by_span, decl_kinds, out);
                }
            }
            Statement::ClassDeclaration(c) => {
                collect_class_sem_tokens(c, base, type_by_span, decl_kinds, out);
            }
            Statement::VariableDeclaration(v) => {
                collect_var_sem_tokens(v, base, type_by_span, decl_kinds, out);
            }
            Statement::ExpressionStatement(e) => {
                collect_expr_sem_tokens(&e.expression, base, type_by_span, decl_kinds, out);
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    collect_expr_sem_tokens(arg, base, type_by_span, decl_kinds, out);
                }
            }
            Statement::BlockStatement(b) => {
                collect_stmt_sem_tokens(&b.body, base, type_by_span, decl_kinds, out);
            }
            Statement::IfStatement(i) => {
                collect_expr_sem_tokens(&i.test, base, type_by_span, decl_kinds, out);
                collect_stmt_sem_tokens(
                    std::slice::from_ref(&i.consequent),
                    base,
                    type_by_span,
                    decl_kinds,
                    out,
                );
                if let Some(alt) = &i.alternate {
                    collect_stmt_sem_tokens(
                        std::slice::from_ref(alt),
                        base,
                        type_by_span,
                        decl_kinds,
                        out,
                    );
                }
            }
            Statement::ForStatement(f) => {
                if let Some(oxc_ast::ast::ForStatementInit::VariableDeclaration(v)) = &f.init {
                    collect_var_sem_tokens(v, base, type_by_span, decl_kinds, out);
                }
                if let Some(t) = &f.test {
                    collect_expr_sem_tokens(t, base, type_by_span, decl_kinds, out);
                }
                if let Some(u) = &f.update {
                    collect_expr_sem_tokens(u, base, type_by_span, decl_kinds, out);
                }
                collect_stmt_sem_tokens(
                    std::slice::from_ref(&f.body),
                    base,
                    type_by_span,
                    decl_kinds,
                    out,
                );
            }
            Statement::ForOfStatement(f) => {
                if let oxc_ast::ast::ForStatementLeft::VariableDeclaration(v) = &f.left {
                    collect_var_sem_tokens(v, base, type_by_span, decl_kinds, out);
                }
                collect_expr_sem_tokens(&f.right, base, type_by_span, decl_kinds, out);
                collect_stmt_sem_tokens(
                    std::slice::from_ref(&f.body),
                    base,
                    type_by_span,
                    decl_kinds,
                    out,
                );
            }
            Statement::ForInStatement(f) => {
                if let oxc_ast::ast::ForStatementLeft::VariableDeclaration(v) = &f.left {
                    collect_var_sem_tokens(v, base, type_by_span, decl_kinds, out);
                }
                collect_expr_sem_tokens(&f.right, base, type_by_span, decl_kinds, out);
                collect_stmt_sem_tokens(
                    std::slice::from_ref(&f.body),
                    base,
                    type_by_span,
                    decl_kinds,
                    out,
                );
            }
            Statement::WhileStatement(w) => {
                collect_expr_sem_tokens(&w.test, base, type_by_span, decl_kinds, out);
                collect_stmt_sem_tokens(
                    std::slice::from_ref(&w.body),
                    base,
                    type_by_span,
                    decl_kinds,
                    out,
                );
            }
            Statement::TryStatement(t) => {
                collect_stmt_sem_tokens(&t.block.body, base, type_by_span, decl_kinds, out);
                if let Some(h) = &t.handler {
                    if let Some(p) = &h.param {
                        collect_binding_pattern_sem_tokens(
                            &p.pattern,
                            SemanticTokenKind::Variable,
                            0,
                            base,
                            decl_kinds,
                            out,
                        );
                    }
                    collect_stmt_sem_tokens(&h.body.body, base, type_by_span, decl_kinds, out);
                }
                if let Some(fin) = &t.finalizer {
                    collect_stmt_sem_tokens(&fin.body, base, type_by_span, decl_kinds, out);
                }
            }
            Statement::SwitchStatement(s) => {
                collect_expr_sem_tokens(&s.discriminant, base, type_by_span, decl_kinds, out);
                for c in &s.cases {
                    if let Some(t) = &c.test {
                        collect_expr_sem_tokens(t, base, type_by_span, decl_kinds, out);
                    }
                    collect_stmt_sem_tokens(&c.consequent, base, type_by_span, decl_kinds, out);
                }
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id {
                        record_decl_token(
                            shift(id.span, base),
                            SemanticTokenKind::Function,
                            semantic_modifiers::READONLY,
                            decl_kinds,
                            out,
                        );
                    }
                    collect_param_sem_tokens(&f.params, base, decl_kinds, out);
                    if let Some(body) = &f.body {
                        collect_stmt_sem_tokens(
                            &body.statements,
                            base,
                            type_by_span,
                            decl_kinds,
                            out,
                        );
                    }
                }
                Declaration::ClassDeclaration(c) => {
                    collect_class_sem_tokens(c, base, type_by_span, decl_kinds, out);
                }
                Declaration::VariableDeclaration(v) => {
                    collect_var_sem_tokens(v, base, type_by_span, decl_kinds, out);
                }
                Declaration::TSInterfaceDeclaration(i) => {
                    record_decl_token(
                        shift(i.id.span, base),
                        SemanticTokenKind::Interface,
                        semantic_modifiers::READONLY,
                        decl_kinds,
                        out,
                    );
                }
                Declaration::TSTypeAliasDeclaration(a) => {
                    record_decl_token(
                        shift(a.id.span, base),
                        SemanticTokenKind::Interface,
                        semantic_modifiers::READONLY,
                        decl_kinds,
                        out,
                    );
                }
                Declaration::TSNamespaceDeclaration(ns) => {
                    record_decl_token(
                        shift(ns.id.span, base),
                        SemanticTokenKind::Namespace,
                        semantic_modifiers::READONLY,
                        decl_kinds,
                        out,
                    );
                }
                _ => {}
            },
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id {
                        record_decl_token(
                            shift(id.span, base),
                            SemanticTokenKind::Function,
                            semantic_modifiers::READONLY,
                            decl_kinds,
                            out,
                        );
                    }
                    collect_param_sem_tokens(&f.params, base, decl_kinds, out);
                    if let Some(body) = &f.body {
                        collect_stmt_sem_tokens(
                            &body.statements,
                            base,
                            type_by_span,
                            decl_kinds,
                            out,
                        );
                    }
                }
                ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                    collect_class_sem_tokens(c, base, type_by_span, decl_kinds, out);
                }
                _ => {
                    if let Some(e) = exp.declaration.as_expression() {
                        collect_expr_sem_tokens(e, base, type_by_span, decl_kinds, out);
                    }
                }
            },
            Statement::TSInterfaceDeclaration(i) => {
                record_decl_token(
                    shift(i.id.span, base),
                    SemanticTokenKind::Interface,
                    semantic_modifiers::READONLY,
                    decl_kinds,
                    out,
                );
            }
            Statement::TSTypeAliasDeclaration(a) => {
                record_decl_token(
                    shift(a.id.span, base),
                    SemanticTokenKind::Interface,
                    semantic_modifiers::READONLY,
                    decl_kinds,
                    out,
                );
            }
            Statement::TSNamespaceDeclaration(ns) => {
                record_decl_token(
                    shift(ns.id.span, base),
                    SemanticTokenKind::Namespace,
                    semantic_modifiers::READONLY,
                    decl_kinds,
                    out,
                );
            }
            _ => {}
        }
    }
}

fn collect_class_sem_tokens(
    cls: &Class<'_>,
    base: u32,
    type_by_span: &HashMap<Span, &str>,
    decl_kinds: &mut HashMap<Span, (SemanticTokenKind, u32)>,
    out: &mut Vec<SemanticTokenInfo>,
) {
    if let Some(id) = &cls.id {
        record_decl_token(
            shift(id.span, base),
            SemanticTokenKind::Class,
            semantic_modifiers::READONLY,
            decl_kinds,
            out,
        );
    }
    for elem in &cls.body.body {
        match elem {
            ClassElement::MethodDefinition(m) => {
                if let PropertyKey::StaticIdentifier(id) = &m.key {
                    out.push(SemanticTokenInfo {
                        span: shift(id.span, base),
                        kind: SemanticTokenKind::Method,
                        modifiers: semantic_modifiers::DECLARATION,
                    });
                }
                collect_param_sem_tokens(&m.value.params, base, decl_kinds, out);
                if let Some(body) = &m.value.body {
                    collect_stmt_sem_tokens(&body.statements, base, type_by_span, decl_kinds, out);
                }
            }
            ClassElement::PropertyDefinition(p) => {
                if let PropertyKey::StaticIdentifier(id) = &p.key {
                    out.push(SemanticTokenInfo {
                        span: shift(id.span, base),
                        kind: SemanticTokenKind::Property,
                        modifiers: semantic_modifiers::DECLARATION,
                    });
                }
                if let Some(v) = &p.value {
                    collect_expr_sem_tokens(v, base, type_by_span, decl_kinds, out);
                }
            }
            _ => {}
        }
    }
}

fn collect_var_sem_tokens(
    v: &oxc_ast::ast::VariableDeclaration<'_>,
    base: u32,
    type_by_span: &HashMap<Span, &str>,
    decl_kinds: &mut HashMap<Span, (SemanticTokenKind, u32)>,
    out: &mut Vec<SemanticTokenInfo>,
) {
    let base_mods = if v.kind == VariableDeclarationKind::Const {
        semantic_modifiers::READONLY
    } else {
        0
    };
    for d in &v.declarations {
        if let BindingPattern::BindingIdentifier(id) = &d.id {
            let sp = shift(id.span, base);
            let kind = match &d.init {
                Some(
                    Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_),
                ) => SemanticTokenKind::Function,
                Some(Expression::ClassExpression(_)) => SemanticTokenKind::Class,
                _ => {
                    let ty = type_by_span.get(&sp).copied().unwrap_or("");
                    classify_semantic_kind(id.name.as_str(), ty)
                }
            };
            record_decl_token(sp, kind, base_mods, decl_kinds, out);
        } else {
            collect_binding_pattern_sem_tokens(
                &d.id,
                SemanticTokenKind::Variable,
                base_mods,
                base,
                decl_kinds,
                out,
            );
        }
        if let Some(init) = &d.init {
            collect_expr_sem_tokens(init, base, type_by_span, decl_kinds, out);
        }
    }
}

fn collect_expr_sem_tokens(
    expr: &Expression<'_>,
    base: u32,
    type_by_span: &HashMap<Span, &str>,
    decl_kinds: &mut HashMap<Span, (SemanticTokenKind, u32)>,
    out: &mut Vec<SemanticTokenInfo>,
) {
    match expr {
        Expression::CallExpression(c) => {
            if let Expression::StaticMemberExpression(m) = &c.callee {
                collect_expr_sem_tokens(&m.object, base, type_by_span, decl_kinds, out);
                out.push(SemanticTokenInfo {
                    span: shift(m.property.span, base),
                    kind: SemanticTokenKind::Method,
                    modifiers: 0,
                });
            } else {
                collect_expr_sem_tokens(&c.callee, base, type_by_span, decl_kinds, out);
            }
            for arg in &c.arguments {
                if let Some(e) = arg.as_expression() {
                    collect_expr_sem_tokens(e, base, type_by_span, decl_kinds, out);
                }
            }
        }
        Expression::NewExpression(n) => {
            collect_expr_sem_tokens(&n.callee, base, type_by_span, decl_kinds, out);
            for arg in &n.arguments {
                if let Some(e) = arg.as_expression() {
                    collect_expr_sem_tokens(e, base, type_by_span, decl_kinds, out);
                }
            }
        }
        Expression::StaticMemberExpression(m) => {
            collect_expr_sem_tokens(&m.object, base, type_by_span, decl_kinds, out);
            out.push(SemanticTokenInfo {
                span: shift(m.property.span, base),
                kind: SemanticTokenKind::Property,
                modifiers: 0,
            });
        }
        Expression::ComputedMemberExpression(m) => {
            collect_expr_sem_tokens(&m.object, base, type_by_span, decl_kinds, out);
            collect_expr_sem_tokens(&m.expression, base, type_by_span, decl_kinds, out);
        }
        Expression::ObjectExpression(obj) => {
            for p in &obj.properties {
                match p {
                    ObjectPropertyKind::ObjectProperty(prop) => {
                        if let PropertyKey::StaticIdentifier(id) = &prop.key {
                            let kind = if matches!(
                                prop.value,
                                Expression::ArrowFunctionExpression(_)
                                    | Expression::FunctionExpression(_)
                            ) {
                                SemanticTokenKind::Method
                            } else {
                                SemanticTokenKind::Property
                            };
                            out.push(SemanticTokenInfo {
                                span: shift(id.span, base),
                                kind,
                                modifiers: semantic_modifiers::DECLARATION,
                            });
                        }
                        collect_expr_sem_tokens(&prop.value, base, type_by_span, decl_kinds, out);
                    }
                    ObjectPropertyKind::MethodProperty(m) => {
                        if let PropertyKey::StaticIdentifier(id) = &m.key {
                            out.push(SemanticTokenInfo {
                                span: shift(id.span, base),
                                kind: SemanticTokenKind::Method,
                                modifiers: semantic_modifiers::DECLARATION,
                            });
                        }
                        collect_param_sem_tokens(&m.value.params, base, decl_kinds, out);
                        if let Some(body) = &m.value.body {
                            collect_stmt_sem_tokens(
                                &body.statements,
                                base,
                                type_by_span,
                                decl_kinds,
                                out,
                            );
                        }
                    }
                    ObjectPropertyKind::SpreadProperty(s) => {
                        collect_expr_sem_tokens(&s.argument, base, type_by_span, decl_kinds, out);
                    }
                }
            }
        }
        Expression::ArrayExpression(arr) => {
            for el in &arr.elements {
                if let Some(e) = el.as_expression() {
                    collect_expr_sem_tokens(e, base, type_by_span, decl_kinds, out);
                }
            }
        }
        Expression::ArrowFunctionExpression(a) => {
            collect_param_sem_tokens(&a.params, base, decl_kinds, out);
            match &a.body {
                oxc_ast::ast::ArrowFunctionBody::FunctionBody(body) => {
                    collect_stmt_sem_tokens(&body.statements, base, type_by_span, decl_kinds, out);
                }
                other => {
                    if let Some(e) = other.as_expression() {
                        collect_expr_sem_tokens(e, base, type_by_span, decl_kinds, out);
                    }
                }
            }
        }
        Expression::FunctionExpression(f) => {
            collect_param_sem_tokens(&f.params, base, decl_kinds, out);
            if let Some(body) = &f.body {
                collect_stmt_sem_tokens(&body.statements, base, type_by_span, decl_kinds, out);
            }
        }
        Expression::ClassExpression(c) => {
            collect_class_sem_tokens(c, base, type_by_span, decl_kinds, out);
        }
        Expression::BinaryExpression(b) => {
            collect_expr_sem_tokens(&b.left, base, type_by_span, decl_kinds, out);
            collect_expr_sem_tokens(&b.right, base, type_by_span, decl_kinds, out);
        }
        Expression::LogicalExpression(l) => {
            collect_expr_sem_tokens(&l.left, base, type_by_span, decl_kinds, out);
            collect_expr_sem_tokens(&l.right, base, type_by_span, decl_kinds, out);
        }
        Expression::ConditionalExpression(c) => {
            collect_expr_sem_tokens(&c.test, base, type_by_span, decl_kinds, out);
            collect_expr_sem_tokens(&c.consequent, base, type_by_span, decl_kinds, out);
            collect_expr_sem_tokens(&c.alternate, base, type_by_span, decl_kinds, out);
        }
        Expression::AssignmentExpression(a) => {
            collect_expr_sem_tokens(&a.right, base, type_by_span, decl_kinds, out);
        }
        Expression::UnaryExpression(u) => {
            collect_expr_sem_tokens(&u.argument, base, type_by_span, decl_kinds, out);
        }
        Expression::ParenthesizedExpression(p) => {
            collect_expr_sem_tokens(&p.expression, base, type_by_span, decl_kinds, out);
        }
        Expression::AwaitExpression(a) => {
            collect_expr_sem_tokens(&a.argument, base, type_by_span, decl_kinds, out);
        }
        Expression::TemplateLiteral(t) => {
            for e in &t.expressions {
                collect_expr_sem_tokens(e, base, type_by_span, decl_kinds, out);
            }
        }
        _ => {}
    }
}
