use std::collections::{BTreeMap, HashMap};

use jscheck_types::Span;
use oxc_allocator::Allocator;
use oxc_diagnostics::OxcDiagnostic;
use oxc_parser::Parser;
use oxc_semantic::SemanticBuilder;
use oxc_span::{GetSpan, SourceType};

use crate::html::{ScriptEntry, ScriptKind, extract_html_scripts, is_html_filename};
use crate::infer::{ScriptEnv, infer_program_with_env};
use crate::jsdoc::JsdocIndex;
use crate::module::ModuleSummary;
use crate::{AnalysisResult, Diagnostic, GlobalReference, SymbolReference};

/// Controls which optional IDE tables are materialized during file analysis.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct AnalyzeOptions {
    /// Populate browser/DOM globals (`window`, `document`, `HTMLElement`, etc.).
    pub include_dom: bool,
    /// Materialize per-binding/expression hover strings and `oxc_semantic` reference tables.
    pub collect_hovers: bool,
    /// Materialize binding info (`bindings`) even when full hover/reference tables are skipped.
    pub collect_bindings: bool,
    /// Materialize per-expression structural member lists for every expression.
    pub collect_members: bool,
    /// Targeted byte offset for single-expression dot-completion (`collect_type_members` runs
    /// only on the narrowest expression covering this offset instead of the whole file).
    pub member_offset: Option<u32>,
    /// Materialize in-scope global completion entries (needed for identifier completion).
    pub collect_globals: bool,
    /// Build and fingerprint a compacted [`ModuleSummary`] (skipped for ephemeral queries).
    pub collect_summary: bool,
}

impl AnalyzeOptions {
    /// Fast diagnostics + summary-only mode (used by `jscheck check` and dependency summaries).
    pub const fn diagnostics_only(include_dom: bool) -> Self {
        Self {
            include_dom,
            collect_hovers: false,
            collect_bindings: false,
            collect_members: false,
            member_offset: None,
            collect_globals: false,
            collect_summary: true,
        }
    }

    /// Standard IDE mode (diagnostics + hover + definitions/references, without eager members).
    pub const fn ide(include_dom: bool) -> Self {
        Self {
            include_dom,
            collect_hovers: true,
            collect_bindings: true,
            collect_members: false,
            member_offset: None,
            collect_globals: false,
            collect_summary: true,
        }
    }

    /// Full completion mode (includes structural member tables for all expressions).
    pub const fn completion(include_dom: bool) -> Self {
        Self {
            include_dom,
            collect_hovers: true,
            collect_bindings: true,
            collect_members: true,
            member_offset: None,
            collect_globals: true,
            collect_summary: false,
        }
    }

    /// Targeted dot-completion mode: runs `collect_type_members` only for the narrowest
    /// expression covering `offset`, skipping hover formatting, semantic node tables,
    /// global completion formatting, and summary compaction.
    pub const fn dot_completion(include_dom: bool, offset: u32) -> Self {
        Self {
            include_dom,
            collect_hovers: false,
            collect_bindings: false,
            collect_members: false,
            member_offset: Some(offset),
            collect_globals: false,
            collect_summary: false,
        }
    }

    /// Identifier-completion mode: collects local bindings and in-scope globals without
    /// structural member tables, semantic node references, or summary compaction.
    pub const fn ident_completion(include_dom: bool) -> Self {
        Self {
            include_dom,
            collect_hovers: false,
            collect_bindings: true,
            collect_members: false,
            member_offset: None,
            collect_globals: true,
            collect_summary: false,
        }
    }
}

/// Parse and analyze a standalone JavaScript or HTML source file without resolving external imports.
pub fn analyze_source(source: &str, filename: &str) -> AnalysisResult {
    if is_html_filename(filename) {
        let empty = HashMap::new();
        return analyze_html_with_deps(source, &empty, &empty);
    }

    let empty = HashMap::new();
    analyze_module_with_imports(source, filename, &empty, false).0
}

/// Analyze a single JavaScript module or script using pre-computed dependency summaries,
/// returning both its [`AnalysisResult`] and its compacted [`ModuleSummary`].
pub fn analyze_module_with_imports(
    source: &str,
    filename: &str,
    imports: &HashMap<String, &ModuleSummary>,
    include_dom: bool,
) -> (AnalysisResult, ModuleSummary) {
    analyze_module_with_options(source, filename, imports, AnalyzeOptions::ide(include_dom))
}

/// Analyze a single JavaScript module or script with explicit [`AnalyzeOptions`].
pub fn analyze_module_with_options(
    source: &str,
    filename: &str,
    imports: &HashMap<String, &ModuleSummary>,
    options: AnalyzeOptions,
) -> (AnalysisResult, ModuleSummary) {
    analyze_module_with_ambient(source, filename, imports, &[], options)
}

/// Analyze a single JavaScript module or script with explicit [`AnalyzeOptions`] and
/// optional ambient `.d.ts` global summaries injected into the environment.
pub fn analyze_module_with_ambient(
    source: &str,
    filename: &str,
    imports: &HashMap<String, &ModuleSummary>,
    ambient_globals: &[&ModuleSummary],
    options: AnalyzeOptions,
) -> (AnalysisResult, ModuleSummary) {
    let source_type = source_type_for_filename(filename);
    let mut env = ScriptEnv::with_builtins(options.include_dom);
    for &ambient in ambient_globals {
        env.inject_classic_script_summary(ambient);
    }
    analyze_js_slice(
        source,
        source_type,
        0,
        &mut env,
        true,
        false,
        imports,
        options,
    )
}

/// Analyze an HTML document by walking all `<script>` elements (external `src` and inline)
/// in exact document order:
/// - External classic `<script src="...">` entries inject their top-level `globals` and `classes`
///   from `external_scripts` into the shared document environment (missing/CDN scripts are skipped).
/// - Inline classic `<script>` blocks read from and write to that shared document environment.
/// - Inline `<script type="module">` blocks run in isolated module scopes with access to browser
///   DOM globals and `module_imports`.
pub fn analyze_html_with_deps(
    html: &str,
    external_scripts: &HashMap<String, &ModuleSummary>,
    module_imports: &HashMap<String, &ModuleSummary>,
) -> AnalysisResult {
    analyze_html_with_options(
        html,
        external_scripts,
        module_imports,
        AnalyzeOptions::ide(true),
    )
}

/// Analyze an HTML document with explicit [`AnalyzeOptions`].
pub fn analyze_html_with_options(
    html: &str,
    external_scripts: &HashMap<String, &ModuleSummary>,
    module_imports: &HashMap<String, &ModuleSummary>,
    options: AnalyzeOptions,
) -> AnalysisResult {
    analyze_html_with_ambient(html, external_scripts, module_imports, &[], options)
}

/// Analyze an HTML document with explicit [`AnalyzeOptions`] and optional ambient `.d.ts`
/// global summaries (e.g., workspace `globals.d.ts` typing CDN `<script>` libraries).
pub fn analyze_html_with_ambient(
    html: &str,
    external_scripts: &HashMap<String, &ModuleSummary>,
    module_imports: &HashMap<String, &ModuleSummary>,
    ambient_globals: &[&ModuleSummary],
    options: AnalyzeOptions,
) -> AnalysisResult {
    let extracted = extract_html_scripts(html);
    let mut combined = AnalysisResult::default();
    let mut shared_env = ScriptEnv::with_builtins(true);
    for &ambient in ambient_globals {
        shared_env.inject_classic_script_summary(ambient);
    }

    for entry in extracted.entries {
        match entry {
            ScriptEntry::External {
                kind: ScriptKind::Classic,
                src,
                ..
            } => {
                if let Some(&summary) = external_scripts.get(&src) {
                    shared_env.inject_classic_script_summary(summary);
                }
            }
            ScriptEntry::External {
                kind: ScriptKind::Module,
                ..
            } => {
                // External module scripts have isolated scopes and do not pollute document globals.
            }
            ScriptEntry::Inline(script) => {
                // For targeted dot-completion, stop once we pass the script containing the cursor.
                if let Some(target_offset) = options.member_offset
                    && script.base_offset > target_offset
                {
                    break;
                }
                let (source_type, read_globals, write_globals) = match script.kind {
                    ScriptKind::Classic => (SourceType::script(), true, true),
                    ScriptKind::Module => (SourceType::mjs(), true, false),
                };
                let (part, _) = analyze_js_slice(
                    script.content,
                    source_type,
                    script.base_offset,
                    &mut shared_env,
                    read_globals,
                    write_globals,
                    module_imports,
                    options,
                );
                combined.bindings.extend(part.bindings);
                combined.hover_entries.extend(part.hover_entries);
                combined.member_entries.extend(part.member_entries);
                combined.references.extend(part.references);
                combined.global_references.extend(part.global_references);
                combined.import_links.extend(part.import_links);
                combined.docs_by_decl_span.extend(part.docs_by_decl_span);
                if !part.global_completions.is_empty() {
                    combined.global_completions = part.global_completions;
                }
                combined.diagnostics.extend(part.diagnostics);
                combined.type_conflicts.extend(part.type_conflicts);
                combined.fatal_parse_error |= part.fatal_parse_error;
            }
        }
    }

    // Link unbound global references inside later `<script>` blocks to earlier classic inline
    // root declarations in the same HTML document!
    let mut inline_classic_roots: BTreeMap<String, Span> = BTreeMap::new();
    for b in &combined.bindings {
        if b.scope_id == 0 {
            inline_classic_roots.entry(b.name.clone()).or_insert(b.span);
        }
    }
    let mut remaining_globals = Vec::new();
    for gref in combined.global_references {
        if let Some(&target_span) = inline_classic_roots.get(&gref.name) {
            combined.references.push(SymbolReference {
                name: gref.name,
                span: gref.span,
                target_span,
                is_write: false,
            });
        } else {
            remaining_globals.push(gref);
        }
    }
    combined.global_references = remaining_globals;
    combined
        .references
        .sort_by_key(|r| (r.span.start, r.span.end));

    combined
}

#[allow(clippy::too_many_arguments)]
fn analyze_js_slice(
    source: &str,
    source_type: SourceType,
    base_offset: u32,
    env: &mut ScriptEnv,
    read_globals: bool,
    write_globals: bool,
    imports: &HashMap<String, &ModuleSummary>,
    options: AnalyzeOptions,
) -> (AnalysisResult, ModuleSummary) {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, source_type).parse();

    let mut diagnostics: Vec<Diagnostic> = parsed
        .diagnostics
        .iter()
        .map(|err| convert_oxc_diagnostic(err, base_offset))
        .collect();

    let mut bindings = Vec::new();
    let mut hover_entries = Vec::new();
    let mut member_entries = Vec::new();
    let mut references = Vec::new();
    let mut global_references = Vec::new();
    let mut import_links = Vec::new();
    let mut global_completions = Vec::new();
    let mut docs_by_decl_span = BTreeMap::new();
    let mut type_conflicts = Vec::new();
    let mut summary = ModuleSummary::default();

    if !parsed.fatal_error {
        let semantic_ret = SemanticBuilder::new()
            .with_check_syntax_error(true)
            .with_build_nodes(options.collect_hovers)
            .build(&parsed.program);
        diagnostics.extend(
            semantic_ret
                .diagnostics
                .iter()
                .map(|err| convert_oxc_diagnostic(err, base_offset)),
        );

        let scoping = semantic_ret.semantic.scoping();
        if options.collect_hovers {
            let nodes = semantic_ret.semantic.nodes();
            for symbol_id in scoping.symbol_ids() {
                let name = scoping.symbol_name(symbol_id).to_string();
                let raw_decl = scoping.symbol_span(symbol_id);
                let target_span = shift_span(Span::new(raw_decl.start, raw_decl.end), base_offset);
                for reference in scoping.get_resolved_references(symbol_id) {
                    let raw_ref = nodes.get_node(reference.node_id()).span();
                    let ref_span = shift_span(Span::new(raw_ref.start, raw_ref.end), base_offset);
                    references.push(SymbolReference {
                        name: name.clone(),
                        span: ref_span,
                        target_span,
                        is_write: reference.is_write(),
                    });
                }
            }
            for (name, ref_ids) in scoping.root_unresolved_references() {
                for &ref_id in ref_ids {
                    let reference = scoping.get_reference(ref_id);
                    let raw_ref = nodes.get_node(reference.node_id()).span();
                    let ref_span = shift_span(Span::new(raw_ref.start, raw_ref.end), base_offset);
                    global_references.push(GlobalReference {
                        name: name.as_str().to_string(),
                        span: ref_span,
                    });
                }
            }
            references.sort_by_key(|r| (r.span.start, r.span.end));
            global_references.sort_by_key(|r| (r.span.start, r.span.end));
        }

        let jsdoc_index = if !parsed.program.comments.is_empty() {
            JsdocIndex::from_comments(source, &parsed.program.comments)
        } else {
            JsdocIndex::default()
        };

        let inferred = infer_program_with_env(
            &parsed.program,
            scoping,
            base_offset,
            env,
            read_globals,
            write_globals,
            imports,
            &jsdoc_index,
            options,
        );
        bindings = inferred.bindings;
        hover_entries = inferred.hover_entries;
        member_entries = inferred.member_entries;
        import_links = inferred.import_links;
        global_completions = inferred.global_completions;
        diagnostics.extend(inferred.diagnostics);
        type_conflicts = inferred.type_conflicts;
        summary = inferred.summary;

        // Collect leading JSDoc Markdown prose for local hover/completions & exported summaries.
        if (options.collect_hovers || options.collect_bindings || options.collect_summary)
            && !jsdoc_index.is_empty()
        {
            collect_program_jsdocs(
                &parsed.program.body,
                &jsdoc_index,
                base_offset,
                &mut docs_by_decl_span,
            );
            for b in &mut bindings {
                if let Some(doc) = docs_by_decl_span.get(&b.span) {
                    b.doc = Some(doc.clone());
                }
            }
            if options.collect_summary {
                for (name, &span) in &summary.export_spans {
                    if let Some(doc) = docs_by_decl_span.get(&span) {
                        summary.export_docs.insert(name.clone(), doc.clone());
                    }
                }
                for (name, &span) in &summary.global_spans {
                    if let Some(doc) = docs_by_decl_span.get(&span) {
                        summary.global_docs.insert(name.clone(), doc.clone());
                    }
                }
            }
        }
    }

    (
        AnalysisResult {
            bindings,
            hover_entries,
            member_entries,
            references,
            global_references,
            import_links,
            global_completions,
            docs_by_decl_span,
            diagnostics,
            type_conflicts,
            fatal_parse_error: parsed.fatal_error,
        },
        summary,
    )
}

fn collect_program_jsdocs(
    stmts: &[oxc_ast::ast::Statement<'_>],
    jsdoc: &JsdocIndex,
    base_offset: u32,
    out: &mut BTreeMap<Span, String>,
) {
    use oxc_ast::ast::{BindingPattern, Declaration, ExportDefaultDeclarationKind, Statement};

    let record = |raw_span: oxc_span::Span, doc: &str, out: &mut BTreeMap<Span, String>| {
        let shifted = shift_span(Span::new(raw_span.start, raw_span.end), base_offset);
        out.entry(shifted).or_insert_with(|| doc.to_string());
    };

    for stmt in stmts {
        let stmt_doc = jsdoc.markdown_at(stmt.span().start);
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id
                    && let Some(doc) = &stmt_doc
                {
                    record(id.span, doc, out);
                }
                if let Some(body) = &f.body {
                    collect_program_jsdocs(&body.statements, jsdoc, base_offset, out);
                }
            }
            Statement::ClassDeclaration(c) => {
                if let Some(id) = &c.id
                    && let Some(doc) = &stmt_doc
                {
                    record(id.span, doc, out);
                }
            }
            Statement::VariableDeclaration(v) => {
                for decl in &v.declarations {
                    let doc = jsdoc
                        .markdown_at(decl.span.start)
                        .or_else(|| stmt_doc.clone());
                    if let Some(doc) = doc
                        && let BindingPattern::BindingIdentifier(id) = &decl.id
                    {
                        record(id.span, &doc, out);
                    }
                }
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => {
                    let doc = stmt_doc.or_else(|| jsdoc.markdown_at(f.span.start));
                    if let Some(id) = &f.id
                        && let Some(doc) = &doc
                    {
                        record(id.span, doc, out);
                    }
                    if let Some(body) = &f.body {
                        collect_program_jsdocs(&body.statements, jsdoc, base_offset, out);
                    }
                }
                Declaration::ClassDeclaration(c) => {
                    let doc = stmt_doc.or_else(|| jsdoc.markdown_at(c.span.start));
                    if let Some(id) = &c.id
                        && let Some(doc) = &doc
                    {
                        record(id.span, doc, out);
                    }
                }
                Declaration::VariableDeclaration(v) => {
                    let v_doc = stmt_doc.or_else(|| jsdoc.markdown_at(v.span.start));
                    for decl in &v.declarations {
                        let doc = jsdoc.markdown_at(decl.span.start).or_else(|| v_doc.clone());
                        if let Some(doc) = doc
                            && let BindingPattern::BindingIdentifier(id) = &decl.id
                        {
                            record(id.span, &doc, out);
                        }
                    }
                }
                _ => {}
            },
            Statement::ExportDefaultDeclaration(exp) => {
                if let Some(doc) = stmt_doc {
                    match &exp.declaration {
                        ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                            if let Some(id) = &f.id {
                                record(id.span, &doc, out);
                            }
                            record(f.span, &doc, out);
                        }
                        ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                            if let Some(id) = &c.id {
                                record(id.span, &doc, out);
                            }
                            record(c.span, &doc, out);
                        }
                        _ => {
                            record(exp.span, &doc, out);
                        }
                    }
                }
            }
            Statement::BlockStatement(b) => {
                collect_program_jsdocs(&b.body, jsdoc, base_offset, out);
            }
            Statement::IfStatement(i) => {
                collect_program_jsdocs(
                    std::slice::from_ref(&i.consequent),
                    jsdoc,
                    base_offset,
                    out,
                );
                if let Some(alt) = &i.alternate {
                    collect_program_jsdocs(std::slice::from_ref(alt), jsdoc, base_offset, out);
                }
            }
            _ => {}
        }
    }
}

fn shift_span(span: Span, base_offset: u32) -> Span {
    Span::new(
        span.start.saturating_add(base_offset),
        span.end.saturating_add(base_offset),
    )
}

fn convert_oxc_diagnostic(err: &OxcDiagnostic, base_offset: u32) -> Diagnostic {
    let span = err
        .labels
        .first()
        .map(|label| {
            let start = label.offset();
            shift_span(
                Span::new(start, start.saturating_add(label.len())),
                base_offset,
            )
        })
        .unwrap_or_else(|| Span::new(base_offset, base_offset));
    Diagnostic::error(span, err.message.to_string())
}

pub(crate) fn source_type_for_filename(filename: &str) -> SourceType {
    if crate::dts::is_dts_filename(filename) {
        SourceType::d_ts()
    } else if filename.ends_with(".cjs") {
        SourceType::cjs()
    } else if filename.ends_with(".mjs") {
        SourceType::mjs()
    } else {
        SourceType::unambiguous()
    }
}
