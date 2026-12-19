use std::collections::HashMap;

use jscheck_types::Span;
use oxc_allocator::Allocator;
use oxc_diagnostics::OxcDiagnostic;
use oxc_parser::Parser;
use oxc_semantic::SemanticBuilder;
use oxc_span::SourceType;

use crate::html::{ScriptEntry, ScriptKind, extract_html_scripts, is_html_filename};
use crate::infer::{ScriptEnv, infer_program_with_env};
use crate::module::ModuleSummary;
use crate::{AnalysisResult, Diagnostic};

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
    let source_type = source_type_for_filename(filename);
    let mut env = ScriptEnv::with_builtins(include_dom);
    analyze_js_slice(source, source_type, 0, &mut env, true, false, imports)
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
    let extracted = extract_html_scripts(html);
    let mut combined = AnalysisResult::default();
    let mut shared_env = ScriptEnv::with_builtins(true);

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
                );
                combined.bindings.extend(part.bindings);
                combined.hover_entries.extend(part.hover_entries);
                combined.diagnostics.extend(part.diagnostics);
                combined.type_conflicts.extend(part.type_conflicts);
                combined.fatal_parse_error |= part.fatal_parse_error;
            }
        }
    }

    combined
}

fn analyze_js_slice(
    source: &str,
    source_type: SourceType,
    base_offset: u32,
    env: &mut ScriptEnv,
    read_globals: bool,
    write_globals: bool,
    imports: &HashMap<String, &ModuleSummary>,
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
    let mut type_conflicts = Vec::new();
    let mut summary = ModuleSummary::default();

    if !parsed.fatal_error {
        let semantic_ret = SemanticBuilder::new()
            .with_check_syntax_error(true)
            .build(&parsed.program);
        diagnostics.extend(
            semantic_ret
                .diagnostics
                .iter()
                .map(|err| convert_oxc_diagnostic(err, base_offset)),
        );

        let inferred = infer_program_with_env(
            &parsed.program,
            semantic_ret.semantic.scoping(),
            base_offset,
            env,
            read_globals,
            write_globals,
            imports,
        );
        bindings = inferred.bindings;
        hover_entries = inferred.hover_entries;
        diagnostics.extend(inferred.diagnostics);
        type_conflicts = inferred.type_conflicts;
        summary = inferred.summary;
    }

    (
        AnalysisResult {
            bindings,
            hover_entries,
            diagnostics,
            type_conflicts,
            fatal_parse_error: parsed.fatal_error,
        },
        summary,
    )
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
    if filename.ends_with(".cjs") {
        SourceType::cjs()
    } else if filename.ends_with(".mjs") {
        SourceType::mjs()
    } else {
        SourceType::unambiguous()
    }
}
