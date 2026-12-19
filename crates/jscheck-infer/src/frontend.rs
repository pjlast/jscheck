use jscheck_types::Span;
use oxc_allocator::Allocator;
use oxc_diagnostics::OxcDiagnostic;
use oxc_parser::Parser;
use oxc_semantic::SemanticBuilder;
use oxc_span::SourceType;

use crate::html::{ScriptKind, extract_scripts, is_html_filename};
use crate::infer::{ScriptEnv, infer_program, infer_program_with_env};
use crate::{AnalysisResult, Diagnostic};

/// Parse a JavaScript or HTML source file with error recovery and extract resolved bindings
/// plus syntax diagnostics without leaking `oxc_ast` lifetimes.
pub fn analyze_source(source: &str, filename: &str) -> AnalysisResult {
    if is_html_filename(filename) {
        return analyze_html_source(source);
    }

    let source_type = source_type_for_filename(filename);
    analyze_js_slice(source, source_type, 0, None, false, false)
}

fn analyze_html_source(html: &str) -> AnalysisResult {
    let scripts = extract_scripts(html);
    let mut combined = AnalysisResult::default();
    let mut shared_env = ScriptEnv::with_builtins(true);

    for script in scripts {
        let (source_type, read_globals, write_globals) = match script.kind {
            ScriptKind::Classic => (SourceType::script(), true, true),
            ScriptKind::Module => (SourceType::mjs(), true, false),
        };
        let part = analyze_js_slice(
            script.content,
            source_type,
            script.base_offset,
            Some(&mut shared_env),
            read_globals,
            write_globals,
        );
        combined.bindings.extend(part.bindings);
        combined.hover_entries.extend(part.hover_entries);
        combined.diagnostics.extend(part.diagnostics);
        combined.type_conflicts.extend(part.type_conflicts);
        combined.fatal_parse_error |= part.fatal_parse_error;
    }

    combined
}

fn analyze_js_slice(
    source: &str,
    source_type: SourceType,
    base_offset: u32,
    shared_env: Option<&mut ScriptEnv>,
    read_globals: bool,
    write_globals: bool,
) -> AnalysisResult {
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

        let inferred = match shared_env {
            Some(env) => infer_program_with_env(
                &parsed.program,
                semantic_ret.semantic.scoping(),
                base_offset,
                env,
                read_globals,
                write_globals,
            ),
            None => infer_program(
                &parsed.program,
                semantic_ret.semantic.scoping(),
                base_offset,
            ),
        };
        bindings = inferred.bindings;
        hover_entries = inferred.hover_entries;
        diagnostics.extend(inferred.diagnostics);
        type_conflicts = inferred.type_conflicts;
    }

    AnalysisResult {
        bindings,
        hover_entries,
        diagnostics,
        type_conflicts,
        fatal_parse_error: parsed.fatal_error,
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

fn source_type_for_filename(filename: &str) -> SourceType {
    if filename.ends_with(".cjs") {
        SourceType::cjs()
    } else if filename.ends_with(".mjs") {
        SourceType::mjs()
    } else {
        SourceType::unambiguous()
    }
}
