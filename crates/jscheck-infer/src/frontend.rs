use jscheck_types::Span;
use oxc_allocator::Allocator;
use oxc_diagnostics::OxcDiagnostic;
use oxc_parser::Parser;
use oxc_semantic::SemanticBuilder;
use oxc_span::SourceType;

use crate::html::{ScriptKind, extract_scripts, is_html_filename};
use crate::{AnalysisResult, BindingInfo, Diagnostic};

/// Parse a JavaScript or HTML source file with error recovery and extract resolved bindings
/// plus syntax diagnostics without leaking `oxc_ast` lifetimes.
pub fn analyze_source(source: &str, filename: &str) -> AnalysisResult {
    if is_html_filename(filename) {
        return analyze_html_source(source);
    }

    let source_type = source_type_for_filename(filename);
    analyze_js_slice(source, source_type, 0)
}

fn analyze_html_source(html: &str) -> AnalysisResult {
    let scripts = extract_scripts(html);
    let mut combined = AnalysisResult::default();

    for script in scripts {
        let source_type = match script.kind {
            ScriptKind::Classic => SourceType::script(),
            ScriptKind::Module => SourceType::mjs(),
        };
        let part = analyze_js_slice(script.content, source_type, script.base_offset);
        combined.bindings.extend(part.bindings);
        combined.hover_entries.extend(part.hover_entries);
        combined.diagnostics.extend(part.diagnostics);
        combined.fatal_parse_error |= part.fatal_parse_error;
    }

    combined
}

fn analyze_js_slice(source: &str, source_type: SourceType, base_offset: u32) -> AnalysisResult {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, source_type).parse();

    let mut diagnostics: Vec<Diagnostic> = parsed
        .diagnostics
        .iter()
        .map(|err| convert_oxc_diagnostic(err, base_offset))
        .collect();

    let mut bindings = Vec::new();
    let mut hover_entries = Vec::new();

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

        let scoping = semantic_ret.semantic.scoping();
        for symbol_id in scoping.symbol_ids() {
            let name = scoping.symbol_name(symbol_id).to_string();
            let raw_span = scoping.symbol_span(symbol_id);
            let span = shift_span(Span::new(raw_span.start, raw_span.end), base_offset);
            let scope_id = scoping.symbol_scope_id(symbol_id).index() as u32;
            let inferred_type = "unknown".to_string();

            hover_entries.push((span, inferred_type.clone()));
            bindings.push(BindingInfo {
                name,
                span,
                scope_id,
                inferred_type,
            });
        }
    }

    AnalysisResult {
        bindings,
        hover_entries,
        diagnostics,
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
