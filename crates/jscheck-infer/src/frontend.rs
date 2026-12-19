use jscheck_types::Span;
use oxc_allocator::Allocator;
use oxc_diagnostics::OxcDiagnostic;
use oxc_parser::Parser;
use oxc_semantic::SemanticBuilder;
use oxc_span::SourceType;

use crate::{AnalysisResult, BindingInfo, Diagnostic};

/// Parse a JavaScript source file with error recovery and extract resolved bindings
/// plus syntax diagnostics without leaking `oxc_ast` lifetimes.
pub fn analyze_source(source: &str, filename: &str) -> AnalysisResult {
    let allocator = Allocator::default();
    let source_type = source_type_for_filename(filename);

    let parsed = Parser::new(&allocator, source, source_type).parse();

    let mut diagnostics: Vec<Diagnostic> = parsed
        .diagnostics
        .iter()
        .map(convert_oxc_diagnostic)
        .collect();

    let mut bindings = Vec::new();
    let mut hover_entries = Vec::new();

    if !parsed.fatal_error {
        let semantic_ret = SemanticBuilder::new()
            .with_check_syntax_error(true)
            .build(&parsed.program);
        diagnostics.extend(semantic_ret.diagnostics.iter().map(convert_oxc_diagnostic));

        let scoping = semantic_ret.semantic.scoping();
        for symbol_id in scoping.symbol_ids() {
            let name = scoping.symbol_name(symbol_id).to_string();
            let raw_span = scoping.symbol_span(symbol_id);
            let span = Span::new(raw_span.start, raw_span.end);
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

fn convert_oxc_diagnostic(err: &OxcDiagnostic) -> Diagnostic {
    let span = err
        .labels
        .first()
        .map(|label| {
            let start = label.offset();
            Span::new(start, start.saturating_add(label.len()))
        })
        .unwrap_or_default();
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
