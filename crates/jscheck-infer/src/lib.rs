//! JavaScript frontend, intra-procedural CFG lowering, constraint generation,
//! and Success-Typing diagnostics.

mod builtins;
pub mod dts;
mod frontend;
pub mod html;
pub mod ide;
mod infer;
pub mod jsdoc;
mod module;
mod narrow;
pub mod test_harness;

use std::collections::BTreeMap;

use jscheck_types::{Span, TypeConflict, TypeMember};

pub use dts::{analyze_dts_source, analyze_dts_with_imports, is_dts_filename};
pub use frontend::{
    AnalyzeOptions, analyze_html_with_ambient, analyze_html_with_deps, analyze_html_with_options,
    analyze_module_with_ambient, analyze_module_with_imports, analyze_module_with_options,
    analyze_source,
};
pub use ide::{
    CallContext, DocumentSymbolInfo, ExportedSymbolInfo, FoldingRangeInfo, FoldingRangeKindInfo,
    IdeTextEdit, InlayHintInfo, InlayHintKindInfo, OutlineKind, SemanticTokenInfo,
    SemanticTokenKind, extract_document_symbols, extract_folding_ranges, extract_inlay_hints,
    extract_module_exports, extract_param_names_at_decl, extract_semantic_tokens,
    find_enclosing_call, plan_generate_jsdoc_edit, plan_import_edit, plan_organize_imports_edit,
    semantic_modifiers, split_function_signature,
};
pub use module::{
    ChangedExports, ImportedNames, ModuleSummary, extract_js_import_names, extract_js_specifiers,
};

/// Severity of a diagnostic emitted by the analyzer.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum Severity {
    Error,
    Warning,
}

/// Secondary provenance label pointing to where an incompatible value originated.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct DiagnosticLabel {
    pub span: Span,
    pub message: String,
}

/// A single diagnostic with primary span, message, and optional provenance labels.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct Diagnostic {
    pub severity: Severity,
    pub span: Span,
    pub message: String,
    pub labels: Vec<DiagnosticLabel>,
}

impl Diagnostic {
    pub fn error(span: Span, message: impl Into<String>) -> Self {
        Self {
            severity: Severity::Error,
            span,
            message: message.into(),
            labels: Vec::new(),
        }
    }

    pub fn with_label(mut self, span: Span, message: impl Into<String>) -> Self {
        self.labels.push(DiagnosticLabel {
            span,
            message: message.into(),
        });
        self
    }
}

/// Information about a lexical binding discovered in a JS file.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct BindingInfo {
    pub name: String,
    pub span: Span,
    pub scope_id: u32,
    pub inferred_type: String,
    /// Leading JSDoc Markdown documentation attached to this binding's declaration, if any.
    pub doc: Option<String>,
}

/// A resolved identifier reference pointing to a lexical declaration in the same script/module.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct SymbolReference {
    pub name: String,
    pub span: Span,
    pub target_span: Span,
    pub is_write: bool,
}

/// An unbound identifier reference that may resolve to an earlier classic `<script>` global
/// or an external `<script src="...">` declaration in the host HTML document.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct GlobalReference {
    pub name: String,
    pub span: Span,
}

/// Maps a local imported binding declaration back to its source module specifier and export name.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct ImportLink {
    pub local_span: Span,
    pub specifier: String,
    /// Export name in the target module (`Some("default")` for default imports, `None` for namespace).
    pub imported_name: Option<String>,
}

/// Owned, lifetime-free result of analyzing a single JavaScript or HTML file.
#[derive(Clone, Eq, PartialEq, Debug, Default)]
pub struct AnalysisResult {
    pub bindings: Vec<BindingInfo>,
    pub hover_entries: Vec<(Span, String)>,
    /// Expression spans paired with inferred structural properties/methods for dot-completion.
    pub member_entries: Vec<(Span, Vec<TypeMember>)>,
    /// Resolved local symbol references (for go-to-definition and find-references).
    pub references: Vec<SymbolReference>,
    /// Unbound global identifier references (for cross-`<script>` go-to-definition/references).
    pub global_references: Vec<GlobalReference>,
    /// Links from local imported bindings to their source module specifier + export name.
    pub import_links: Vec<ImportLink>,
    /// Available global bindings in scope (builtins + classic script globals) for completion.
    pub global_completions: Vec<(String, String)>,
    /// Leading JSDoc Markdown documentation indexed by declaration span.
    pub docs_by_decl_span: BTreeMap<Span, String>,
    pub diagnostics: Vec<Diagnostic>,
    pub type_conflicts: Vec<TypeConflict>,
    pub fatal_parse_error: bool,
}

impl AnalysisResult {
    /// Look up the narrowest inferred type span covering the given byte offset.
    pub fn type_at_offset(&self, offset: u32) -> Option<(&str, Span)> {
        self.hover_entries
            .iter()
            .filter(|(span, _)| span.start <= offset && offset < span.end)
            .min_by_key(|(span, _)| span.end.saturating_sub(span.start))
            .map(|(span, ty)| (ty.as_str(), *span))
    }

    /// Look up the narrowest expression span with inferred structural members covering `offset`.
    pub fn members_at_offset(&self, offset: u32) -> Option<&[TypeMember]> {
        self.member_entries
            .iter()
            .filter(|(span, members)| {
                !members.is_empty() && span.start <= offset && offset < span.end
            })
            .min_by_key(|(span, _)| span.end.saturating_sub(span.start))
            .map(|(_, members)| members.as_slice())
    }

    /// Find a local symbol reference covering `offset`.
    pub fn reference_at_offset(&self, offset: u32) -> Option<&SymbolReference> {
        self.references
            .iter()
            .find(|r| r.span.start <= offset && offset < r.span.end)
    }

    /// Find an unbound global reference covering `offset`.
    pub fn global_reference_at_offset(&self, offset: u32) -> Option<&GlobalReference> {
        self.global_references
            .iter()
            .find(|r| r.span.start <= offset && offset < r.span.end)
    }

    /// Find an import link matching a local declaration span.
    pub fn import_link_for_decl(&self, decl_span: Span) -> Option<&ImportLink> {
        self.import_links.iter().find(|l| l.local_span == decl_span)
    }

    /// Look up leading JSDoc Markdown documentation for the declaration or reference at `offset`.
    pub fn doc_for_offset(&self, offset: u32) -> Option<&str> {
        if let Some(r) = self.reference_at_offset(offset)
            && let Some(doc) = self.docs_by_decl_span.get(&r.target_span)
        {
            return Some(doc.as_str());
        }
        self.bindings
            .iter()
            .find(|b| b.span.start <= offset && offset < b.span.end)
            .and_then(|b| {
                b.doc
                    .as_deref()
                    .or_else(|| self.docs_by_decl_span.get(&b.span).map(String::as_str))
            })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn creates_error_diagnostic() {
        let d = Diagnostic::error(Span::new(0, 3), "cannot call number");
        assert_eq!(d.severity, Severity::Error);
        assert_eq!(d.span, Span::new(0, 3));
        assert_eq!(d.message, "cannot call number");
    }

    #[test]
    fn parses_valid_js_and_resolves_bindings() {
        let src = r#"
function wrap(x) {
  return [x];
}
const a = wrap("hello");
"#;
        let res = analyze_source(src, "test.js");
        assert!(!res.fatal_parse_error);
        assert!(
            res.diagnostics.is_empty(),
            "unexpected diagnostics: {:?}",
            res.diagnostics
        );

        let names: Vec<&str> = res.bindings.iter().map(|b| b.name.as_str()).collect();
        assert_eq!(names, vec!["wrap", "x", "a"]);

        // `x` is declared in an inner scope, while `wrap` and `a` share the root scope.
        assert_eq!(res.bindings[0].scope_id, res.bindings[2].scope_id);
        assert_ne!(res.bindings[0].scope_id, res.bindings[1].scope_id);
    }

    #[test]
    fn recovers_from_recoverable_syntax_errors_and_extracts_bindings() {
        let src = r#"
const ok = 123;
const missingInit;
const after = "still here";
"#;
        let res = analyze_source(src, "recoverable.js");
        assert!(!res.fatal_parse_error);
        assert!(!res.diagnostics.is_empty(), "expected syntax diagnostic");

        let names: Vec<&str> = res.bindings.iter().map(|b| b.name.as_str()).collect();
        assert!(names.contains(&"ok"));
        assert!(names.contains(&"missingInit"));
        assert!(names.contains(&"after"));
    }

    #[test]
    fn reports_fatal_syntax_errors_without_panicking() {
        let src = "const broken = ;";
        let res = analyze_source(src, "fatal.js");
        assert!(res.fatal_parse_error);
        assert!(!res.diagnostics.is_empty(), "expected syntax diagnostic");
    }

    #[test]
    fn parses_esm_and_cjs_files() {
        let esm = "export const answer = 42;\n";
        let res = analyze_source(esm, "mod.mjs");
        assert!(res.diagnostics.is_empty());
        assert_eq!(res.bindings.len(), 1);
        assert_eq!(res.bindings[0].name, "answer");

        let cjs = "const x = require('./foo');\nmodule.exports = x;\n";
        let res_cjs = analyze_source(cjs, "mod.cjs");
        assert!(res_cjs.diagnostics.is_empty());
        assert_eq!(res_cjs.bindings[0].name, "x");
    }

    #[test]
    fn looks_up_type_at_byte_offset() {
        let src = "const greeting = 'hi';";
        let res = analyze_source(src, "test.js");
        let offset = u32::try_from(src.find("greeting").unwrap()).unwrap();
        let (ty, span) = res.type_at_offset(offset).expect("expected hover type");
        assert_eq!(ty, "string");
        assert_eq!(&src[span.start as usize..span.end as usize], "greeting");
    }

    #[test]
    fn dot_completion_options_only_collect_single_target_expression() {
        let src = r#"
const a = { alpha: 1, beta: 2 };
const b = { gamma: 3, delta: 4 };
const c = { epsilon: 5 };
a.alpha;
b.gamma;
"#;
        let offset = u32::try_from(src.find("b.gamma").unwrap()).unwrap();
        let empty = std::collections::HashMap::new();
        let (res, summary) = analyze_module_with_options(
            src,
            "test.js",
            &empty,
            AnalyzeOptions::dot_completion(false, offset),
        );
        assert_eq!(
            res.member_entries.len(),
            1,
            "dot_completion should only materialize members for the targeted offset"
        );
        assert!(res.hover_entries.is_empty());
        assert!(summary.fingerprint.is_empty());
        let members = res
            .members_at_offset(offset)
            .expect("expected members for b");
        let names: Vec<&str> = members.iter().map(|m| m.name.as_str()).collect();
        assert_eq!(names, vec!["delta", "gamma"]);
    }
}
