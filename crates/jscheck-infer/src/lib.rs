//! JavaScript frontend, intra-procedural CFG lowering, constraint generation,
//! and Success-Typing diagnostics.

use jscheck_types::Span;

/// Severity of a diagnostic emitted by the analyzer.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum Severity {
    Error,
    Warning,
}

/// A single diagnostic with primary span and message.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct Diagnostic {
    pub severity: Severity,
    pub span: Span,
    pub message: String,
}

impl Diagnostic {
    pub fn error(span: Span, message: impl Into<String>) -> Self {
        Self {
            severity: Severity::Error,
            span,
            message: message.into(),
        }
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
}
