//! Rich multi-span terminal diagnostic rendering and machine-readable JSON output.

use std::io::Write;

use jscheck_infer::{Diagnostic, Severity};
use jscheck_types::Span;

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum OutputFormat {
    Pretty,
    Json,
}

/// Precomputed byte start offsets of every line in a source file.
pub struct LineIndex<'a> {
    source: &'a str,
    starts: Vec<usize>,
}

impl<'a> LineIndex<'a> {
    pub fn new(source: &'a str) -> Self {
        let mut starts = vec![0];
        for (idx, byte) in source.bytes().enumerate() {
            if byte == b'\n' {
                starts.push(idx + 1);
            }
        }
        Self { source, starts }
    }

    /// Convert a byte offset to 1-based `(line, col)`.
    pub fn line_col(&self, offset: usize) -> (usize, usize) {
        let line_idx = match self.starts.binary_search(&offset) {
            Ok(i) => i,
            Err(i) => i.saturating_sub(1),
        };
        let line_start = self.starts[line_idx];
        (line_idx + 1, offset.saturating_sub(line_start) + 1)
    }

    /// Return the text of a 1-based line without trailing `\r`/`\n`.
    pub fn line_text(&self, line_one_based: usize) -> &'a str {
        let idx = line_one_based.saturating_sub(1);
        let start = *self.starts.get(idx).unwrap_or(&self.source.len());
        let end = self
            .starts
            .get(idx + 1)
            .copied()
            .unwrap_or(self.source.len());
        self.source[start..end].trim_end_matches(['\r', '\n'])
    }
}

/// Render a single diagnostic with source snippet and secondary provenance labels.
pub fn write_pretty_diagnostic(
    out: &mut impl Write,
    filename: &str,
    index: &LineIndex<'_>,
    diag: &Diagnostic,
) {
    let level = match diag.severity {
        Severity::Error => "error",
        Severity::Warning => "warning",
    };
    let (line, col) = index.line_col(diag.span.start as usize);
    let _ = writeln!(out, "{level}: {}", diag.message);
    let _ = writeln!(out, "  --> {filename}:{line}:{col}");
    write_snippet(out, index, diag.span, '^');

    for label in &diag.labels {
        let (l_line, l_col) = index.line_col(label.span.start as usize);
        let _ = writeln!(
            out,
            "   = note: {filename}:{l_line}:{l_col}: {}",
            label.message
        );
        write_snippet(out, index, label.span, '-');
    }
    let _ = writeln!(out);
}

fn write_snippet(out: &mut impl Write, index: &LineIndex<'_>, span: Span, underline_ch: char) {
    let (line, col) = index.line_col(span.start as usize);
    let line_str = index.line_text(line);
    let line_num = line.to_string();
    let pad = " ".repeat(line_num.len());

    let span_len = span.end.saturating_sub(span.start) as usize;
    let remaining = line_str.len().saturating_sub(col.saturating_sub(1));
    let width = span_len.clamp(1, remaining.max(1));

    let _ = writeln!(out, " {pad} |");
    let _ = writeln!(out, " {line_num} | {line_str}");
    let _ = writeln!(
        out,
        " {pad} | {}{}",
        " ".repeat(col.saturating_sub(1)),
        underline_ch.to_string().repeat(width)
    );
}

/// Owned diagnostic record serialized by `--format json`.
pub struct JsonDiagEntry<'a> {
    pub filename: &'a str,
    pub index: &'a LineIndex<'a>,
    pub diag: &'a Diagnostic,
}

/// Serialize a list of diagnostics as a deterministic JSON array.
pub fn write_json_diagnostics(out: &mut impl Write, entries: &[JsonDiagEntry<'_>]) {
    let _ = writeln!(out, "[");
    for (idx, entry) in entries.iter().enumerate() {
        let (line, col) = entry.index.line_col(entry.diag.span.start as usize);
        let severity = match entry.diag.severity {
            Severity::Error => "error",
            Severity::Warning => "warning",
        };
        let _ = write!(
            out,
            "  {{\"file\":{},\"severity\":{},\"message\":{},\"line\":{line},\"column\":{col},\"span\":{{\"start\":{},\"end\":{}}},\"labels\":[",
            json_escape(entry.filename),
            json_escape(severity),
            json_escape(&entry.diag.message),
            entry.diag.span.start,
            entry.diag.span.end,
        );
        for (l_idx, label) in entry.diag.labels.iter().enumerate() {
            let (l_line, l_col) = entry.index.line_col(label.span.start as usize);
            let _ = write!(
                out,
                "{{\"line\":{l_line},\"column\":{l_col},\"span\":{{\"start\":{},\"end\":{}}},\"message\":{}}}",
                label.span.start,
                label.span.end,
                json_escape(&label.message),
            );
            if l_idx + 1 < entry.diag.labels.len() {
                let _ = write!(out, ",");
            }
        }
        let comma = if idx + 1 < entries.len() { "," } else { "" };
        let _ = writeln!(out, "]}}{comma}");
    }
    let _ = writeln!(out, "]");
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}
