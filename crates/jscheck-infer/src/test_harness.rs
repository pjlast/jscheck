//! Inline Twoslash-style test harness supporting:
//! - `//    ^? <expected type>` hover assertions
//! - `// ^ @error: <substring>` or `// @error: <substring>` diagnostic assertions
//! - `// @no-error` explicit zero-error assertions

use jscheck_types::Span;

use crate::{AnalysisResult, Severity, analyze_source};

#[derive(Debug, Clone, Eq, PartialEq)]
enum Assertion {
    Hover {
        code_line_idx: usize,
        annotation_line_idx: usize,
        caret_col: usize,
        expected_type: String,
    },
    Error {
        code_line_idx: usize,
        annotation_line_idx: usize,
        caret_range: Option<(usize, usize)>,
        expected_substring: String,
    },
    NoError {
        code_line_idx: usize,
        annotation_line_idx: usize,
    },
}

struct LineInfo<'a> {
    text: &'a str,
    byte_start: usize,
    byte_end: usize,
}

/// Run the analyzer on `source` as a `.js` file and verify every inline assertion
/// (`^?`, `@error`, `@no-error`), panicking with a readable report if any check fails.
pub fn assert_inline(source: &str) {
    assert_inline_file(source, "test.js");
}

/// Run the analyzer on `source` as an `.html` file and verify every inline assertion inside
/// embedded `<script>` blocks, panicking with a readable report if any check fails.
pub fn assert_inline_html(source: &str) {
    assert_inline_file(source, "index.html");
}

/// Run the analyzer on `source` with an explicit virtual `filename` and verify every inline assertion.
pub fn assert_inline_file(source: &str, filename: &str) {
    if let Err(failures) = check_inline(source, filename) {
        panic!(
            "Inline fixture `{filename}` failed with {} error(s):\n\n{}\n",
            failures.len(),
            failures.join("\n\n")
        );
    }
}

/// Run the analyzer on `source` and return any assertion mismatches instead of panicking.
pub fn check_inline(source: &str, filename: &str) -> Result<AnalysisResult, Vec<String>> {
    let lines = split_lines_with_offsets(source);
    let assertions = parse_assertions(&lines)?;
    let result = analyze_source(source, filename);
    let mut failures = Vec::new();

    // Track which error diagnostics were explicitly expected by `@error:` annotations.
    let error_diags: Vec<(usize, &crate::Diagnostic)> = result
        .diagnostics
        .iter()
        .enumerate()
        .filter(|(_, d)| d.severity == Severity::Error)
        .collect();
    let mut matched_diag_indices = vec![false; result.diagnostics.len()];

    for assertion in &assertions {
        match assertion {
            Assertion::Hover {
                code_line_idx,
                annotation_line_idx,
                caret_col,
                expected_type,
            } => {
                let code_line = &lines[*code_line_idx];
                let Some(byte_offset) = char_col_to_byte_offset(code_line, *caret_col) else {
                    failures.push(format!(
                        "line {}: `^?` caret at column {} is past end of code line {} (`{}`)",
                        annotation_line_idx + 1,
                        caret_col + 1,
                        code_line_idx + 1,
                        code_line.text
                    ));
                    continue;
                };

                match result.type_at_offset(byte_offset) {
                    Some((actual, _span)) if actual == expected_type => {}
                    Some((actual, _span)) => {
                        failures.push(format!(
                            "line {} (checking line {} col {}):\n  {}\n  {}^\n  expected type: `{}`\n  actual type:   `{}`",
                            annotation_line_idx + 1,
                            code_line_idx + 1,
                            caret_col + 1,
                            code_line.text,
                            " ".repeat(*caret_col),
                            expected_type,
                            actual
                        ));
                    }
                    None => {
                        failures.push(format!(
                            "line {} (checking line {} col {}):\n  {}\n  {}^\n  expected type: `{}`\n  actual type:   <none>",
                            annotation_line_idx + 1,
                            code_line_idx + 1,
                            caret_col + 1,
                            code_line.text,
                            " ".repeat(*caret_col),
                            expected_type
                        ));
                    }
                }
            }
            Assertion::Error {
                code_line_idx,
                annotation_line_idx,
                caret_range,
                expected_substring,
            } => {
                let code_line = &lines[*code_line_idx];
                let expected_span = match caret_range {
                    Some((start_col, end_col)) => {
                        let start = char_col_to_byte_offset(code_line, *start_col)
                            .unwrap_or(code_line.byte_end as u32);
                        let end = char_col_to_byte_offset(code_line, *end_col)
                            .unwrap_or(code_line.byte_end as u32);
                        Span::new(start, end.max(start))
                    }
                    None => Span::new(code_line.byte_start as u32, code_line.byte_end as u32),
                };

                let found = error_diags.iter().find(|(idx, diag)| {
                    !matched_diag_indices[*idx]
                        && diag.message.contains(expected_substring.as_str())
                        && spans_match(diag.span, expected_span, code_line)
                });

                if let Some((idx, _)) = found {
                    matched_diag_indices[*idx] = true;
                } else {
                    let available: Vec<String> = error_diags
                        .iter()
                        .map(|(_, d)| {
                            format!("  - [{}..{}] {}", d.span.start, d.span.end, d.message)
                        })
                        .collect();
                    let available_str = if available.is_empty() {
                        "  (none)".to_string()
                    } else {
                        available.join("\n")
                    };
                    failures.push(format!(
                        "line {} (checking line {}): expected error containing `{}`\n  actual diagnostics:\n{}",
                        annotation_line_idx + 1,
                        code_line_idx + 1,
                        expected_substring,
                        available_str
                    ));
                }
            }
            Assertion::NoError {
                code_line_idx,
                annotation_line_idx,
            } => {
                let code_line = &lines[*code_line_idx];
                let line_span = Span::new(code_line.byte_start as u32, code_line.byte_end as u32);
                for (_, diag) in &error_diags {
                    if spans_overlap(diag.span, line_span) {
                        failures.push(format!(
                            "line {} (@no-error on line {}): unexpected diagnostic: `{}`",
                            annotation_line_idx + 1,
                            code_line_idx + 1,
                            diag.message
                        ));
                    }
                }
            }
        }
    }

    // Fail on any unexpected error diagnostic that was not matched by an `@error:` annotation.
    for (idx, diag) in &error_diags {
        if !matched_diag_indices[*idx] {
            failures.push(format!(
                "unexpected error diagnostic at [{}..{}]: `{}`",
                diag.span.start, diag.span.end, diag.message
            ));
        }
    }

    if failures.is_empty() {
        Ok(result)
    } else {
        Err(failures)
    }
}

fn split_lines_with_offsets(source: &str) -> Vec<LineInfo<'_>> {
    let mut lines = Vec::new();
    let mut offset = 0;
    for raw_line in source.split_inclusive('\n') {
        let trimmed = raw_line
            .strip_suffix('\n')
            .unwrap_or(raw_line)
            .strip_suffix('\r')
            .unwrap_or_else(|| raw_line.strip_suffix('\n').unwrap_or(raw_line));
        lines.push(LineInfo {
            text: trimmed,
            byte_start: offset,
            byte_end: offset + trimmed.len(),
        });
        offset += raw_line.len();
    }
    if source.is_empty() {
        lines.push(LineInfo {
            text: "",
            byte_start: 0,
            byte_end: 0,
        });
    }
    lines
}

fn parse_assertions(lines: &[LineInfo<'_>]) -> Result<Vec<Assertion>, Vec<String>> {
    let mut assertions = Vec::new();
    let mut errors = Vec::new();
    let mut last_code_line: Option<usize> = None;

    for (idx, line) in lines.iter().enumerate() {
        if let Some(parsed) = try_parse_annotation_line(line.text) {
            let Some(code_line_idx) = last_code_line else {
                errors.push(format!(
                    "line {}: inline annotation has no preceding code line",
                    idx + 1
                ));
                continue;
            };
            match parsed {
                ParsedAnnotation::Hover {
                    caret_col,
                    expected_type,
                } => assertions.push(Assertion::Hover {
                    code_line_idx,
                    annotation_line_idx: idx,
                    caret_col,
                    expected_type,
                }),
                ParsedAnnotation::Error {
                    caret_range,
                    expected_substring,
                } => assertions.push(Assertion::Error {
                    code_line_idx,
                    annotation_line_idx: idx,
                    caret_range,
                    expected_substring,
                }),
                ParsedAnnotation::NoError => assertions.push(Assertion::NoError {
                    code_line_idx,
                    annotation_line_idx: idx,
                }),
            }
        } else {
            last_code_line = Some(idx);
        }
    }

    if errors.is_empty() {
        Ok(assertions)
    } else {
        Err(errors)
    }
}

enum ParsedAnnotation {
    Hover {
        caret_col: usize,
        expected_type: String,
    },
    Error {
        caret_range: Option<(usize, usize)>,
        expected_substring: String,
    },
    NoError,
}

fn try_parse_annotation_line(line: &str) -> Option<ParsedAnnotation> {
    let trimmed_start = line.trim_start();
    if !trimmed_start.starts_with("//") {
        return None;
    }

    let comment_start_byte = line.len() - trimmed_start.len();
    let after_slashes = &line[comment_start_byte + 2..];

    // Check for `^? <expected type>`
    if let Some(rel_pos) = after_slashes.find("^?") {
        let caret_byte = comment_start_byte + 2 + rel_pos;
        let caret_col = line[..caret_byte].chars().count();
        let expected_type = after_slashes[rel_pos + 2..].trim().to_string();
        return Some(ParsedAnnotation::Hover {
            caret_col,
            expected_type,
        });
    }

    // Check for `@error:` (with optional leading carets like `^` or `^^^`)
    if let Some(err_pos) = after_slashes.find("@error:") {
        let before_err = &after_slashes[..err_pos];
        let caret_range = if let Some(first_caret) = before_err.find('^') {
            let last_caret = before_err.rfind('^').unwrap_or(first_caret);
            let start_byte = comment_start_byte + 2 + first_caret;
            let end_byte = comment_start_byte + 2 + last_caret + 1;
            Some((
                line[..start_byte].chars().count(),
                line[..end_byte].chars().count(),
            ))
        } else {
            None
        };
        let expected_substring = after_slashes[err_pos + "@error:".len()..]
            .trim()
            .to_string();
        return Some(ParsedAnnotation::Error {
            caret_range,
            expected_substring,
        });
    }

    // Check for `@no-error`
    if after_slashes.contains("@no-error") {
        return Some(ParsedAnnotation::NoError);
    }

    None
}

fn char_col_to_byte_offset(line: &LineInfo<'_>, col: usize) -> Option<u32> {
    let mut chars = line.text.char_indices();
    if col == line.text.chars().count() {
        return u32::try_from(line.byte_end).ok();
    }
    chars
        .nth(col)
        .and_then(|(rel_byte, _)| u32::try_from(line.byte_start + rel_byte).ok())
}

fn spans_overlap(a: Span, b: Span) -> bool {
    if a.start == a.end {
        b.start <= a.start && a.start <= b.end
    } else if b.start == b.end {
        a.start <= b.start && b.start <= a.end
    } else {
        a.start < b.end && b.start < a.end
    }
}

fn spans_match(diag_span: Span, expected_span: Span, code_line: &LineInfo<'_>) -> bool {
    if spans_overlap(diag_span, expected_span) {
        return true;
    }
    // Some parser diagnostics attach a zero-width span at the exact end of the line.
    let line_span = Span::new(code_line.byte_start as u32, code_line.byte_end as u32);
    diag_span.start == diag_span.end && spans_overlap(diag_span, line_span)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn passes_matching_hover_and_no_error_assertions() {
        assert_inline(
            r#"
function wrap(x) {
//       ^? <T>(T) => T[]
//            ^? unknown
  return [x];
}
const a = wrap("hello");
//    ^? string[]
// @no-error
"#,
        );
    }

    #[test]
    fn reports_mismatched_hover_type() {
        let err = check_inline(
            r#"
const x = 42;
//    ^? string
"#,
            "test.js",
        )
        .expect_err("expected hover mismatch");
        assert_eq!(err.len(), 1);
        assert!(err[0].contains("expected type: `string`"));
        assert!(err[0].contains("actual type:   `number`"));
    }

    #[test]
    fn matches_expected_error_annotation() {
        assert_inline(
            r#"
const broken = ;
//             ^ @error: Unexpected token
"#,
        );
    }

    #[test]
    fn fails_on_unexpected_unannotated_error() {
        let err = check_inline("const broken = ;\n", "test.js")
            .expect_err("expected failure on unexpected diagnostic");
        assert_eq!(err.len(), 1);
        assert!(err[0].contains("unexpected error diagnostic"));
    }

    #[test]
    fn fails_when_expected_error_does_not_occur() {
        let err = check_inline(
            r#"
const ok = 1;
//    ^ @error: cannot call
"#,
            "test.js",
        )
        .expect_err("expected missing error failure");
        assert_eq!(err.len(), 1);
        assert!(err[0].contains("expected error containing `cannot call`"));
    }

    #[test]
    fn supports_inline_assertions_inside_html_script_tags() {
        assert_inline_html(
            r#"<!doctype html>
<html>
  <body>
    <script type="application/json">
      { "not": "js" }
    </script>
    <script>
      const count = 1;
      //    ^? number
      // @no-error
    </script>
    <script type="module">
      export const title = "hi";
      //           ^? string
    </script>
  </body>
</html>
"#,
        );
    }

    #[test]
    fn maps_html_script_syntax_errors_to_exact_host_line_and_column() {
        assert_inline_html(
            r#"<!doctype html>
<html>
  <body>
    <script>
      const broken = ;
      //             ^ @error: Unexpected token
    </script>
  </body>
</html>
"#,
        );
    }
}
