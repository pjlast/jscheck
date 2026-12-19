use std::env;
use std::fs;
use std::io::{self, Write};
use std::path::Path;
use std::process::ExitCode;

use jscheck_infer::{AnalysisResult, Severity, analyze_source};

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let mut stdout = io::stdout().lock();
    let mut stderr = io::stderr().lock();
    match run_cli(&args, &mut stdout, &mut stderr) {
        0 => ExitCode::SUCCESS,
        code => ExitCode::from(code),
    }
}

fn run_cli(args: &[String], stdout: &mut impl Write, stderr: &mut impl Write) -> u8 {
    match args.first().map(String::as_str) {
        Some("inspect") => {
            let Some(path) = args.get(1) else {
                let _ = writeln!(
                    stderr,
                    "error: missing file path\n\nusage: jscheck inspect <file>"
                );
                return 2;
            };
            run_inspect_file(Path::new(path), stdout, stderr)
        }
        Some("--version" | "-V") => {
            let _ = writeln!(stdout, "jscheck {}", env!("CARGO_PKG_VERSION"));
            0
        }
        Some("--help" | "-h") | None => {
            let _ = write!(stdout, "{}", help_text());
            0
        }
        Some(other) => {
            let _ = writeln!(
                stderr,
                "error: unknown command `{other}`\n\n{}",
                help_text()
            );
            2
        }
    }
}

fn help_text() -> &'static str {
    "jscheck - dynamic-first JavaScript type inferencer & checker\n\n\
     USAGE:\n    \
       jscheck inspect <file>   Print inferred types for bindings in a file\n    \
       jscheck --help           Show this help message\n    \
       jscheck --version        Show version\n"
}

fn run_inspect_file(path: &Path, stdout: &mut impl Write, stderr: &mut impl Write) -> u8 {
    let source = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(err) => {
            let _ = writeln!(stderr, "error: failed to read `{}`: {err}", path.display());
            return 2;
        }
    };

    let filename = path.to_string_lossy();
    let result = analyze_source(&source, &filename);
    render_inspect(&source, &filename, &result, stdout, stderr)
}

fn render_inspect(
    source: &str,
    filename: &str,
    result: &AnalysisResult,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
) -> u8 {
    let line_starts = compute_line_starts(source);

    for binding in &result.bindings {
        let (line, col) = offset_to_line_col(&line_starts, binding.span.start as usize);
        let _ = writeln!(
            stdout,
            "{filename}:{line}:{col}  {}: {}",
            binding.name, binding.inferred_type
        );
    }

    let mut has_errors = false;
    for diag in &result.diagnostics {
        let (line, col) = offset_to_line_col(&line_starts, diag.span.start as usize);
        let level = match diag.severity {
            Severity::Error => {
                has_errors = true;
                "error"
            }
            Severity::Warning => "warning",
        };
        let _ = writeln!(stderr, "{level}: {filename}:{line}:{col}: {}", diag.message);
    }

    if has_errors { 1 } else { 0 }
}

fn compute_line_starts(source: &str) -> Vec<usize> {
    let mut starts = vec![0];
    for (idx, byte) in source.bytes().enumerate() {
        if byte == b'\n' {
            starts.push(idx + 1);
        }
    }
    starts
}

fn offset_to_line_col(line_starts: &[usize], offset: usize) -> (usize, usize) {
    let line_idx = match line_starts.binary_search(&offset) {
        Ok(i) => i,
        Err(i) => i.saturating_sub(1),
    };
    let line_start = line_starts[line_idx];
    (line_idx + 1, offset.saturating_sub(line_start) + 1)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn renders_bindings_with_line_and_column() {
        let src = "function wrap(x) {\n  return [x];\n}\nconst a = wrap('hi');\n";
        let result = analyze_source(src, "sample.js");
        let mut out = Vec::new();
        let mut err = Vec::new();

        let code = render_inspect(src, "sample.js", &result, &mut out, &mut err);
        assert_eq!(code, 0);
        assert!(err.is_empty());

        let stdout = String::from_utf8(out).unwrap();
        assert_eq!(
            stdout,
            "sample.js:1:10  wrap: <T>(T) => T[]\n\
             sample.js:1:15  x: unknown\n\
             sample.js:4:7  a: string[]\n"
        );
    }

    #[test]
    fn returns_exit_code_1_on_syntax_errors() {
        let src = "const broken = ;\n";
        let result = analyze_source(src, "bad.js");
        let mut out = Vec::new();
        let mut err = Vec::new();

        let code = render_inspect(src, "bad.js", &result, &mut out, &mut err);
        assert_eq!(code, 1);

        let stderr = String::from_utf8(err).unwrap();
        assert!(stderr.contains("error: bad.js:1:"));
    }

    #[test]
    fn returns_exit_code_2_on_missing_file_or_bad_args() {
        let mut out = Vec::new();
        let mut err = Vec::new();
        let args = vec!["inspect".to_string()];
        assert_eq!(run_cli(&args, &mut out, &mut err), 2);

        let mut out2 = Vec::new();
        let mut err2 = Vec::new();
        let args2 = vec!["inspect".to_string(), "does_not_exist_12345.js".to_string()];
        assert_eq!(run_cli(&args2, &mut out2, &mut err2), 2);
    }

    #[test]
    fn renders_html_script_bindings_with_exact_host_line_and_column() {
        let html = "<!doctype html>\n<html>\n<body>\n  <script>\n    const msg = 'hi';\n  </script>\n</body>\n</html>\n";
        let result = analyze_source(html, "index.html");
        let mut out = Vec::new();
        let mut err = Vec::new();

        let code = render_inspect(html, "index.html", &result, &mut out, &mut err);
        assert_eq!(code, 0);
        assert!(err.is_empty());

        let stdout = String::from_utf8(out).unwrap();
        assert_eq!(stdout, "index.html:5:11  msg: string\n");
    }
}
