mod report;

use std::env;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use jscheck_infer::{AnalysisResult, Severity};
use jscheck_workspace::Workspace;

use crate::report::{
    JsonDiagEntry, LineIndex, OutputFormat, write_json_diagnostics, write_pretty_diagnostic,
};

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    if matches!(args.first().map(String::as_str), Some("--lsp" | "lsp")) {
        return match jscheck_lsp::run_stdio() {
            Ok(()) => ExitCode::SUCCESS,
            Err(err) => {
                eprintln!("error: LSP server failed: {err}");
                ExitCode::from(1)
            }
        };
    }

    let mut stdout = io::stdout().lock();
    let mut stderr = io::stderr().lock();
    match run_cli(&args, &mut stdout, &mut stderr) {
        0 => ExitCode::SUCCESS,
        code => ExitCode::from(code),
    }
}

fn run_cli(args: &[String], stdout: &mut impl Write, stderr: &mut impl Write) -> u8 {
    match args.first().map(String::as_str) {
        Some("check") => run_check_command(&args[1..], stdout, stderr),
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
        Some("--lsp" | "lsp") => match jscheck_lsp::run_stdio() {
            Ok(()) => 0,
            Err(err) => {
                let _ = writeln!(stderr, "error: LSP server failed: {err}");
                1
            }
        },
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
    "jscheck - dynamic-first JavaScript type inferencer, checker, & LSP\n\n\
     USAGE:\n    \
       jscheck check [--format pretty|json] <path>...   Check JS/HTML files for guaranteed errors\n    \
       jscheck inspect <file>                           Print inferred types for bindings in a file\n    \
       jscheck --lsp                                    Start the Language Server over stdio\n    \
       jscheck --help                                   Show this help message\n    \
       jscheck --version                                Show version\n"
}

fn run_check_command(args: &[String], stdout: &mut impl Write, stderr: &mut impl Write) -> u8 {
    let mut format = OutputFormat::Pretty;
    let mut raw_paths = Vec::new();
    let mut i = 0;

    while i < args.len() {
        match args[i].as_str() {
            "--format" => {
                let Some(val) = args.get(i + 1).map(String::as_str) else {
                    let _ = writeln!(
                        stderr,
                        "error: `--format` requires a value (`pretty` or `json`)"
                    );
                    return 2;
                };
                match parse_format(val) {
                    Some(f) => format = f,
                    None => {
                        let _ = writeln!(
                            stderr,
                            "error: invalid format `{val}` (expected `pretty` or `json`)"
                        );
                        return 2;
                    }
                }
                i += 2;
            }
            arg if arg.starts_with("--format=") => {
                let val = &arg["--format=".len()..];
                match parse_format(val) {
                    Some(f) => format = f,
                    None => {
                        let _ = writeln!(
                            stderr,
                            "error: invalid format `{val}` (expected `pretty` or `json`)"
                        );
                        return 2;
                    }
                }
                i += 1;
            }
            arg if arg.starts_with('-') => {
                let _ = writeln!(stderr, "error: unknown option `{arg}`");
                return 2;
            }
            path => {
                raw_paths.push(PathBuf::from(path));
                i += 1;
            }
        }
    }

    if raw_paths.is_empty() {
        let _ = writeln!(
            stderr,
            "error: missing file or directory path\n\nusage: jscheck check [--format pretty|json] <path>..."
        );
        return 2;
    }

    let mut files = Vec::new();
    for path in &raw_paths {
        if let Err(err) = collect_target_files(path, &mut files) {
            let _ = writeln!(stderr, "error: failed to read `{}`: {err}", path.display());
            return 2;
        }
    }
    files.sort();
    files.dedup();

    let workspace_root = infer_workspace_root(&raw_paths);
    let mut workspace = Workspace::new(&workspace_root);

    let mut sources: Vec<(String, String, AnalysisResult)> = Vec::with_capacity(files.len());
    for file in &files {
        let source = match fs::read_to_string(file) {
            Ok(s) => s,
            Err(err) => {
                let _ = writeln!(stderr, "error: failed to read `{}`: {err}", file.display());
                return 2;
            }
        };
        let filename = file.to_string_lossy().to_string();
        let result = match workspace.analyze_file(file) {
            Ok(res) => res,
            Err(err) => {
                let _ = writeln!(stderr, "error: failed to read `{}`: {err}", file.display());
                return 2;
            }
        };
        sources.push((filename, source, result));
    }

    render_check_results(&sources, format, stdout, stderr)
}

fn infer_workspace_root(raw_paths: &[PathBuf]) -> PathBuf {
    if raw_paths.len() == 1 {
        let p = &raw_paths[0];
        if p.is_dir() {
            return p.clone();
        }
        if let Some(parent) = p.parent()
            && !parent.as_os_str().is_empty()
        {
            return parent.to_path_buf();
        }
    }
    env::current_dir().unwrap_or_else(|_| PathBuf::from("."))
}

fn parse_format(val: &str) -> Option<OutputFormat> {
    match val {
        "pretty" => Some(OutputFormat::Pretty),
        "json" => Some(OutputFormat::Json),
        _ => None,
    }
}

fn collect_target_files(path: &Path, out: &mut Vec<PathBuf>) -> io::Result<()> {
    let meta = fs::metadata(path)?;
    if meta.is_file() {
        out.push(path.to_path_buf());
        return Ok(());
    }
    if meta.is_dir() {
        let mut entries: Vec<PathBuf> = fs::read_dir(path)?
            .filter_map(|e| e.ok().map(|entry| entry.path()))
            .collect();
        entries.sort();
        for entry in entries {
            let name = entry.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if matches!(name, ".git" | "node_modules" | "target" | "dist" | "build") {
                continue;
            }
            if entry.is_dir() {
                collect_target_files(&entry, out)?;
            } else if is_supported_source_file(&entry) {
                out.push(entry);
            }
        }
    }
    Ok(())
}

fn is_supported_source_file(path: &Path) -> bool {
    let ext = path
        .extension()
        .and_then(|e| e.to_str())
        .map(str::to_ascii_lowercase);
    matches!(ext.as_deref(), Some("js" | "mjs" | "cjs" | "html" | "htm"))
}

fn render_check_results(
    results: &[(String, String, AnalysisResult)],
    format: OutputFormat,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
) -> u8 {
    let indices: Vec<LineIndex<'_>> = results
        .iter()
        .map(|(_, src, _)| LineIndex::new(src))
        .collect();

    let mut error_count = 0usize;
    let mut json_entries = Vec::new();

    for ((filename, _, result), index) in results.iter().zip(indices.iter()) {
        for diag in &result.diagnostics {
            if diag.severity == Severity::Error {
                error_count += 1;
            }
            match format {
                OutputFormat::Pretty => write_pretty_diagnostic(stderr, filename, index, diag),
                OutputFormat::Json => json_entries.push(JsonDiagEntry {
                    filename,
                    index,
                    diag,
                }),
            }
        }
    }

    match format {
        OutputFormat::Pretty => {
            if error_count == 0 {
                let _ = writeln!(
                    stdout,
                    "Checked {} file(s): no errors found.",
                    results.len()
                );
            } else {
                let _ = writeln!(
                    stderr,
                    "Found {error_count} error(s) in {} file(s).",
                    results.len()
                );
            }
        }
        OutputFormat::Json => {
            write_json_diagnostics(stdout, &json_entries);
        }
    }

    if error_count > 0 { 1 } else { 0 }
}

fn run_inspect_file(path: &Path, stdout: &mut impl Write, stderr: &mut impl Write) -> u8 {
    let source = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(err) => {
            let _ = writeln!(stderr, "error: failed to read `{}`: {err}", path.display());
            return 2;
        }
    };

    let root = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let mut workspace = Workspace::new(root);
    let result = match workspace.analyze_file(path) {
        Ok(res) => res,
        Err(err) => {
            let _ = writeln!(stderr, "error: failed to read `{}`: {err}", path.display());
            return 2;
        }
    };

    let filename = path.to_string_lossy();
    render_inspect(&source, &filename, &result, stdout, stderr)
}

fn render_inspect(
    source: &str,
    filename: &str,
    result: &AnalysisResult,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
) -> u8 {
    let index = LineIndex::new(source);

    for binding in &result.bindings {
        let (line, col) = index.line_col(binding.span.start as usize);
        let _ = writeln!(
            stdout,
            "{filename}:{line}:{col}  {}: {}",
            binding.name, binding.inferred_type
        );
    }

    let mut has_errors = false;
    for diag in &result.diagnostics {
        if diag.severity == Severity::Error {
            has_errors = true;
        }
        write_pretty_diagnostic(stderr, filename, &index, diag);
    }

    if has_errors { 1 } else { 0 }
}

#[cfg(test)]
mod tests {
    use super::*;
    use jscheck_infer::analyze_source;
    use std::time::{SystemTime, UNIX_EPOCH};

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
        assert!(stderr.contains("--> bad.js:1:"));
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

        let mut out3 = Vec::new();
        let mut err3 = Vec::new();
        let args3 = vec![
            "check".to_string(),
            "--format".to_string(),
            "xml".to_string(),
        ];
        assert_eq!(run_cli(&args3, &mut out3, &mut err3), 2);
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

    #[test]
    fn check_pretty_renders_primary_and_secondary_provenance_labels() {
        let src = "function getPort() {\n  return 8080;\n}\nconst port = getPort();\nport();\n";
        let res = analyze_source(src, "port.js");
        let mut out = Vec::new();
        let mut err = Vec::new();

        let code = render_check_results(
            &[("port.js".to_string(), src.to_string(), res)],
            OutputFormat::Pretty,
            &mut out,
            &mut err,
        );
        assert_eq!(code, 1);

        let stderr = String::from_utf8(err).unwrap();
        assert!(stderr.contains("error: cannot call value of type `number`"));
        assert!(stderr.contains("--> port.js:5:1"));
        assert!(stderr.contains("port();"));
        assert!(stderr.contains("= note: port.js:2:"));
        assert!(stderr.contains("value of type `number` originated here"));
    }

    #[test]
    fn check_json_emits_structured_diagnostics_and_clean_exit_codes() {
        let clean_src = "function wrap(x) { return [x]; }\nconst a = wrap('hi');\n";
        let clean_res = analyze_source(clean_src, "ok.js");
        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = render_check_results(
            &[("ok.js".to_string(), clean_src.to_string(), clean_res)],
            OutputFormat::Json,
            &mut out,
            &mut err,
        );
        assert_eq!(code, 0);
        assert_eq!(String::from_utf8(out).unwrap().trim(), "[\n]");

        let bad_html = "<!doctype html>\n<script>\nconst n = 1;\nn();\n</script>\n";
        let bad_res = analyze_source(bad_html, "page.html");
        let mut out2 = Vec::new();
        let mut err2 = Vec::new();
        let code2 = render_check_results(
            &[("page.html".to_string(), bad_html.to_string(), bad_res)],
            OutputFormat::Json,
            &mut out2,
            &mut err2,
        );
        assert_eq!(code2, 1);
        let json = String::from_utf8(out2).unwrap();
        assert!(json.contains("\"file\":\"page.html\""));
        assert!(json.contains("\"severity\":\"error\""));
        assert!(json.contains("\"line\":4"));
        assert!(json.contains("cannot call value of type `number`"));
    }

    #[test]
    fn cli_check_and_inspect_resolve_multi_file_js_and_html_scripts() {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("jscheck_cli_ws_{unique}"));
        fs::create_dir_all(&dir).unwrap();

        fs::write(
            dir.join("helpers.js"),
            "function wrap(x) {\n  return [x];\n}\nexport function getPort() {\n  return 8080;\n}\n",
        )
        .unwrap();
        fs::write(
            dir.join("index.html"),
            "<!doctype html>\n<html>\n<body>\n  <script src=\"./helpers.js\"></script>\n  <script>\n    const items = wrap(\"hi\");\n  </script>\n</body>\n</html>\n",
        )
        .unwrap();
        fs::write(
            dir.join("main.js"),
            "import { getPort } from \"./helpers.js\";\nconst p = getPort();\np();\n",
        )
        .unwrap();

        // 1. `jscheck inspect index.html` resolves `./helpers.js` via `<script src>`!
        let mut out = Vec::new();
        let mut err = Vec::new();
        let inspect_args = vec![
            "inspect".to_string(),
            dir.join("index.html").to_string_lossy().to_string(),
        ];
        assert_eq!(run_cli(&inspect_args, &mut out, &mut err), 0);
        let inspect_out = String::from_utf8(out).unwrap();
        assert!(inspect_out.contains("items: string[]"), "{inspect_out}");

        // 2. `jscheck check <dir>` catches the cross-file `getPort()()` call error cleanly!
        let mut check_out = Vec::new();
        let mut check_err = Vec::new();
        let check_args = vec!["check".to_string(), dir.to_string_lossy().to_string()];
        assert_eq!(run_cli(&check_args, &mut check_out, &mut check_err), 1);
        let err_text = String::from_utf8(check_err).unwrap();
        assert!(
            err_text.contains("cannot call value of type `number`"),
            "{err_text}"
        );
        assert!(
            err_text.contains("Found 1 error(s) in 3 file(s)."),
            "{err_text}"
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn help_documents_check_inspect_and_lsp_flags() {
        let mut out = Vec::new();
        let mut err = Vec::new();
        assert_eq!(run_cli(&["--help".to_string()], &mut out, &mut err), 0);
        let help = String::from_utf8(out).unwrap();
        assert!(help.contains("jscheck check"));
        assert!(help.contains("jscheck inspect"));
        assert!(help.contains("jscheck --lsp"));
    }
}
