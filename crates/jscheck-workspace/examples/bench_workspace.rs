//! Repeatable cold & interactive LSP latency benchmark for `jscheck-workspace`.
//!
//! Usage:
//!   cargo run --release -p jscheck-workspace --example bench_workspace
//!   cargo run --release -p jscheck-workspace --example bench_workspace -- --check
//!   cargo run --release -p jscheck-workspace --example bench_workspace -- /path/to/repo

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use jscheck_workspace::Workspace;

fn main() {
    let mut check_budgets = false;
    let mut targets: Vec<String> = Vec::new();
    for arg in env::args().skip(1) {
        if arg == "--check" {
            check_budgets = true;
        } else {
            targets.push(arg);
        }
    }

    let mut failures: Vec<String> = Vec::new();
    if targets.is_empty() {
        run_synthetic_benchmark(check_budgets, &mut failures);
    } else {
        for target in &targets {
            run_real_repo_benchmark(Path::new(target), check_budgets, &mut failures);
        }
    }

    if check_budgets {
        if failures.is_empty() {
            println!("\nALL PERFORMANCE BUDGETS PASSED.");
        } else {
            eprintln!("\nPERFORMANCE BUDGET FAILURES ({}):", failures.len());
            for f in &failures {
                eprintln!("  - {f}");
            }
            std::process::exit(1);
        }
    }
}

fn run_synthetic_benchmark(check_budgets: bool, failures: &mut Vec<String>) {
    println!("=== Synthetic 500-File Workspace Benchmark (450 JS + 50 HTML) ===");
    let mut ws = Workspace::new("/bench-synthetic");

    // 50 leaf utility modules (polymorphic helpers + classes).
    let mut leaf_paths = Vec::new();
    for i in 0..50 {
        let src = format!(
            "export function wrap{i}(x) {{\n  return [x];\n}}\n\
             export function add{i}(a, b) {{\n  return a + b;\n}}\n\
             export class Box{i} {{\n  constructor(v) {{ this.value = v; this.tag = 'b{i}'; }}\n  get() {{ return this.value; }}\n}}\n"
        );
        leaf_paths.push(ws.set_overlay(format!("src/lib/leaf_{i}.js"), src));
    }

    // 400 feature modules forming diamond imports across leaf and earlier feature modules.
    let mut mod_paths = Vec::new();
    for i in 0..400 {
        let l1 = i % 50;
        let l2 = (i * 7 + 3) % 50;
        let mut src = format!(
            "import {{ wrap{l1}, Box{l1} }} from '../lib/leaf_{l1}.js';\n\
             import {{ add{l2} }} from '../lib/leaf_{l2}.js';\n"
        );
        if i >= 20 {
            let prev = i - 20;
            src.push_str(&format!(
                "import {{ compute{prev} }} from './mod_{prev}.js';\n"
            ));
        }
        src.push_str(&format!(
            "export function compute{i}(n) {{\n  const b = new Box{l1}(n);\n  const arr = wrap{l1}(b.get());\n  return add{l2}(arr.length, n);\n}}\n\
             const sample{i} = compute{i}({i});\n\
             const box{i} = new Box{l1}('item-{i}');\n"
        ));
        mod_paths.push(ws.set_overlay(format!("src/features/mod_{i}.js"), src));
    }

    // 50 HTML pages loading classic `<script src>` + `<script type="module">`.
    let mut html_paths = Vec::new();
    for i in 0..50 {
        let m = (i * 8) % 400;
        let l = i % 50;
        let src = format!(
            "<!doctype html>\n<html><body>\n\
             <script src=\"./src/lib/leaf_{l}.js\"></script>\n\
             <script type=\"module\">\n\
               import {{ compute{m} }} from './src/features/mod_{m}.js';\n\
               const out = compute{m}(42);\n\
               const el = document.getElementById('app');\n\
               if (el) {{ el.textContent = String(out); }}\n\
             </script>\n\
             </body></html>\n"
        );
        html_paths.push(ws.set_overlay(format!("page_{i}.html"), src));
    }

    let all_files: Vec<PathBuf> = leaf_paths
        .iter()
        .chain(mod_paths.iter())
        .chain(html_paths.iter())
        .cloned()
        .collect();

    // 1. Cold full-workspace diagnostics check
    let t0 = Instant::now();
    let mut total_diags = 0usize;
    for f in &all_files {
        let res = ws.check_file(f).expect("check_file");
        total_diags += res.diagnostics.len();
    }
    let cold_dt = t0.elapsed();
    println!(
        "Cold check ({} files): {:.2}ms ({:.2}ms/file, {} diagnostics)",
        all_files.len(),
        ms(cold_dt),
        ms(cold_dt) / all_files.len() as f64,
        total_diags
    );

    // 2. Warm interactive IDE queries on 25 open files (hover, definition, references, completion)
    let mut hover_times = Vec::new();
    let mut def_times = Vec::new();
    let mut ref_times = Vec::new();
    let mut comp_times = Vec::new();

    // Pre-warm IDE cache for 25 representative feature modules (simulating open editor tabs).
    let open_tabs: Vec<PathBuf> = mod_paths.iter().step_by(16).take(25).cloned().collect();
    for tab in &open_tabs {
        let _ = ws.analyze_file(tab);
    }

    for tab in &open_tabs {
        let content = ws.read_file_content(tab).unwrap();
        let hover_off = content.find("sample").unwrap_or(0) as u32;
        let t = Instant::now();
        let h = ws.hover_at(tab, hover_off);
        hover_times.push(t.elapsed());
        assert!(h.is_some());

        let def_off = content.find("Box").unwrap_or(0) as u32;
        let t = Instant::now();
        let _ = ws.goto_definition(tab, def_off);
        def_times.push(t.elapsed());

        let t = Instant::now();
        let _ = ws.find_references(tab, def_off, true);
        ref_times.push(t.elapsed());

        // Dot completion right after `b.` inside compute()
        if let Some(pos) = content.find("b.get()") {
            let t = Instant::now();
            let items = ws.completions_at(tab, (pos + 2) as u32);
            comp_times.push(t.elapsed());
            assert!(!items.is_empty());
        }
    }

    let hover_p95 = print_percentiles("Hover (warm)", &mut hover_times);
    let def_p95 = print_percentiles("Go-to-definition (cross-file)", &mut def_times);
    let _ref_p95 = print_percentiles("Find references (cross-file)", &mut ref_times);
    let comp_p95 = print_percentiles("Dot completion (on-demand)", &mut comp_times);

    // 3. Warm edit — internal body change on hot leaf_0.js (export fingerprint unchanged!)
    let hot_leaf = &leaf_paths[0];
    let orig_leaf = ws.read_file_content(hot_leaf).unwrap();
    let internal_edit = orig_leaf.replace("return [x];", "const tmp = x;\n  return [tmp];");
    let runs_before = ws.analysis_runs();
    let t = Instant::now();
    let invalidated_internal = ws.update_file(hot_leaf, internal_edit);
    let internal_dt = t.elapsed();
    let runs_after = ws.analysis_runs();
    let internal_runs = runs_after - runs_before;
    println!(
        "Warm internal edit (hot leaf_0.js): {:.2}ms | invalidated={} file(s) | analysis_runs=+{}",
        ms(internal_dt),
        invalidated_internal.len(),
        internal_runs
    );

    // 4. Warm edit — adding an unused export on hot leaf_0.js (per-export fingerprint cutoff!)
    let unused_export_edit = format!("{orig_leaf}\nexport const __bench_unused = 1;\n");
    let t = Instant::now();
    let invalidated_unused = ws.update_file(hot_leaf, unused_export_edit);
    let unused_dt = t.elapsed();
    println!(
        "Warm unused-export edit (hot leaf_0.js): {:.2}ms | invalidated={} file(s)",
        ms(unused_dt),
        invalidated_unused.len()
    );

    // 5. Warm edit — export signature change on hot leaf_0.js (invalidates only wrap0 dependents!)
    let sig_edit = orig_leaf.replace("return [x];", "return 'changed';");
    let t = Instant::now();
    let invalidated_sig = ws.update_file(hot_leaf, sig_edit);
    // Simulate re-publishing diagnostics for all open tabs affected by the change.
    let mut rechecked_open = 0usize;
    for affected in &invalidated_sig {
        if open_tabs.contains(affected) {
            let _ = ws.analyze_file(affected);
            rechecked_open += 1;
        }
    }
    let sig_dt = t.elapsed();
    println!(
        "Warm signature edit (hot leaf_0.js): {:.2}ms | invalidated={} file(s) | open tabs rechecked={}",
        ms(sig_dt),
        invalidated_sig.len(),
        rechecked_open
    );

    if let Some(rss_mb) = read_peak_rss_mb() {
        println!("Peak RSS: {rss_mb:.1} MB");
    }

    if check_budgets {
        check_max_ms(
            failures,
            "synthetic cold check (500 files)",
            ms(cold_dt),
            2500.0,
        );
        check_max_ms(failures, "synthetic warm hover p95", hover_p95, 5.0);
        check_max_ms(failures, "synthetic go-to-definition p95", def_p95, 5.0);
        check_max_ms(failures, "synthetic dot completion p95", comp_p95, 150.0);
        if invalidated_internal.len() != 1 || internal_runs != 1 {
            failures.push(format!(
                "warm internal edit expected invalidated=1, runs=+1; got invalidated={}, runs=+{}",
                invalidated_internal.len(),
                internal_runs
            ));
        }
        let non_html_inv = invalidated_unused
            .iter()
            .filter(|p| p.extension().and_then(|e| e.to_str()) != Some("html"))
            .count();
        if non_html_inv != 1 {
            failures.push(format!(
                "warm unused-export edit invalidated {non_html_inv} JS files (expected 1)"
            ));
        }
    }
}

fn run_real_repo_benchmark(root: &Path, check_budgets: bool, failures: &mut Vec<String>) {
    println!("=== Real Repo Benchmark: {} ===", root.display());
    let mut files = Vec::new();
    collect_files(root, &mut files);
    files.sort();
    println!("Discovered {} JS/HTML files", files.len());
    if files.is_empty() {
        return;
    }

    let mut ws = Workspace::new(root);

    // 1. Cold check across every file in the repo
    let t0 = Instant::now();
    let mut total_diags = 0usize;
    for f in &files {
        if let Ok(res) = ws.check_file(f) {
            total_diags += res.diagnostics.len();
        }
    }
    let cold_dt = t0.elapsed();
    println!(
        "Cold check ({} files): {:.2}ms ({:.2}ms/file, {} diagnostics)",
        files.len(),
        ms(cold_dt),
        ms(cold_dt) / files.len() as f64,
        total_diags
    );

    // 2. Pick up to 20 representative files (spread across the repo) as "open editor tabs"
    let step = (files.len() / 20).max(1);
    let open_tabs: Vec<PathBuf> = files.iter().step_by(step).take(20).cloned().collect();

    let mut ide_open_times = Vec::new();
    for tab in &open_tabs {
        let t = Instant::now();
        let _ = ws.analyze_file(tab);
        ide_open_times.push(t.elapsed());
    }
    print_percentiles("Open file (IDE analyze)", &mut ide_open_times);

    let mut hover_times = Vec::new();
    let mut def_times = Vec::new();
    let mut comp_times = Vec::new();

    for tab in &open_tabs {
        let Ok(content) = ws.read_file_content(tab) else {
            continue;
        };
        // Find a realistic identifier offset inside the file.
        if let Some(off) = find_sample_ident_offset(&content) {
            let t = Instant::now();
            let _ = ws.hover_at(tab, off);
            hover_times.push(t.elapsed());

            let t = Instant::now();
            let _ = ws.goto_definition(tab, off);
            def_times.push(t.elapsed());
        }
        // Find a realistic `this.` or `ident.` dot-completion offset.
        if let Some(dot_off) = find_sample_dot_offset(&content) {
            let t = Instant::now();
            let _ = ws.completions_at(tab, dot_off);
            comp_times.push(t.elapsed());
        }
    }

    let hover_p95 = print_percentiles("Hover (warm)", &mut hover_times);
    let def_p95 = print_percentiles("Go-to-definition", &mut def_times);
    let _comp_p95 = print_percentiles("Dot completion (on-demand)", &mut comp_times);

    // 3. Hot-module edit benchmark (prefer Vector3.js if present, else first JS file).
    let hot_file = files
        .iter()
        .find(|p| p.file_name().and_then(|n| n.to_str()) == Some("Vector3.js"))
        .or_else(|| {
            files
                .iter()
                .find(|p| p.extension().and_then(|e| e.to_str()) == Some("js"))
        })
        .cloned();

    if let Some(hot) = hot_file
        && let Ok(orig) = ws.read_file_content(&hot)
    {
        let label = hot.file_name().and_then(|n| n.to_str()).unwrap_or("hot.js");

        // Internal comment/whitespace edit (export fingerprint unchanged)
        let internal_src = format!("// bench internal edit\n{orig}");
        let t = Instant::now();
        let inv_internal = ws.update_file(&hot, internal_src);
        let dt_internal = t.elapsed();
        println!(
            "Warm internal edit ({label}): {:.2}ms | invalidated={} file(s)",
            ms(dt_internal),
            inv_internal.len()
        );

        // Signature-changing edit (adds a new export -> invalidates transitive dependents!)
        let sig_src = format!("{orig}\nexport const __jscheck_bench_export = 1;\n");
        let t = Instant::now();
        let inv_sig = ws.update_file(&hot, sig_src);
        let mut rechecked_tabs = 0usize;
        for affected in &inv_sig {
            if open_tabs.contains(affected) {
                let _ = ws.analyze_file(affected);
                rechecked_tabs += 1;
            }
        }
        let dt_sig = t.elapsed();
        println!(
            "Warm signature edit ({label}): {:.2}ms | invalidated={} file(s) | open tabs rechecked={}",
            ms(dt_sig),
            inv_sig.len(),
            rechecked_tabs
        );
    }

    if let Some(rss_mb) = read_peak_rss_mb() {
        println!("Peak RSS: {rss_mb:.1} MB");
    }

    if check_budgets {
        check_max_ms(failures, "real repo warm hover p95", hover_p95, 5.0);
        check_max_ms(failures, "real repo go-to-definition p95", def_p95, 5.0);
    }
}

fn check_max_ms(failures: &mut Vec<String>, label: &str, actual: f64, budget: f64) {
    if actual > budget {
        failures.push(format!(
            "{label}: {actual:.2}ms exceeded budget {budget:.2}ms"
        ));
    }
}

fn find_sample_ident_offset(content: &str) -> Option<u32> {
    for needle in ["return ", "const ", "this."] {
        if let Some(idx) = content.find(needle) {
            let pos = idx + needle.len();
            if pos < content.len() {
                return u32::try_from(pos).ok();
            }
        }
    }
    None
}

fn find_sample_dot_offset(content: &str) -> Option<u32> {
    for needle in ["this.", "document.", "Math."] {
        if let Some(idx) = content.find(needle) {
            let pos = idx + needle.len();
            if pos <= content.len() {
                return u32::try_from(pos).ok();
            }
        }
    }
    None
}

fn collect_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|x| x.path())).collect();
    paths.sort();
    for p in paths {
        let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if matches!(name, ".git" | "node_modules" | "target" | "dist" | "build") {
            continue;
        }
        if p.is_dir() {
            collect_files(&p, out);
        } else if matches!(
            p.extension().and_then(|e| e.to_str()),
            Some("js" | "mjs" | "cjs" | "html" | "htm")
        ) {
            out.push(p);
        }
    }
}

fn ms(d: Duration) -> f64 {
    d.as_secs_f64() * 1000.0
}

fn print_percentiles(label: &str, samples: &mut [Duration]) -> f64 {
    if samples.is_empty() {
        println!("{label}: (no samples)");
        return 0.0;
    }
    samples.sort();
    let n = samples.len();
    let p50 = samples[n / 2];
    let p95 = samples[(n * 95 / 100).min(n - 1)];
    let max = samples[n - 1];
    println!(
        "{label} (n={n}): p50={:.3}ms | p95={:.3}ms | max={:.3}ms",
        ms(p50),
        ms(p95),
        ms(max)
    );
    ms(p95)
}

fn read_peak_rss_mb() -> Option<f64> {
    let status = fs::read_to_string("/proc/self/status").ok()?;
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:") {
            let kb: f64 = rest.split_whitespace().next()?.parse().ok()?;
            return Some(kb / 1024.0);
        }
    }
    None
}
