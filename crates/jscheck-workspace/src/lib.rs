//! Multi-file JavaScript and HTML workspace analysis, module resolution, and cached export summaries.
//!
//! # Attribution
//! - Spec-compliant ESM/CommonJS module resolution uses `oxc_resolver` (Oxidation Compiler).
//! - Per-file compacted export summaries with signature-based incremental invalidation follow
//!   Meta Flow's **Types-First** architecture (see `docs/REFERENCES.md`).

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fs;
use std::path::{Component, Path, PathBuf};

use jscheck_infer::html::{ScriptEntry, ScriptKind, extract_html_scripts, is_html_filename};
use jscheck_infer::{
    AnalysisResult, ModuleSummary, analyze_html_with_deps, analyze_module_with_imports,
    extract_js_specifiers,
};
use oxc_resolver::{ResolveOptions, Resolver};

/// Multi-file analyzer managing module resolution, HTML `<script src="...">` chaining,
/// cycle-safe dependency ordering, in-memory file overlays, and cached per-file export summaries.
pub struct Workspace {
    root: PathBuf,
    resolver: Resolver,
    /// In-memory file content overrides (used by LSP unsaved buffers and tests).
    overlays: HashMap<PathBuf, String>,
    /// Cached per-file analysis results.
    results: HashMap<PathBuf, AnalysisResult>,
    /// Cached compacted per-file export summaries.
    summaries: HashMap<PathBuf, ModuleSummary>,
    /// Forward dependency edges: `deps[file]` = files imported/loaded by `file`.
    deps: HashMap<PathBuf, BTreeSet<PathBuf>>,
    /// Reverse dependency edges: `rev_deps[dep]` = files that depend on `dep`.
    rev_deps: HashMap<PathBuf, BTreeSet<PathBuf>>,
    /// Total count of file inference executions performed (useful for telemetry & cache tests).
    analysis_runs: usize,
}

impl Workspace {
    /// Create a new workspace rooted at `root` (used for root-relative `/...` HTML script paths
    /// and resolving relative paths).
    pub fn new(root: impl AsRef<Path>) -> Self {
        let root_path = normalize_path(root.as_ref(), None);
        let resolver = Resolver::new(ResolveOptions {
            extensions: vec![".js".into(), ".mjs".into(), ".cjs".into()],
            condition_names: vec![
                "import".into(),
                "require".into(),
                "node".into(),
                "default".into(),
            ],
            main_fields: vec!["module".into(), "main".into()],
            ..ResolveOptions::default()
        });

        Self {
            root: root_path,
            resolver,
            overlays: HashMap::new(),
            results: HashMap::new(),
            summaries: HashMap::new(),
            deps: HashMap::new(),
            rev_deps: HashMap::new(),
            analysis_runs: 0,
        }
    }

    /// Root directory of this workspace.
    pub fn root(&self) -> &Path {
        &self.root
    }

    /// Number of full per-file inference runs executed so far in this workspace.
    pub fn analysis_runs(&self) -> usize {
        self.analysis_runs
    }

    /// Set or replace an in-memory file overlay without triggering immediate re-analysis.
    pub fn set_overlay(&mut self, path: impl AsRef<Path>, content: impl Into<String>) -> PathBuf {
        let norm = normalize_path(path.as_ref(), Some(&self.root));
        self.overlays.insert(norm.clone(), content.into());
        self.invalidate_transitive(&norm);
        norm
    }

    /// Remove an in-memory overlay (falling back to disk) and invalidate cached dependents.
    pub fn remove_overlay(&mut self, path: impl AsRef<Path>) -> Vec<PathBuf> {
        let norm = normalize_path(path.as_ref(), Some(&self.root));
        self.overlays.remove(&norm);
        self.invalidate_transitive(&norm)
    }

    /// Update an in-memory file (e.g. LSP `didChange`) and re-analyze it immediately.
    ///
    /// **Incremental invalidation (Flow Types-First):**
    /// If the updated file's exported [`ModuleSummary::fingerprint`] is unchanged, **no**
    /// reverse dependents are invalidated. Otherwise, all transitive dependents are invalidated
    /// so their next `analyze_file` observes the updated types.
    ///
    /// Returns the list of paths whose cached results were updated or invalidated.
    pub fn update_file(
        &mut self,
        path: impl AsRef<Path>,
        content: impl Into<String>,
    ) -> Vec<PathBuf> {
        let norm = normalize_path(path.as_ref(), Some(&self.root));
        let old_fingerprint = self.summaries.get(&norm).map(|s| s.fingerprint.clone());

        self.overlays.insert(norm.clone(), content.into());
        self.results.remove(&norm);
        self.summaries.remove(&norm);

        let mut visiting = HashSet::new();
        let _ = self.analyze_file_inner(&norm, &mut visiting, false);

        let new_fingerprint = self.summaries.get(&norm).map(|s| s.fingerprint.as_str());
        if old_fingerprint.is_some() && old_fingerprint.as_deref() == new_fingerprint {
            return vec![norm];
        }

        let mut invalidated = self.invalidate_dependents_only(&norm);
        invalidated.insert(0, norm);
        invalidated
    }

    /// Analyze `path` (recursively resolving & caching all reachable JS/HTML dependencies)
    /// and return its [`AnalysisResult`].
    pub fn analyze_file(
        &mut self,
        path: impl AsRef<Path>,
    ) -> Result<AnalysisResult, std::io::Error> {
        let norm = normalize_path(path.as_ref(), Some(&self.root));
        let mut visiting = HashSet::new();
        self.analyze_file_inner(&norm, &mut visiting, false)
    }

    /// Read the current effective content of `path` (preferring in-memory overlay over disk).
    pub fn read_file_content(&self, path: &Path) -> Result<String, std::io::Error> {
        let norm = normalize_path(path, Some(&self.root));
        if let Some(content) = self.overlays.get(&norm) {
            return Ok(content.clone());
        }
        fs::read_to_string(&norm)
    }

    fn analyze_file_inner(
        &mut self,
        path: &Path,
        visiting: &mut HashSet<PathBuf>,
        include_dom: bool,
    ) -> Result<AnalysisResult, std::io::Error> {
        if let Some(cached) = self.results.get(path) {
            return Ok(cached.clone());
        }

        let source = self.read_file_content(path)?;
        let filename = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("file.js")
            .to_string();

        if !visiting.insert(path.to_path_buf()) {
            // Cycle detected: break recursion cleanly.
            return Ok(AnalysisResult::default());
        }

        let result = if is_html_filename(&filename) {
            self.analyze_html_file(path, &source, visiting)
        } else {
            self.analyze_js_file(path, &filename, &source, visiting, include_dom)
        };

        visiting.remove(path);
        self.results.insert(path.to_path_buf(), result.clone());
        Ok(result)
    }

    fn ensure_summary(
        &mut self,
        path: &Path,
        visiting: &mut HashSet<PathBuf>,
        include_dom: bool,
    ) -> Option<ModuleSummary> {
        if let Some(cached) = self.summaries.get(path) {
            return Some(cached.clone());
        }
        if visiting.contains(path) {
            // Circular dependency back-edge: terminate cleanly with empty summary.
            return Some(ModuleSummary::default());
        }
        if self.analyze_file_inner(path, visiting, include_dom).is_ok() {
            return self.summaries.get(path).cloned();
        }
        None
    }

    fn analyze_js_file(
        &mut self,
        path: &Path,
        filename: &str,
        source: &str,
        visiting: &mut HashSet<PathBuf>,
        include_dom: bool,
    ) -> AnalysisResult {
        let specifiers = extract_js_specifiers(source, filename);
        let mut resolved_deps = BTreeSet::new();
        let mut dep_summaries: HashMap<String, ModuleSummary> = HashMap::new();

        for spec in specifiers {
            if let Some(target_path) = self.resolve_js_specifier(path, &spec, None) {
                resolved_deps.insert(target_path.clone());
                if let Some(summary) = self.ensure_summary(&target_path, visiting, include_dom) {
                    dep_summaries.insert(spec, summary);
                }
            }
        }

        self.set_file_deps(path, resolved_deps);

        let import_refs: HashMap<String, &ModuleSummary> =
            dep_summaries.iter().map(|(k, v)| (k.clone(), v)).collect();

        self.analysis_runs += 1;
        let (result, summary) =
            analyze_module_with_imports(source, filename, &import_refs, include_dom);
        self.summaries.insert(path.to_path_buf(), summary);
        result
    }

    fn analyze_html_file(
        &mut self,
        path: &Path,
        source: &str,
        visiting: &mut HashSet<PathBuf>,
    ) -> AnalysisResult {
        let extracted = extract_html_scripts(source);
        let mut resolved_deps = BTreeSet::new();
        let mut ext_summaries: HashMap<String, ModuleSummary> = HashMap::new();
        let mut mod_summaries: HashMap<String, ModuleSummary> = HashMap::new();

        for entry in &extracted.entries {
            match entry {
                ScriptEntry::External {
                    kind: ScriptKind::Classic,
                    src,
                    ..
                } => {
                    if let Some(target_path) = self.resolve_html_script_src(path, src) {
                        resolved_deps.insert(target_path.clone());
                        if let Some(summary) = self.ensure_summary(&target_path, visiting, true) {
                            ext_summaries.insert(src.clone(), summary);
                        }
                    }
                }
                ScriptEntry::Inline(script) if script.kind == ScriptKind::Module => {
                    let specs = extract_js_specifiers(script.content, "inline.mjs");
                    for spec in specs {
                        if mod_summaries.contains_key(&spec) {
                            continue;
                        }
                        if let Some(target_path) =
                            self.resolve_js_specifier(path, &spec, Some(&extracted.import_map))
                        {
                            resolved_deps.insert(target_path.clone());
                            if let Some(summary) = self.ensure_summary(&target_path, visiting, true)
                            {
                                mod_summaries.insert(spec, summary);
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        self.set_file_deps(path, resolved_deps);

        let ext_refs: HashMap<String, &ModuleSummary> =
            ext_summaries.iter().map(|(k, v)| (k.clone(), v)).collect();
        let mod_refs: HashMap<String, &ModuleSummary> =
            mod_summaries.iter().map(|(k, v)| (k.clone(), v)).collect();

        self.analysis_runs += 1;
        analyze_html_with_deps(source, &ext_refs, &mod_refs)
    }

    fn resolve_html_script_src(&self, html_path: &Path, raw_src: &str) -> Option<PathBuf> {
        let trimmed = raw_src.trim();
        if trimmed.is_empty() || is_remote_url(trimmed) {
            return None;
        }
        // Strip `?query` and `#hash` suffixes (common cache-busting patterns in HTML).
        let clean = trimmed.split(['?', '#']).next().unwrap_or("").trim();
        if clean.is_empty() {
            return None;
        }

        let candidate = if let Some(rel) = clean.strip_prefix('/') {
            normalize_path(&self.root.join(rel), None)
        } else {
            let base_dir = html_path.parent().unwrap_or(&self.root);
            normalize_path(&base_dir.join(clean), None)
        };

        self.probe_existing_file(&candidate)
    }

    fn resolve_js_specifier(
        &self,
        from_file: &Path,
        raw_spec: &str,
        import_map: Option<&BTreeMap<String, String>>,
    ) -> Option<PathBuf> {
        let mapped = apply_import_map(raw_spec, import_map);
        let spec = mapped.trim();
        if spec.is_empty() || is_remote_url(spec) {
            return None;
        }

        let base_dir = from_file.parent().unwrap_or(&self.root);

        // 1. Web root-relative `/...` (common in browser ES modules & importmaps).
        if let Some(rel) = spec.strip_prefix('/') {
            let clean = rel.split(['?', '#']).next().unwrap_or("");
            let candidate = normalize_path(&self.root.join(clean), None);
            return self.probe_js_candidates(&candidate);
        }

        // 2. Relative `./` or `../`: check overlays first so virtual in-memory projects work
        //    even when files have never been written to disk.
        if spec.starts_with("./") || spec.starts_with("../") {
            let clean = spec.split(['?', '#']).next().unwrap_or("");
            let candidate = normalize_path(&base_dir.join(clean), None);
            if let Some(found) = self.probe_overlay_js_candidates(&candidate) {
                return Some(found);
            }
        }

        // 3. Spec-compliant resolution via `oxc_resolver` (handles extensions, package.json,
        //    `exports`, `main`/`module`, `index.js`, and `node_modules`).
        if let Ok(resolution) = self.resolver.resolve(base_dir, spec) {
            return Some(normalize_path(resolution.path(), None));
        }

        // 4. Fallback disk probe for relative paths when `base_dir` is virtual or canonicalization differs.
        if spec.starts_with("./") || spec.starts_with("../") {
            let clean = spec.split(['?', '#']).next().unwrap_or("");
            let candidate = normalize_path(&base_dir.join(clean), None);
            return self.probe_js_candidates(&candidate);
        }

        None
    }

    fn probe_existing_file(&self, candidate: &Path) -> Option<PathBuf> {
        if self.overlays.contains_key(candidate) {
            return Some(candidate.to_path_buf());
        }
        if candidate.is_file() {
            return Some(normalize_path(candidate, None));
        }
        None
    }

    fn probe_overlay_js_candidates(&self, base: &Path) -> Option<PathBuf> {
        js_candidate_paths(base)
            .into_iter()
            .find(|cand| self.overlays.contains_key(cand))
    }

    fn probe_js_candidates(&self, base: &Path) -> Option<PathBuf> {
        for cand in js_candidate_paths(base) {
            if let Some(found) = self.probe_existing_file(&cand) {
                return Some(found);
            }
        }
        None
    }

    fn set_file_deps(&mut self, file: &Path, new_deps: BTreeSet<PathBuf>) {
        if let Some(old_deps) = self.deps.remove(file) {
            for old in old_deps {
                if let Some(rev) = self.rev_deps.get_mut(&old) {
                    rev.remove(file);
                }
            }
        }
        for dep in &new_deps {
            self.rev_deps
                .entry(dep.clone())
                .or_default()
                .insert(file.to_path_buf());
        }
        self.deps.insert(file.to_path_buf(), new_deps);
    }

    fn invalidate_transitive(&mut self, start: &Path) -> Vec<PathBuf> {
        let mut invalidated = Vec::new();
        let mut queue = VecDeque::new();
        let mut visited = HashSet::new();

        queue.push_back(start.to_path_buf());
        visited.insert(start.to_path_buf());

        while let Some(curr) = queue.pop_front() {
            self.results.remove(&curr);
            self.summaries.remove(&curr);
            invalidated.push(curr.clone());

            if let Some(revs) = self.rev_deps.get(&curr) {
                for r in revs {
                    if visited.insert(r.clone()) {
                        queue.push_back(r.clone());
                    }
                }
            }
        }

        invalidated
    }

    fn invalidate_dependents_only(&mut self, start: &Path) -> Vec<PathBuf> {
        let mut invalidated = Vec::new();
        let mut queue = VecDeque::new();
        let mut visited = HashSet::new();
        visited.insert(start.to_path_buf());

        if let Some(revs) = self.rev_deps.get(start) {
            for r in revs {
                if visited.insert(r.clone()) {
                    queue.push_back(r.clone());
                }
            }
        }

        while let Some(curr) = queue.pop_front() {
            self.results.remove(&curr);
            self.summaries.remove(&curr);
            invalidated.push(curr.clone());

            if let Some(revs) = self.rev_deps.get(&curr) {
                for r in revs {
                    if visited.insert(r.clone()) {
                        queue.push_back(r.clone());
                    }
                }
            }
        }

        invalidated
    }
}

fn js_candidate_paths(base: &Path) -> Vec<PathBuf> {
    let mut out = vec![base.to_path_buf()];
    if base.extension().is_none() {
        for ext in ["js", "mjs", "cjs"] {
            out.push(base.with_extension(ext));
        }
        for index in ["index.js", "index.mjs", "index.cjs"] {
            out.push(base.join(index));
        }
    }
    out
}

fn apply_import_map(specifier: &str, import_map: Option<&BTreeMap<String, String>>) -> String {
    let Some(map) = import_map else {
        return specifier.to_string();
    };
    if let Some(exact) = map.get(specifier) {
        return exact.clone();
    }
    // HTML importmap prefix rule: match the longest trailing-slash prefix.
    let mut best: Option<(&str, &str)> = None;
    for (key, target) in map {
        if key.ends_with('/') && specifier.starts_with(key.as_str()) {
            let is_longer = best.is_none_or(|(prev, _)| key.len() > prev.len());
            if is_longer {
                best = Some((key.as_str(), target.as_str()));
            }
        }
    }
    if let Some((prefix, target)) = best {
        return format!("{target}{}", &specifier[prefix.len()..]);
    }
    specifier.to_string()
}

fn is_remote_url(spec: &str) -> bool {
    let lower = spec.to_ascii_lowercase();
    lower.starts_with("http://")
        || lower.starts_with("https://")
        || lower.starts_with("//")
        || lower.starts_with("data:")
        || lower.starts_with("blob:")
}

fn normalize_path(path: &Path, base: Option<&Path>) -> PathBuf {
    let joined = if path.is_absolute() {
        path.to_path_buf()
    } else if let Some(b) = base {
        b.join(path)
    } else {
        std::env::current_dir()
            .unwrap_or_else(|_| PathBuf::from("."))
            .join(path)
    };

    if let Ok(canon) = fs::canonicalize(&joined) {
        return canon;
    }

    normalize_lexical(&joined)
}

fn normalize_lexical(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    fn binding_type<'a>(res: &'a AnalysisResult, name: &str) -> &'a str {
        res.bindings
            .iter()
            .find(|b| b.name == name)
            .map(|b| b.inferred_type.as_str())
            .unwrap_or("<missing>")
    }

    #[test]
    fn resolves_esm_polymorphic_imports_and_caches_unchanged_summaries() {
        let mut ws = Workspace::new("/virtual-project");
        let utils_path = ws.set_overlay(
            "src/utils.js",
            r#"
export function mapValues(list, fn) {
  return list.map(fn);
}
export function wrap(x) {
  return [x];
}
"#,
        );
        let main_path = ws.set_overlay(
            "src/main.js",
            r#"
import { mapValues, wrap } from "./utils.js";

const lengths = mapValues(["a", "bb", "ccc"], (s) => s.length);
const strs = wrap("hi");
const nums = wrap(42);
"#,
        );

        let res = ws.analyze_file(&main_path).expect("analyze main.js");
        assert!(
            res.diagnostics.is_empty(),
            "unexpected diagnostics: {:?}",
            res.diagnostics
        );
        assert_eq!(binding_type(&res, "lengths"), "number[]");
        assert_eq!(binding_type(&res, "strs"), "string[]");
        assert_eq!(binding_type(&res, "nums"), "number[]");
        let runs_after_initial = ws.analysis_runs();
        assert_eq!(runs_after_initial, 2);

        // Cache hit: re-analyzing `main.js` does zero extra work.
        let _ = ws.analyze_file(&main_path).unwrap();
        assert_eq!(ws.analysis_runs(), runs_after_initial);

        // Internal edit inside `utils.js` (same exported signature) MUST NOT invalidate `main.js`!
        let invalidated = ws.update_file(
            &utils_path,
            r#"
export function mapValues(list, fn) {
  const result = list.map(fn);
  return result;
}
export function wrap(x) {
  return [x];
}
"#,
        );
        assert_eq!(invalidated, vec![utils_path.clone()]);
        let runs_after_internal_edit = ws.analysis_runs();
        assert_eq!(runs_after_internal_edit, runs_after_initial + 1);

        // Reading `main.js` is STILL a cache hit!
        let _ = ws.analyze_file(&main_path).unwrap();
        assert_eq!(ws.analysis_runs(), runs_after_internal_edit);

        // Signature-changing edit inside `utils.js` MUST invalidate `main.js`!
        let invalidated2 = ws.update_file(
            &utils_path,
            r#"
export function mapValues(list, fn) {
  return list.map(fn);
}
export function wrap(x) {
  return "always-string";
}
"#,
        );
        assert!(invalidated2.contains(&utils_path));
        assert!(invalidated2.contains(&main_path));

        let res2 = ws.analyze_file(&main_path).unwrap();
        assert_eq!(binding_type(&res2, "strs"), "string");
        assert_eq!(binding_type(&res2, "nums"), "string");
    }

    #[test]
    fn resolves_html_script_src_importmap_and_skips_remote_cdns() {
        let mut ws = Workspace::new("/web-app");
        ws.set_overlay(
            "js/helpers.js",
            r#"
function wrap(x) {
  return [x];
}
const SITE = "jscheck";
"#,
        );
        ws.set_overlay(
            "js/math.mjs",
            r#"
export function add(a, b) {
  return a + b;
}
"#,
        );
        let html_path = ws.set_overlay(
            "index.html",
            r#"<!doctype html>
<html>
  <head>
    <script type="importmap">
      { "imports": { "math": "/js/math.mjs" } }
    </script>
    <script src="https://cdn.example.com/analytics.js"></script>
    <script src="./js/helpers.js?v=123"></script>
  </head>
  <body>
    <script>
      const list = wrap("hello");
      const name = SITE;
      const bad = 123;
      bad();
    </script>
    <script type="module">
      import { add } from "math";
      const n = add(1, 2);
      const s = add("a", 2);
    </script>
  </body>
</html>"#,
        );

        let res = ws.analyze_file(&html_path).expect("analyze index.html");
        assert_eq!(binding_type(&res, "list"), "string[]");
        assert_eq!(binding_type(&res, "name"), "string");
        assert_eq!(binding_type(&res, "n"), "number");
        assert_eq!(binding_type(&res, "s"), "string");

        // Exactly one error (`bad()`), zero errors from remote CDN or valid scripts.
        assert_eq!(res.diagnostics.len(), 1, "{:?}", res.diagnostics);
        assert!(
            res.diagnostics[0]
                .message
                .contains("cannot call value of type `number`")
        );
    }

    #[test]
    fn terminates_safely_on_circular_imports() {
        let mut ws = Workspace::new("/cycle-proj");
        let a_path = ws.set_overlay(
            "a.js",
            r#"
import { bVal } from "./b.js";
export const aVal = 1;
const seenB = bVal;
"#,
        );
        ws.set_overlay(
            "b.js",
            r#"
import { aVal } from "./a.js";
export const bVal = "hi";
const seenA = aVal;
"#,
        );

        let res = ws.analyze_file(&a_path).expect("circular analyze");
        assert!(res.diagnostics.is_empty());
        assert_eq!(binding_type(&res, "aVal"), "number");
        assert_eq!(binding_type(&res, "seenB"), "string");
    }

    #[test]
    fn resolves_real_disk_files_with_oxc_resolver_and_cjs_require() {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("jscheck_ws_test_{unique}"));
        fs::create_dir_all(dir.join("lib")).unwrap();

        // Extensionless ESM import (`./lib/util` -> `lib/util.js`) + CommonJS require
        fs::write(
            dir.join("lib/util.js"),
            "export function id(x) { return x; }\n",
        )
        .unwrap();
        fs::write(
            dir.join("lib/cjs.cjs"),
            "exports.makePair = (a, b) => [a, b];\n",
        )
        .unwrap();
        fs::write(
            dir.join("entry.js"),
            r#"
import { id } from "./lib/util";
const { makePair } = require("./lib/cjs");

const a = id("hello");
const b = id(99);
const p = makePair(1, "x");
"#,
        )
        .unwrap();

        let mut ws = Workspace::new(&dir);
        let res = ws.analyze_file(dir.join("entry.js")).unwrap();
        assert!(
            res.diagnostics.is_empty(),
            "unexpected diagnostics: {:?}",
            res.diagnostics
        );
        assert_eq!(binding_type(&res, "a"), "string");
        assert_eq!(binding_type(&res, "b"), "number");
        assert_eq!(binding_type(&res, "p"), "(number | string)[]");

        let _ = fs::remove_dir_all(&dir);
    }
}
