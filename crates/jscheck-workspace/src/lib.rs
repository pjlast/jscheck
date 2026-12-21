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
    AnalysisResult, AnalyzeOptions, ChangedExports, DocumentSymbolInfo, ExportedSymbolInfo,
    FoldingRangeInfo, ImportedNames, InlayHintInfo, ModuleSummary, OutlineKind, SemanticTokenInfo,
    analyze_dts_with_imports, analyze_html_with_ambient, analyze_module_with_ambient,
    extract_document_symbols, extract_folding_ranges, extract_inlay_hints, extract_js_import_names,
    extract_js_specifiers, extract_module_exports, extract_param_names_at_decl,
    extract_semantic_tokens, find_enclosing_call, is_dts_filename, plan_generate_jsdoc_edit,
    plan_import_edit, plan_organize_imports_edit, split_function_signature,
};
use jscheck_types::{MemberKind, Span, TypeMember};
use oxc_resolver::{ResolveOptions, Resolver};

/// A resolved source location across files in a workspace (for go-to-definition / references).
#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
pub struct FileLocation {
    pub path: PathBuf,
    pub span: Span,
}

/// Category of an editor completion suggestion.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Debug)]
pub enum CompletionKind {
    Function,
    Class,
    Method,
    Property,
    Variable,
}

/// A single byte-span replacement edit produced by rename or code actions.
#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Debug)]
pub struct TextReplacement {
    pub span: Span,
    pub new_text: String,
}

/// Category of an LSP code action (`textDocument/codeAction`).
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Debug)]
pub enum CodeActionKindInfo {
    QuickFix,
    Refactor,
    SourceOrganizeImports,
}

/// A suggested quick fix, refactor, or source action with concrete byte-span edits.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct CodeActionInfo {
    pub title: String,
    pub kind: CodeActionKindInfo,
    pub is_preferred: bool,
    pub edits: Vec<TextReplacement>,
}

/// Signature help metadata for an active call site (`textDocument/signatureHelp`).
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct SignatureHelpInfo {
    pub label: String,
    pub doc: Option<String>,
    pub parameters: Vec<String>,
    pub active_parameter: u32,
}

/// Kind of same-file symbol highlight (`textDocument/documentHighlight`).
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Debug)]
pub enum HighlightKind {
    Read,
    Write,
}

/// A single same-file symbol highlight occurrence.
#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Debug)]
pub struct HighlightEntry {
    pub span: Span,
    pub kind: HighlightKind,
}

/// Flat workspace symbol search result for `workspace/symbol`.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct WorkspaceSymbolEntry {
    pub name: String,
    pub kind: OutlineKind,
    pub path: PathBuf,
    pub span: Span,
    pub container_name: Option<String>,
}

/// Rich hover response combining the simplified inferred type, source span, and optional
/// JSDoc Markdown documentation.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct HoverInfo {
    pub ty: String,
    pub span: Span,
    pub doc: Option<String>,
}

/// A single editor completion item produced from inferred structural types and lexical scope.
#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Debug)]
pub struct CompletionEntry {
    pub label: String,
    pub detail: String,
    pub kind: CompletionKind,
    pub doc: Option<String>,
    pub additional_edits: Vec<TextReplacement>,
}

/// Multi-file analyzer managing module resolution, HTML `<script src="...">` chaining,
/// cycle-safe dependency ordering, in-memory file overlays, and cached per-file export summaries.
pub struct Workspace {
    root: PathBuf,
    resolver: Resolver,
    dts_resolver: Resolver,
    /// In-memory file content overrides (used by LSP unsaved buffers and tests).
    overlays: HashMap<PathBuf, String>,
    /// Cached per-file analysis results paired with whether full IDE tables were collected.
    results: HashMap<PathBuf, (AnalysisResult, bool)>,
    /// Cached compacted per-file export summaries.
    summaries: HashMap<PathBuf, ModuleSummary>,
    /// Forward dependency edges: `deps[file]` = files imported/loaded by `file`.
    deps: HashMap<PathBuf, BTreeSet<PathBuf>>,
    /// Fine-grained imported names per dependency edge: `dep_imports[importer][dep]`.
    dep_imports: HashMap<PathBuf, HashMap<PathBuf, ImportedNames>>,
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
        let dts_resolver = Resolver::new(ResolveOptions {
            extensions: vec![".d.ts".into(), ".d.mts".into(), ".d.cts".into()],
            condition_names: vec![
                "types".into(),
                "import".into(),
                "require".into(),
                "default".into(),
            ],
            main_fields: vec![
                "types".into(),
                "typings".into(),
                "module".into(),
                "main".into(),
            ],
            ..ResolveOptions::default()
        });

        Self {
            root: root_path,
            resolver,
            dts_resolver,
            overlays: HashMap::new(),
            results: HashMap::new(),
            summaries: HashMap::new(),
            deps: HashMap::new(),
            dep_imports: HashMap::new(),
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
        let old_summary = self.summaries.get(&norm).cloned();

        self.overlays.insert(norm.clone(), content.into());
        self.results.remove(&norm);
        self.summaries.remove(&norm);

        let mut visiting = HashSet::new();
        let _ = self.analyze_file_inner(
            &norm,
            &mut visiting,
            AnalyzeOptions::diagnostics_only(false),
        );

        let new_summary = self.summaries.get(&norm);
        let changed = match (old_summary.as_ref(), new_summary) {
            (Some(old), Some(new)) => {
                if old.fingerprint == new.fingerprint {
                    return vec![norm];
                }
                Some(old.changed_exports(new))
            }
            _ => None,
        };

        let mut invalidated = match changed {
            Some(c) if c.is_empty() => Vec::new(),
            Some(c) => self.invalidate_affected_dependents(&norm, &c),
            None => self.invalidate_dependents_only(&norm),
        };
        invalidated.insert(0, norm);
        invalidated
    }

    /// Analyze `path` with full IDE tables (bindings, hovers, definitions, references, diagnostics).
    pub fn analyze_file(
        &mut self,
        path: impl AsRef<Path>,
    ) -> Result<AnalysisResult, std::io::Error> {
        let norm = normalize_path(path.as_ref(), Some(&self.root));
        let mut visiting = HashSet::new();
        self.analyze_file_inner(&norm, &mut visiting, AnalyzeOptions::ide(false))
    }

    /// Fast diagnostics-only check of `path` (skips materializing hover strings, semantic node
    /// reference tables, and completion member lists — ideal for `jscheck check` in CI).
    pub fn check_file(&mut self, path: impl AsRef<Path>) -> Result<AnalysisResult, std::io::Error> {
        let norm = normalize_path(path.as_ref(), Some(&self.root));
        let mut visiting = HashSet::new();
        self.analyze_file_inner(
            &norm,
            &mut visiting,
            AnalyzeOptions::diagnostics_only(false),
        )
    }

    /// Read the current effective content of `path` (preferring in-memory overlay over disk).
    pub fn read_file_content(&self, path: &Path) -> Result<String, std::io::Error> {
        let norm = normalize_path(path, Some(&self.root));
        if let Some(content) = self.overlays.get(&norm) {
            return Ok(content.clone());
        }
        fs::read_to_string(&norm)
    }

    /// Compute gopls-style code actions (`QuickFix`, `Refactor`, `SourceOrganizeImports`)
    /// applicable to `[range_start, range_end]` in `path`:
    /// - Auto-import unresolved workspace symbols
    /// - Convert provably-null/undefined property access `.prop` to optional chaining `?.prop`
    /// - Generate JSDoc with inferred `@param` and `@returns` types on function headers
    /// - Remove unused imports & organize/sort import blocks
    pub fn code_actions(
        &mut self,
        path: impl AsRef<Path>,
        range_start: u32,
        range_end: u32,
    ) -> Vec<CodeActionInfo> {
        let norm = normalize_path(path.as_ref(), Some(&self.root));
        if is_external_or_readonly_path(&norm) {
            return Vec::new();
        }
        let Ok(source) = self.read_file_content(&norm) else {
            return Vec::new();
        };
        let filename = norm
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("file.js")
            .to_string();
        let Ok(res) = self.analyze_file(&norm) else {
            return Vec::new();
        };

        let mut actions = Vec::new();

        // 1. Auto-import unresolved identifier(s) overlapping the selection.
        let known_globals: HashSet<&str> = res
            .global_completions
            .iter()
            .map(|(name, _)| name.as_str())
            .collect();
        let mut unresolved_names = BTreeSet::new();
        for gref in &res.global_references {
            let is_known = known_globals.contains(gref.name.as_str())
                || res
                    .type_at_offset(gref.span.start)
                    .is_some_and(|(t, _)| t != "unknown" && t != "error");
            if spans_overlap(gref.span, range_start, range_end) && !is_known {
                unresolved_names.insert(gref.name.clone());
            }
        }
        if !unresolved_names.is_empty() {
            let workspace_exports = self.discover_workspace_exports(&norm);
            for name in &unresolved_names {
                for (target_path, exp) in &workspace_exports {
                    if &exp.name != name {
                        continue;
                    }
                    let spec = relative_import_specifier(&norm, target_path);
                    if let Some(edit) = plan_import_edit(
                        &source,
                        &filename,
                        range_start,
                        &exp.name,
                        &spec,
                        exp.is_default,
                    ) {
                        actions.push(CodeActionInfo {
                            title: format!("Import `{name}` from \"{spec}\""),
                            kind: CodeActionKindInfo::QuickFix,
                            is_preferred: true,
                            edits: vec![TextReplacement {
                                span: edit.span,
                                new_text: edit.new_text,
                            }],
                        });
                    }
                }
            }
        }

        // 2. Quick fix: optional chaining `?.` on guaranteed `null`/`undefined` property reads.
        for diag in &res.diagnostics {
            if !spans_overlap(diag.span, range_start, range_end) {
                continue;
            }
            if let Some((prop, dot_pos)) = find_nullish_prop_dot(&source, diag.span, &diag.message)
            {
                actions.push(CodeActionInfo {
                    title: format!("Use optional chaining (`?.{prop}`)"),
                    kind: CodeActionKindInfo::QuickFix,
                    is_preferred: true,
                    edits: vec![TextReplacement {
                        span: Span::new(dot_pos, dot_pos + 1),
                        new_text: "?.".to_string(),
                    }],
                });
            }
        }

        // 3. Refactor: generate JSDoc with inferred `@param` & `@returns` on function headers.
        if let Some((title, edit)) =
            plan_generate_jsdoc_edit(&source, &filename, range_start, &res.bindings)
        {
            actions.push(CodeActionInfo {
                title,
                kind: CodeActionKindInfo::Refactor,
                is_preferred: false,
                edits: vec![TextReplacement {
                    span: edit.span,
                    new_text: edit.new_text,
                }],
            });
        }

        // 4 & 5. Remove unused imports (QuickFix) + Organize imports (SourceOrganizeImports).
        let referenced_decl_spans: BTreeSet<Span> =
            res.references.iter().map(|r| r.target_span).collect();
        if let Some(org_edit) =
            plan_organize_imports_edit(&source, &filename, &referenced_decl_spans)
        {
            let has_unused_near_cursor = res.import_links.iter().any(|link| {
                !referenced_decl_spans.contains(&link.local_span)
                    && lines_overlap(&source, link.local_span, range_start, range_end)
            });
            if has_unused_near_cursor {
                actions.push(CodeActionInfo {
                    title: "Remove unused imports".to_string(),
                    kind: CodeActionKindInfo::QuickFix,
                    is_preferred: false,
                    edits: vec![TextReplacement {
                        span: org_edit.span,
                        new_text: org_edit.new_text.clone(),
                    }],
                });
            }
            actions.push(CodeActionInfo {
                title: "Organize imports".to_string(),
                kind: CodeActionKindInfo::SourceOrganizeImports,
                is_preferred: false,
                edits: vec![TextReplacement {
                    span: org_edit.span,
                    new_text: org_edit.new_text,
                }],
            });
        }

        actions
    }

    /// Discover top-level ESM exports across project JS/MJS files (excluding `exclude` and
    /// external/read-only `node_modules`/`.d.ts`).
    fn discover_workspace_exports(&self, exclude: &Path) -> Vec<(PathBuf, ExportedSymbolInfo)> {
        let mut out = Vec::new();
        for cand in self.discover_project_files(300) {
            if cand == exclude || is_external_or_readonly_path(&cand) {
                continue;
            }
            let Some(fname) = cand.file_name().and_then(|n| n.to_str()) else {
                continue;
            };
            if is_html_filename(fname) || fname.ends_with(".cjs") {
                continue;
            }
            if let Ok(src) = self.read_file_content(&cand) {
                for exp in extract_module_exports(&src, fname) {
                    out.push((cand.clone(), exp));
                }
            }
        }
        out
    }

    /// Validate that the symbol under `offset` can be safely renamed, returning its exact
    /// identifier span and current name. Rejects built-ins, keywords, and `node_modules`/`.d.ts`.
    pub fn prepare_rename(
        &mut self,
        path: impl AsRef<Path>,
        offset: u32,
    ) -> Option<(Span, String)> {
        let norm = normalize_path(path.as_ref(), Some(&self.root));
        if is_external_or_readonly_path(&norm) {
            return None;
        }
        let (ident_span, ident_name, is_aliased_local) = {
            let res = self.analyze_file_ref(&norm).ok()?;
            if let Some(r) = res.reference_at_offset(offset) {
                let aliased = res
                    .import_link_for_decl(r.target_span)
                    .is_some_and(|l| l.imported_name.as_deref().is_some_and(|imp| imp != r.name));
                (r.span, r.name.clone(), aliased)
            } else if let Some(b) = res
                .bindings
                .iter()
                .find(|b| b.span.start <= offset && offset < b.span.end)
            {
                let aliased = res
                    .import_link_for_decl(b.span)
                    .is_some_and(|l| l.imported_name.as_deref().is_some_and(|imp| imp != b.name));
                (b.span, b.name.clone(), aliased)
            } else {
                let g = res.global_reference_at_offset(offset)?;
                (g.span, g.name.clone(), false)
            }
        };

        if !is_aliased_local {
            let target = self.goto_definition(&norm, offset)?;
            if is_external_or_readonly_path(&target.path) {
                return None;
            }
        }

        Some((ident_span, ident_name))
    }

    /// Safely rename the local or cross-file workspace symbol at `offset` to `new_name`.
    pub fn rename_symbol(
        &mut self,
        path: impl AsRef<Path>,
        offset: u32,
        new_name: &str,
    ) -> Result<BTreeMap<PathBuf, Vec<TextReplacement>>, String> {
        if !is_valid_js_identifier(new_name) {
            return Err(format!("`{new_name}` is not a valid JavaScript identifier"));
        }
        let norm = normalize_path(path.as_ref(), Some(&self.root));
        let Some((_, old_name)) = self.prepare_rename(&norm, offset) else {
            return Err("symbol cannot be renamed".to_string());
        };

        // Check if cursor is on an aliased import (`import { foo as bar }`): rename only local alias!
        let local_alias_decl = {
            let res = self
                .analyze_file_ref(&norm)
                .map_err(|e| format!("failed to analyze file: {e}"))?;
            let decl = res
                .reference_at_offset(offset)
                .map(|r| r.target_span)
                .or_else(|| {
                    res.bindings
                        .iter()
                        .find(|b| b.span.start <= offset && offset < b.span.end)
                        .map(|b| b.span)
                });
            decl.filter(|&d| {
                res.import_link_for_decl(d)
                    .and_then(|l| l.imported_name.as_deref())
                    .is_some_and(|imp| imp != old_name)
            })
        };

        if let Some(alias_decl) = local_alias_decl {
            let mut spans = BTreeSet::new();
            spans.insert(alias_decl);
            if let Ok(res) = self.analyze_file_ref(&norm) {
                for r in &res.references {
                    if r.target_span == alias_decl {
                        spans.insert(r.span);
                    }
                }
            }
            let edits = spans
                .into_iter()
                .map(|span| TextReplacement {
                    span,
                    new_text: new_name.to_string(),
                })
                .collect();
            let mut out = BTreeMap::new();
            out.insert(norm, edits);
            return Ok(out);
        }

        // Warm any un-analyzed workspace files mentioning `old_name` so cross-file references
        // in closed files are also discovered and updated cleanly.
        for cand in self.discover_project_files(300) {
            if is_external_or_readonly_path(&cand) || self.results.contains_key(&cand) {
                continue;
            }
            if let Ok(src) = self.read_file_content(&cand)
                && src.contains(&old_name)
            {
                let _ = self.analyze_file(&cand);
            }
        }

        let refs = self.find_references(&norm, offset, true);
        if refs.is_empty() {
            return Err("no renameable references found".to_string());
        }

        let mut by_file: BTreeMap<PathBuf, BTreeSet<Span>> = BTreeMap::new();
        for loc in refs {
            if is_external_or_readonly_path(&loc.path) {
                continue;
            }
            by_file.entry(loc.path).or_default().insert(loc.span);
        }

        let mut out: BTreeMap<PathBuf, Vec<TextReplacement>> = BTreeMap::new();
        for (file_path, spans) in by_file {
            let edits: Vec<TextReplacement> = spans
                .into_iter()
                .map(|span| TextReplacement {
                    span,
                    new_text: new_name.to_string(),
                })
                .collect();
            if !edits.is_empty() {
                out.insert(file_path, edits);
            }
        }
        Ok(out)
    }

    /// Compute signature help for an active call site enclosing `offset` (works mid-typing
    /// on unclosed calls like `add(1, |`, combining inferred types, parameter names, and JSDoc).
    pub fn signature_help_at(
        &mut self,
        path: impl AsRef<Path>,
        offset: u32,
    ) -> Option<SignatureHelpInfo> {
        let norm = normalize_path(path.as_ref(), Some(&self.root));
        let source = self.read_file_content(&norm).ok()?;
        let call_ctx = find_enclosing_call(&source, offset)?;

        // Try direct hover lookup on the callee; if an unclosed `(` caused a parse error,
        // ephemerally blank `open_paren..cursor` with spaces so the callee still type-checks!
        let mut patched_src_opt: Option<String> = None;
        let mut patched_decl_span: Option<Span> = None;
        let hover = self
            .hover_info_at(&norm, call_ctx.callee_offset)
            .filter(|h| h.ty.contains("=>"))
            .or_else(|| {
                let mut patched = source.clone().into_bytes();
                let start = (call_ctx.open_paren as usize).min(patched.len());
                let end = (offset as usize).min(patched.len());
                for b in &mut patched[start..end] {
                    *b = b' ';
                }
                let patched_str = String::from_utf8(patched).ok()?;
                let is_html = is_html_filename(norm.to_string_lossy().as_ref());
                let res =
                    self.analyze_ephemeral(&norm, &patched_str, AnalyzeOptions::ide(is_html))?;
                let (ty, span) = res.type_at_offset(call_ctx.callee_offset)?;
                let doc = res
                    .doc_for_offset(call_ctx.callee_offset)
                    .map(str::to_string);
                patched_decl_span = res
                    .reference_at_offset(call_ctx.callee_offset)
                    .map(|r| r.target_span);
                patched_src_opt = Some(patched_str);
                Some(HoverInfo {
                    ty: ty.to_string(),
                    span,
                    doc,
                })
            })?;

        let (param_types, ret_type) = split_function_signature(&hover.ty)?;

        // Enrich with real source parameter names from the callee's declaration if available.
        let param_names = self
            .goto_definition(&norm, call_ctx.callee_offset)
            .and_then(|loc| {
                let target_src = self.read_file_content(&loc.path).ok()?;
                let target_name = loc
                    .path
                    .file_name()
                    .and_then(|n| n.to_str())
                    .unwrap_or("file.js");
                extract_param_names_at_decl(&target_src, target_name, loc.span)
            })
            .or_else(|| {
                let decl_span = patched_decl_span?;
                let patched_str = patched_src_opt.as_deref()?;
                let fname = norm
                    .file_name()
                    .and_then(|n| n.to_str())
                    .unwrap_or("file.js");
                extract_param_names_at_decl(patched_str, fname, decl_span)
            });

        let parameters: Vec<String> = if let Some(names) = param_names
            && !names.is_empty()
        {
            let count = names.len().max(param_types.len());
            (0..count)
                .map(|i| match (names.get(i), param_types.get(i)) {
                    (Some(n), Some(t)) => format!("{n}: {t}"),
                    (Some(n), None) => n.clone(),
                    (None, Some(t)) => t.clone(),
                    (None, None) => String::new(),
                })
                .filter(|s| !s.is_empty())
                .collect()
        } else {
            param_types
        };

        let label = format!("({}) => {ret_type}", parameters.join(", "));
        let active = if parameters.is_empty() {
            0
        } else {
            call_ctx
                .active_parameter
                .min(u32::try_from(parameters.len().saturating_sub(1)).unwrap_or(0))
        };

        Some(SignatureHelpInfo {
            label,
            doc: hover.doc,
            parameters,
            active_parameter: active,
        })
    }

    /// Highlight all same-file read/write occurrences of the symbol under `offset`.
    pub fn document_highlights_at(
        &mut self,
        path: impl AsRef<Path>,
        offset: u32,
    ) -> Vec<HighlightEntry> {
        let norm = normalize_path(path.as_ref(), Some(&self.root));
        let Ok(res) = self.analyze_file_ref(&norm) else {
            return Vec::new();
        };

        // 1. Resolved local lexical symbol (declaration + all local references).
        let target_decl = res
            .reference_at_offset(offset)
            .map(|r| r.target_span)
            .or_else(|| {
                res.bindings
                    .iter()
                    .find(|b| b.span.start <= offset && offset < b.span.end)
                    .map(|b| b.span)
            });

        if let Some(decl_span) = target_decl {
            let mut set = BTreeSet::new();
            set.insert(HighlightEntry {
                span: decl_span,
                kind: HighlightKind::Write,
            });
            for r in &res.references {
                if r.target_span == decl_span {
                    set.insert(HighlightEntry {
                        span: r.span,
                        kind: if r.is_write {
                            HighlightKind::Write
                        } else {
                            HighlightKind::Read
                        },
                    });
                }
            }
            return set.into_iter().collect();
        }

        // 2. Unbound global identifier (highlight all same-name global occurrences in this file).
        if let Some(gref) = res.global_reference_at_offset(offset) {
            let name = gref.name.as_str();
            let mut set = BTreeSet::new();
            for g in &res.global_references {
                if g.name == name {
                    set.insert(HighlightEntry {
                        span: g.span,
                        kind: HighlightKind::Read,
                    });
                }
            }
            return set.into_iter().collect();
        }

        Vec::new()
    }

    /// Extract multi-line folding ranges (`textDocument/foldingRange`) for JS, `.d.ts`, or HTML.
    pub fn folding_ranges(&self, path: impl AsRef<Path>) -> Vec<FoldingRangeInfo> {
        let norm = normalize_path(path.as_ref(), Some(&self.root));
        let Ok(source) = self.read_file_content(&norm) else {
            return Vec::new();
        };
        let filename = norm
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("file.js");
        extract_folding_ranges(&source, filename)
    }

    /// Extract sorted, non-overlapping semantic tokens (`textDocument/semanticTokens/full`).
    pub fn semantic_tokens(&mut self, path: impl AsRef<Path>) -> Vec<SemanticTokenInfo> {
        let norm = normalize_path(path.as_ref(), Some(&self.root));
        let Ok(source) = self.read_file_content(&norm) else {
            return Vec::new();
        };
        let filename = norm
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("file.js")
            .to_string();
        let Ok(res) = self.analyze_file_ref(&norm) else {
            return Vec::new();
        };
        extract_semantic_tokens(&source, &filename, res)
    }

    /// Extract non-noisy inferred type inlay hints within `[range_start, range_end]`.
    pub fn inlay_hints(
        &mut self,
        path: impl AsRef<Path>,
        range_start: u32,
        range_end: u32,
    ) -> Vec<InlayHintInfo> {
        let norm = normalize_path(path.as_ref(), Some(&self.root));
        let Ok(source) = self.read_file_content(&norm) else {
            return Vec::new();
        };
        let filename = norm
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("file.js")
            .to_string();
        if is_dts_filename(&filename) {
            return Vec::new();
        }
        let Ok(res) = self.analyze_file_ref(&norm) else {
            return Vec::new();
        };
        extract_inlay_hints(&source, &filename, &res.bindings, range_start, range_end)
    }

    /// Extract hierarchical outline symbols for `path` (JS, `.d.ts`, or HTML `<script>`).
    pub fn document_symbols(&mut self, path: impl AsRef<Path>) -> Vec<DocumentSymbolInfo> {
        let norm = normalize_path(path.as_ref(), Some(&self.root));
        let Ok(source) = self.read_file_content(&norm) else {
            return Vec::new();
        };
        let filename = norm
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("file.js")
            .to_string();
        let bindings = if is_dts_filename(&filename) {
            Vec::new()
        } else {
            self.analyze_file_ref(&norm)
                .map(|r| r.bindings.clone())
                .unwrap_or_default()
        };
        extract_document_symbols(&source, &filename, &bindings)
    }

    /// Search for symbols across all discovered project files and open overlays matching `query`.
    pub fn workspace_symbols(&self, query: &str) -> Vec<WorkspaceSymbolEntry> {
        let query_lower = query.to_ascii_lowercase();
        let files = self.discover_project_files(500);
        let mut results = Vec::new();

        for path in files {
            let Ok(source) = self.read_file_content(&path) else {
                continue;
            };
            let filename = path
                .file_name()
                .and_then(|n| n.to_str())
                .unwrap_or("file.js");
            let syms = extract_document_symbols(&source, filename, &[]);
            collect_matching_workspace_symbols(&syms, None, &path, &query_lower, &mut results);
            if results.len() >= 200 {
                break;
            }
        }

        results.sort_by(|a, b| {
            let a_exact = a.name.to_ascii_lowercase() == query_lower;
            let b_exact = b.name.to_ascii_lowercase() == query_lower;
            b_exact
                .cmp(&a_exact)
                .then_with(|| a.name.len().cmp(&b.name.len()))
                .then_with(|| a.name.cmp(&b.name))
                .then_with(|| a.path.cmp(&b.path))
        });
        results.truncate(200);
        results
    }

    /// Discover JS, HTML, and `.d.ts` files in the workspace (overlays + disk), deterministically
    /// ordered and skipping build/dependency directories.
    pub fn discover_project_files(&self, limit: usize) -> Vec<PathBuf> {
        let mut set = BTreeSet::new();
        for p in self.overlays.keys() {
            set.insert(p.clone());
        }
        if self.root.is_dir() {
            collect_workspace_files_bounded(&self.root, &mut set, limit);
        }
        set.into_iter().take(limit).collect()
    }

    /// Look up the simplified inferred hover type and span at UTF-8 byte `offset` in `path`.
    pub fn hover_at(&mut self, path: impl AsRef<Path>, offset: u32) -> Option<(String, Span)> {
        let norm = normalize_path(path.as_ref(), Some(&self.root));
        let res = self.analyze_file_ref(&norm).ok()?;
        res.type_at_offset(offset)
            .map(|(ty, span)| (ty.to_string(), span))
    }

    /// Look up the simplified inferred hover type, span, and leading JSDoc Markdown documentation
    /// (supporting local declarations, cross-file imports, HTML `<script src>`, and `.d.ts` files).
    pub fn hover_info_at(&mut self, path: impl AsRef<Path>, offset: u32) -> Option<HoverInfo> {
        let norm = normalize_path(path.as_ref(), Some(&self.root));
        let (ty, span, local_doc, import_link, global_ref_name) = {
            let res = self.analyze_file_ref(&norm).ok()?;
            let (ty, span) = res.type_at_offset(offset)?;
            let local_doc = res.doc_for_offset(offset).map(str::to_string);
            let decl = res
                .reference_at_offset(offset)
                .map(|r| r.target_span)
                .or_else(|| {
                    res.bindings
                        .iter()
                        .find(|b| b.span.start <= offset && offset < b.span.end)
                        .map(|b| b.span)
                });
            let link = decl.and_then(|d| res.import_link_for_decl(d).cloned());
            let gref = res
                .global_reference_at_offset(offset)
                .map(|g| g.name.clone());
            (ty.to_string(), span, local_doc, link, gref)
        };

        let mut doc = local_doc;
        if doc.is_none()
            && let Some(link) = import_link
        {
            let import_map = self.html_import_map_for(&norm);
            if let Some(target_path) =
                self.resolve_js_specifier(&norm, &link.specifier, import_map.as_ref())
            {
                if !self.summaries.contains_key(&target_path) {
                    let _ = self.check_file(&target_path);
                }
                doc = self.summaries.get(&target_path).and_then(|summary| {
                    match &link.imported_name {
                        Some(name) => summary
                            .export_doc(name)
                            .or_else(|| summary.global_doc(name))
                            .map(str::to_string),
                        None => None,
                    }
                });
            }
        }
        if doc.is_none()
            && let Some(gref_name) = global_ref_name
        {
            doc = self.find_global_doc(&norm, &gref_name);
        }

        Some(HoverInfo { ty, span, doc })
    }

    fn find_global_doc(&mut self, from_file: &Path, name: &str) -> Option<String> {
        if is_html_filename(from_file.to_string_lossy().as_ref())
            && let Ok(source) = self.read_file_content(from_file)
        {
            let extracted = extract_html_scripts(&source);
            let mut ext_paths = Vec::new();
            for entry in extracted.entries {
                if let ScriptEntry::External {
                    kind: ScriptKind::Classic,
                    src,
                    ..
                } = entry
                    && let Some(dep_path) = self.resolve_html_script_src(from_file, &src)
                {
                    ext_paths.push(dep_path);
                }
            }
            for dep_path in ext_paths.into_iter().rev() {
                if let Some(doc) = self
                    .summaries
                    .get(&dep_path)
                    .and_then(|s| s.global_doc(name))
                {
                    return Some(doc.to_string());
                }
            }
        }
        for dts_path in self.discover_ambient_dts_paths() {
            if let Some(doc) = self
                .summaries
                .get(&dts_path)
                .and_then(|s| s.global_doc(name))
            {
                return Some(doc.to_string());
            }
        }
        None
    }

    /// Resolve go-to-definition at UTF-8 byte `offset` in `path` (supports local bindings,
    /// cross-file ESM/CJS imports, and HTML `<script src="...">` classic globals).
    pub fn goto_definition(&mut self, path: impl AsRef<Path>, offset: u32) -> Option<FileLocation> {
        let norm = normalize_path(path.as_ref(), Some(&self.root));
        let (local_decl_span, import_link, global_ref_name) = {
            let res = self.analyze_file_ref(&norm).ok()?;
            let decl = res
                .reference_at_offset(offset)
                .map(|r| r.target_span)
                .or_else(|| {
                    res.bindings
                        .iter()
                        .find(|b| b.span.start <= offset && offset < b.span.end)
                        .map(|b| b.span)
                });
            let link = decl.and_then(|d| res.import_link_for_decl(d).cloned());
            let gref = res
                .global_reference_at_offset(offset)
                .map(|g| g.name.clone());
            (decl, link, gref)
        };

        if let Some(decl_span) = local_decl_span {
            // If the declaration is itself an import (`import { foo } from "./mod"` or CJS `require`),
            // jump straight to the exported symbol in the target module!
            if let Some(link) = import_link {
                let import_map = self.html_import_map_for(&norm);
                if let Some(target_path) =
                    self.resolve_js_specifier(&norm, &link.specifier, import_map.as_ref())
                {
                    if !self.summaries.contains_key(&target_path) {
                        let _ = self.check_file(&target_path);
                    }
                    let target_span = self
                        .summaries
                        .get(&target_path)
                        .and_then(|summary| match &link.imported_name {
                            Some(name) => summary
                                .export_span(name)
                                .or_else(|| summary.global_span(name)),
                            None => None,
                        })
                        .unwrap_or(Span::new(0, 0));
                    return Some(FileLocation {
                        path: target_path,
                        span: target_span,
                    });
                }
            }
            return Some(FileLocation {
                path: norm,
                span: decl_span,
            });
        }

        // 2. Unbound global reference referring to an external HTML `<script src="...">` or
        //    an ambient workspace `.d.ts` declaration (e.g. `globals.d.ts` for CDN scripts).
        if let Some(gref_name) = global_ref_name {
            if is_html_filename(norm.to_string_lossy().as_ref())
                && let Ok(source) = self.read_file_content(&norm)
            {
                let extracted = extract_html_scripts(&source);
                let mut ext_paths = Vec::new();
                for entry in extracted.entries {
                    if let ScriptEntry::External {
                        kind: ScriptKind::Classic,
                        src,
                        ..
                    } = entry
                        && let Some(dep_path) = self.resolve_html_script_src(&norm, &src)
                    {
                        ext_paths.push(dep_path);
                    }
                }
                // Browser load order: last classic `<script src>` defining the global wins.
                for dep_path in ext_paths.into_iter().rev() {
                    if !self.summaries.contains_key(&dep_path) {
                        let _ = self.check_file(&dep_path);
                    }
                    if let Some(span) = self
                        .summaries
                        .get(&dep_path)
                        .and_then(|s| s.global_span(&gref_name))
                    {
                        return Some(FileLocation {
                            path: dep_path,
                            span,
                        });
                    }
                }
            }

            for dts_path in self.discover_ambient_dts_paths() {
                if dts_path == norm {
                    continue;
                }
                if !self.summaries.contains_key(&dts_path) {
                    let _ = self.check_file(&dts_path);
                }
                if let Some(span) = self
                    .summaries
                    .get(&dts_path)
                    .and_then(|s| s.global_span(&gref_name))
                {
                    return Some(FileLocation {
                        path: dts_path,
                        span,
                    });
                }
            }
        }

        None
    }

    /// Find all local and known cross-file references to the symbol at UTF-8 byte `offset`.
    pub fn find_references(
        &mut self,
        path: impl AsRef<Path>,
        offset: u32,
        include_declaration: bool,
    ) -> Vec<FileLocation> {
        let Some(target) = self.goto_definition(path, offset) else {
            return Vec::new();
        };

        let mut locs: BTreeSet<FileLocation> = BTreeSet::new();
        if include_declaration {
            locs.insert(target.clone());
        }

        // Collect local references in the defining file.
        if let Ok(target_res) = self.analyze_file(&target.path) {
            for r in &target_res.references {
                if r.target_span == target.span {
                    locs.insert(FileLocation {
                        path: target.path.clone(),
                        span: r.span,
                    });
                }
            }
        }

        // Determine exported/global names that correspond to `target.span` in `target.path`.
        let mut exported_names: Vec<String> = Vec::new();
        let mut global_names: Vec<String> = Vec::new();
        if let Some(summary) = self.summaries.get(&target.path) {
            for (name, &span) in &summary.export_spans {
                if span == target.span {
                    exported_names.push(name.clone());
                }
            }
            for (name, &span) in &summary.global_spans {
                if span == target.span {
                    global_names.push(name.clone());
                }
            }
        }

        // Scan known reverse dependents for cross-file imports and HTML classic global usages.
        let dependents: Vec<PathBuf> = self
            .rev_deps
            .get(&target.path)
            .map(|s| s.iter().cloned().collect())
            .unwrap_or_default();

        for dep_file in dependents {
            let Ok(dep_res) = self.analyze_file(&dep_file) else {
                continue;
            };
            let import_map = self.html_import_map_for(&dep_file);
            for link in &dep_res.import_links {
                let resolved =
                    self.resolve_js_specifier(&dep_file, &link.specifier, import_map.as_ref());
                if resolved.as_deref() != Some(target.path.as_path()) {
                    continue;
                }
                let matches_export = match &link.imported_name {
                    Some(name) => exported_names.contains(name),
                    None => false,
                };
                if !matches_export {
                    continue;
                }
                if include_declaration {
                    locs.insert(FileLocation {
                        path: dep_file.clone(),
                        span: link.local_span,
                    });
                }
                for r in &dep_res.references {
                    if r.target_span == link.local_span {
                        locs.insert(FileLocation {
                            path: dep_file.clone(),
                            span: r.span,
                        });
                    }
                }
            }

            if !global_names.is_empty() && is_html_filename(dep_file.to_string_lossy().as_ref()) {
                for gref in &dep_res.global_references {
                    if global_names.contains(&gref.name) {
                        locs.insert(FileLocation {
                            path: dep_file.clone(),
                            span: gref.span,
                        });
                    }
                }
            }
        }

        locs.into_iter().collect()
    }

    /// Compute structural member completions (`expr.`) or in-scope identifier completions
    /// at UTF-8 byte `offset` in `path`.
    ///
    /// Includes inferred upper-bound requirements on uncalled function parameters
    /// (e.g. `function greet(user) { user.name.toUpperCase(); user.| }`) and gracefully
    /// recovers from incomplete trailing dots (`user.`).
    pub fn completions_at(&mut self, path: impl AsRef<Path>, offset: u32) -> Vec<CompletionEntry> {
        let norm = normalize_path(path.as_ref(), Some(&self.root));
        let Ok(source) = self.read_file_content(&norm) else {
            return Vec::new();
        };
        let cursor = (offset as usize).min(source.len());
        let bytes = source.as_bytes();

        // Walk back over any partially typed identifier prefix.
        let mut ident_start = cursor;
        while ident_start > 0 && is_js_ident_continue(bytes[ident_start - 1]) {
            ident_start -= 1;
        }
        let prefix = &source[ident_start..cursor];

        // Check if preceded by `.` (member property completion).
        let mut before_ident = ident_start;
        while before_ident > 0 && bytes[before_ident - 1].is_ascii_whitespace() {
            before_ident -= 1;
        }
        if before_ident > 0 && bytes[before_ident - 1] == b'.' {
            let dot_pos = before_ident - 1;
            let mut recv_end = dot_pos;
            while recv_end > 0 && bytes[recv_end - 1].is_ascii_whitespace() {
                recv_end -= 1;
            }
            if recv_end == 0 {
                return Vec::new();
            }
            let recv_offset = u32::try_from(recv_end - 1).unwrap_or(0);

            // Compute structural members on demand for ONLY the single expression covering
            // `recv_offset`. If the cursor sits right after a dangling `.` (e.g. `user.|`),
            // blank `dot_pos..cursor` with spaces up front to avoid a wasted double parse.
            let is_html = is_html_filename(norm.to_string_lossy().as_ref());
            let dot_opts = AnalyzeOptions::dot_completion(is_html, recv_offset);
            let is_dangling_dot =
                prefix.is_empty() && !bytes.get(cursor).is_some_and(|&b| is_js_ident_start(b));
            let patch_and_analyze = |ws: &mut Self| -> Option<Vec<TypeMember>> {
                let mut patched = source.clone().into_bytes();
                for b in &mut patched[dot_pos..cursor] {
                    *b = b' ';
                }
                let patched_str = String::from_utf8(patched).ok()?;
                let patched_res = ws.analyze_ephemeral(&norm, &patched_str, dot_opts)?;
                patched_res
                    .members_at_offset(recv_offset)
                    .map(|m| m.to_vec())
            };
            let members: Option<Vec<TypeMember>> = if is_dangling_dot {
                patch_and_analyze(self)
            } else {
                self.analyze_ephemeral(&norm, &source, dot_opts)
                    .and_then(|res| res.members_at_offset(recv_offset).map(|m| m.to_vec()))
                    .or_else(|| patch_and_analyze(self))
            };

            let Some(members) = members else {
                return Vec::new();
            };

            let prefix_lower = prefix.to_ascii_lowercase();
            return members
                .into_iter()
                .filter(|m| {
                    prefix_lower.is_empty()
                        || m.name.to_ascii_lowercase().starts_with(&prefix_lower)
                })
                .map(|m| CompletionEntry {
                    label: m.name,
                    detail: m.detail,
                    kind: match m.kind {
                        MemberKind::Method => CompletionKind::Method,
                        MemberKind::Property => CompletionKind::Property,
                    },
                    doc: None,
                    additional_edits: Vec::new(),
                })
                .collect();
        }

        // Otherwise: identifier completions from local bindings + in-scope globals/builtins.
        let is_html = is_html_filename(norm.to_string_lossy().as_ref());
        let Some(res) =
            self.analyze_ephemeral(&norm, &source, AnalyzeOptions::ident_completion(is_html))
        else {
            return Vec::new();
        };
        let prefix_lower = prefix.to_ascii_lowercase();
        let mut by_name: BTreeMap<String, CompletionEntry> = BTreeMap::new();

        for (name, ty) in &res.global_completions {
            if prefix_lower.is_empty() || name.to_ascii_lowercase().starts_with(&prefix_lower) {
                let doc = self.find_global_doc(&norm, name);
                by_name.insert(
                    name.clone(),
                    CompletionEntry {
                        label: name.clone(),
                        detail: ty.clone(),
                        kind: classify_completion_kind(name, ty),
                        doc,
                        additional_edits: Vec::new(),
                    },
                );
            }
        }
        let import_map = self.html_import_map_for(&norm);
        for b in &res.bindings {
            if prefix_lower.is_empty() || b.name.to_ascii_lowercase().starts_with(&prefix_lower) {
                let mut doc = b.doc.clone();
                if doc.is_none()
                    && let Some(link) = res.import_link_for_decl(b.span)
                    && let Some(target_path) =
                        self.resolve_js_specifier(&norm, &link.specifier, import_map.as_ref())
                {
                    doc = self.summaries.get(&target_path).and_then(|summary| {
                        match &link.imported_name {
                            Some(name) => summary
                                .export_doc(name)
                                .or_else(|| summary.global_doc(name))
                                .map(str::to_string),
                            None => None,
                        }
                    });
                }
                by_name.insert(
                    b.name.clone(),
                    CompletionEntry {
                        label: b.name.clone(),
                        detail: b.inferred_type.clone(),
                        kind: classify_completion_kind(&b.name, &b.inferred_type),
                        doc,
                        additional_edits: Vec::new(),
                    },
                );
            }
        }

        // Auto-import completions from workspace ESM exports (only when user typed a prefix
        // so empty-prefix completions aren't flooded by the whole project).
        if !prefix_lower.is_empty() {
            let filename = norm
                .file_name()
                .and_then(|n| n.to_str())
                .unwrap_or("file.js");
            for (target_path, exp) in self.discover_workspace_exports(&norm) {
                if by_name.contains_key(&exp.name)
                    || !exp.name.to_ascii_lowercase().starts_with(&prefix_lower)
                {
                    continue;
                }
                let spec = relative_import_specifier(&norm, &target_path);
                if let Some(edit) =
                    plan_import_edit(&source, filename, offset, &exp.name, &spec, exp.is_default)
                {
                    by_name.insert(
                        exp.name.clone(),
                        CompletionEntry {
                            label: exp.name,
                            detail: format!("auto-import from \"{spec}\""),
                            kind: outline_to_completion_kind(exp.kind),
                            doc: exp.doc,
                            additional_edits: vec![TextReplacement {
                                span: edit.span,
                                new_text: edit.new_text,
                            }],
                        },
                    );
                }
            }
        }

        by_name.into_values().collect()
    }

    fn html_import_map_for(&self, path: &Path) -> Option<BTreeMap<String, String>> {
        if !is_html_filename(path.to_string_lossy().as_ref()) {
            return None;
        }
        let source = self.read_file_content(path).ok()?;
        Some(extract_html_scripts(&source).import_map)
    }

    /// Analyze a temporary source string for `path` without mutating cached workspace state
    /// (used for on-demand dot-completion and trailing-dot recovery).
    fn analyze_ephemeral(
        &mut self,
        path: &Path,
        patched_source: &str,
        options: AnalyzeOptions,
    ) -> Option<AnalysisResult> {
        let filename = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("file.js")
            .to_string();
        let mut visiting = HashSet::new();
        visiting.insert(path.to_path_buf());

        if is_html_filename(&filename) {
            let extracted = extract_html_scripts(patched_source);
            let mut ext_summaries: HashMap<String, ModuleSummary> = HashMap::new();
            let mut mod_summaries: HashMap<String, ModuleSummary> = HashMap::new();
            for entry in &extracted.entries {
                match entry {
                    ScriptEntry::External {
                        kind: ScriptKind::Classic,
                        src,
                        ..
                    } => {
                        if let Some(target_path) = self.resolve_html_script_src(path, src)
                            && let Some(summary) =
                                self.ensure_summary(&target_path, &mut visiting, true)
                        {
                            ext_summaries.insert(src.clone(), summary);
                        }
                    }
                    ScriptEntry::Inline(script) if script.kind == ScriptKind::Module => {
                        if let Some(target_offset) = options.member_offset
                            && script.base_offset > target_offset
                        {
                            break;
                        }
                        for spec in extract_js_specifiers(script.content, "inline.mjs") {
                            if !mod_summaries.contains_key(&spec)
                                && let Some(target_path) = self.resolve_js_specifier(
                                    path,
                                    &spec,
                                    Some(&extracted.import_map),
                                )
                                && let Some(summary) =
                                    self.ensure_summary(&target_path, &mut visiting, true)
                            {
                                mod_summaries.insert(spec, summary);
                            }
                        }
                    }
                    _ => {}
                }
            }
            let ext_refs: HashMap<String, &ModuleSummary> =
                ext_summaries.iter().map(|(k, v)| (k.clone(), v)).collect();
            let mod_refs: HashMap<String, &ModuleSummary> =
                mod_summaries.iter().map(|(k, v)| (k.clone(), v)).collect();
            let ambient = self.collect_ambient_dts_summaries(path, &mut visiting);
            let ambient_refs: Vec<&ModuleSummary> = ambient.iter().map(|(_, s)| s).collect();
            Some(analyze_html_with_ambient(
                patched_source,
                &ext_refs,
                &mod_refs,
                &ambient_refs,
                options,
            ))
        } else {
            let specs = extract_js_specifiers(patched_source, &filename);
            let mut dep_summaries: HashMap<String, ModuleSummary> = HashMap::new();
            for spec in specs {
                if let Some(target_path) = self.resolve_js_specifier(path, &spec, None)
                    && let Some(summary) = self.ensure_summary(&target_path, &mut visiting, false)
                {
                    dep_summaries.insert(spec, summary);
                }
            }
            let import_refs: HashMap<String, &ModuleSummary> =
                dep_summaries.iter().map(|(k, v)| (k.clone(), v)).collect();
            let ambient = self.collect_ambient_dts_summaries(path, &mut visiting);
            let ambient_refs: Vec<&ModuleSummary> = ambient.iter().map(|(_, s)| s).collect();
            Some(
                analyze_module_with_ambient(
                    patched_source,
                    &filename,
                    &import_refs,
                    &ambient_refs,
                    options,
                )
                .0,
            )
        }
    }

    fn analyze_file_ref(&mut self, path: &Path) -> Result<&AnalysisResult, std::io::Error> {
        let needs_run = !matches!(self.results.get(path), Some((_, true)));
        if needs_run {
            let mut visiting = HashSet::new();
            self.analyze_file_inner(path, &mut visiting, AnalyzeOptions::ide(false))?;
        }
        Ok(&self.results[path].0)
    }

    fn analyze_file_inner(
        &mut self,
        path: &Path,
        visiting: &mut HashSet<PathBuf>,
        options: AnalyzeOptions,
    ) -> Result<AnalysisResult, std::io::Error> {
        if let Some((cached, has_ide)) = self.results.get(path)
            && (!options.collect_hovers || *has_ide)
        {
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
            self.analyze_html_file(path, &source, visiting, options)
        } else if is_dts_filename(&filename) {
            self.analyze_dts_file(path, &filename, &source, visiting)
        } else {
            self.analyze_js_file(path, &filename, &source, visiting, options)
        };

        visiting.remove(path);
        self.results
            .insert(path.to_path_buf(), (result.clone(), options.collect_hovers));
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
        if self
            .analyze_file_inner(
                path,
                visiting,
                AnalyzeOptions::diagnostics_only(include_dom),
            )
            .is_ok()
        {
            return self.summaries.get(path).cloned();
        }
        None
    }

    fn analyze_dts_file(
        &mut self,
        path: &Path,
        filename: &str,
        source: &str,
        visiting: &mut HashSet<PathBuf>,
    ) -> AnalysisResult {
        let specifiers = extract_js_specifiers(source, filename);
        let mut resolved_deps = BTreeSet::new();
        let mut dep_summaries: HashMap<String, ModuleSummary> = HashMap::new();

        for spec in specifiers {
            if let Some(target_path) = self.resolve_js_specifier(path, &spec, None) {
                resolved_deps.insert(target_path.clone());
                if let Some(summary) = self.ensure_summary(&target_path, visiting, false) {
                    dep_summaries.insert(spec, summary);
                }
            }
        }

        let mut dep_import_names: HashMap<PathBuf, ImportedNames> = HashMap::new();
        for dep in &resolved_deps {
            dep_import_names.insert(dep.clone(), ImportedNames::wildcard());
        }
        self.set_file_deps(path, resolved_deps, dep_import_names);

        let import_refs: HashMap<String, &ModuleSummary> =
            dep_summaries.iter().map(|(k, v)| (k.clone(), v)).collect();

        self.analysis_runs += 1;
        let summary = analyze_dts_with_imports(source, filename, &import_refs);
        self.summaries.insert(path.to_path_buf(), summary);
        AnalysisResult::default()
    }

    fn discover_ambient_dts_paths(&self) -> Vec<PathBuf> {
        let mut paths = BTreeSet::new();
        for p in self.overlays.keys() {
            if is_dts_filename(p.to_string_lossy().as_ref()) {
                paths.insert(p.clone());
            }
        }
        for dir in [self.root.clone(), self.root.join("types")] {
            if let Ok(entries) = fs::read_dir(&dir) {
                for entry in entries.flatten() {
                    let p = entry.path();
                    if p.is_file() && is_dts_filename(p.to_string_lossy().as_ref()) {
                        paths.insert(normalize_path(&p, None));
                    }
                }
            }
        }
        paths.into_iter().collect()
    }

    fn collect_ambient_dts_summaries(
        &mut self,
        exclude: &Path,
        visiting: &mut HashSet<PathBuf>,
    ) -> Vec<(PathBuf, ModuleSummary)> {
        let mut out = Vec::new();
        for dts_path in self.discover_ambient_dts_paths() {
            if dts_path == exclude {
                continue;
            }
            if let Some(summary) = self.ensure_summary(&dts_path, visiting, false)
                && summary.has_ambient_globals()
            {
                out.push((dts_path, summary));
            }
        }
        out
    }

    fn analyze_js_file(
        &mut self,
        path: &Path,
        filename: &str,
        source: &str,
        visiting: &mut HashSet<PathBuf>,
        options: AnalyzeOptions,
    ) -> AnalysisResult {
        let import_map = extract_js_import_names(source, filename);
        let mut resolved_deps = BTreeSet::new();
        let mut dep_import_names: HashMap<PathBuf, ImportedNames> = HashMap::new();
        let mut dep_summaries: HashMap<String, ModuleSummary> = HashMap::new();

        for (spec, imported) in import_map {
            if let Some(target_path) = self.resolve_js_specifier(path, &spec, None) {
                resolved_deps.insert(target_path.clone());
                dep_import_names
                    .entry(target_path.clone())
                    .or_default()
                    .merge(imported);
                if let Some(summary) =
                    self.ensure_summary(&target_path, visiting, options.include_dom)
                {
                    dep_summaries.insert(spec, summary);
                }
            }
        }

        let ambient = self.collect_ambient_dts_summaries(path, visiting);
        for (dts_path, _) in &ambient {
            resolved_deps.insert(dts_path.clone());
            dep_import_names
                .entry(dts_path.clone())
                .or_default()
                .merge(ImportedNames::wildcard());
        }

        self.set_file_deps(path, resolved_deps, dep_import_names);

        let import_refs: HashMap<String, &ModuleSummary> =
            dep_summaries.iter().map(|(k, v)| (k.clone(), v)).collect();
        let ambient_refs: Vec<&ModuleSummary> = ambient.iter().map(|(_, s)| s).collect();

        self.analysis_runs += 1;
        let (result, summary) =
            analyze_module_with_ambient(source, filename, &import_refs, &ambient_refs, options);
        self.summaries.insert(path.to_path_buf(), summary);
        result
    }

    fn analyze_html_file(
        &mut self,
        path: &Path,
        source: &str,
        visiting: &mut HashSet<PathBuf>,
        options: AnalyzeOptions,
    ) -> AnalysisResult {
        let extracted = extract_html_scripts(source);
        let mut resolved_deps = BTreeSet::new();
        let mut dep_import_names: HashMap<PathBuf, ImportedNames> = HashMap::new();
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
                        dep_import_names
                            .entry(target_path.clone())
                            .or_default()
                            .merge(ImportedNames::wildcard());
                        if let Some(summary) = self.ensure_summary(&target_path, visiting, true) {
                            ext_summaries.insert(src.clone(), summary);
                        }
                    }
                }
                ScriptEntry::Inline(script) if script.kind == ScriptKind::Module => {
                    let imports = extract_js_import_names(script.content, "inline.mjs");
                    for (spec, imported) in imports {
                        if let Some(target_path) =
                            self.resolve_js_specifier(path, &spec, Some(&extracted.import_map))
                        {
                            resolved_deps.insert(target_path.clone());
                            dep_import_names
                                .entry(target_path.clone())
                                .or_default()
                                .merge(imported);
                            if !mod_summaries.contains_key(&spec)
                                && let Some(summary) =
                                    self.ensure_summary(&target_path, visiting, true)
                            {
                                mod_summaries.insert(spec, summary);
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        let ambient = self.collect_ambient_dts_summaries(path, visiting);
        for (dts_path, _) in &ambient {
            resolved_deps.insert(dts_path.clone());
            dep_import_names
                .entry(dts_path.clone())
                .or_default()
                .merge(ImportedNames::wildcard());
        }

        self.set_file_deps(path, resolved_deps, dep_import_names);

        let ext_refs: HashMap<String, &ModuleSummary> =
            ext_summaries.iter().map(|(k, v)| (k.clone(), v)).collect();
        let mod_refs: HashMap<String, &ModuleSummary> =
            mod_summaries.iter().map(|(k, v)| (k.clone(), v)).collect();
        let ambient_refs: Vec<&ModuleSummary> = ambient.iter().map(|(_, s)| s).collect();

        self.analysis_runs += 1;
        analyze_html_with_ambient(source, &ext_refs, &mod_refs, &ambient_refs, options)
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

        // 3. For bare package specifiers (`lodash`, `@scope/pkg`), prefer `.d.ts` declarations
        //    via `package.json` `"types"`/`"typings"`/`exports.types` or `@types/<pkg>` before
        //    falling back to inferring the package's JS source directly.
        if !spec.starts_with("./") && !spec.starts_with("../") && !spec.starts_with('/') {
            if let Ok(resolution) = self.dts_resolver.resolve(base_dir, spec) {
                let p = normalize_path(resolution.path(), None);
                if is_dts_filename(p.to_string_lossy().as_ref()) {
                    return Some(p);
                }
            }
            if let Some(at_types_spec) = definitely_typed_specifier(spec)
                && let Ok(resolution) = self.dts_resolver.resolve(base_dir, &at_types_spec)
            {
                let p = normalize_path(resolution.path(), None);
                if is_dts_filename(p.to_string_lossy().as_ref()) {
                    return Some(p);
                }
            }
        }

        // 4. Spec-compliant JS resolution via `oxc_resolver` (handles extensions, package.json,
        //    `exports`, `main`/`module`, `index.js`, and `node_modules`).
        if let Ok(resolution) = self.resolver.resolve(base_dir, spec) {
            return Some(normalize_path(resolution.path(), None));
        }

        // 5. Fallback disk probe for relative paths (including `.d.ts` declarations when no
        //    local `.js` file exists).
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

    fn set_file_deps(
        &mut self,
        file: &Path,
        new_deps: BTreeSet<PathBuf>,
        new_imports: HashMap<PathBuf, ImportedNames>,
    ) {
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
        self.dep_imports.insert(file.to_path_buf(), new_imports);
    }

    fn invalidate_affected_dependents(
        &mut self,
        start: &Path,
        changed: &ChangedExports,
    ) -> Vec<PathBuf> {
        let mut invalidated = Vec::new();
        let mut queue = VecDeque::new();
        let mut visited = HashSet::new();
        visited.insert(start.to_path_buf());

        if let Some(revs) = self.rev_deps.get(start) {
            for r in revs {
                let affected = self
                    .dep_imports
                    .get(r)
                    .and_then(|m| m.get(start))
                    .is_none_or(|imp| imp.is_affected_by(changed));
                if affected && visited.insert(r.clone()) {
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

fn spans_overlap(span: Span, start: u32, end: u32) -> bool {
    span.start <= end && span.end >= start
}

fn lines_overlap(source: &str, span: Span, start: u32, end: u32) -> bool {
    let s = (span.start as usize).min(source.len());
    let e = (span.end as usize).min(source.len());
    let line_start = source[..s].rfind('\n').map(|i| i + 1).unwrap_or(0) as u32;
    let line_end = source[e..]
        .find('\n')
        .map(|i| e + i)
        .unwrap_or(source.len()) as u32;
    line_start <= end && line_end >= start
}

fn outline_to_completion_kind(kind: OutlineKind) -> CompletionKind {
    match kind {
        OutlineKind::Function => CompletionKind::Function,
        OutlineKind::Class | OutlineKind::Interface | OutlineKind::Namespace => {
            CompletionKind::Class
        }
        OutlineKind::Method => CompletionKind::Method,
        OutlineKind::Property => CompletionKind::Property,
        OutlineKind::Variable | OutlineKind::Constant => CompletionKind::Variable,
    }
}

fn relative_import_specifier(from_file: &Path, target_file: &Path) -> String {
    let from_dir = from_file.parent().unwrap_or_else(|| Path::new("."));
    let from_comps: Vec<Component<'_>> = from_dir.components().collect();
    let target_comps: Vec<Component<'_>> = target_file.components().collect();

    let mut common = 0usize;
    while common < from_comps.len()
        && common < target_comps.len()
        && from_comps[common] == target_comps[common]
    {
        common += 1;
    }

    let mut parts: Vec<String> = Vec::new();
    for _ in common..from_comps.len() {
        parts.push("..".to_string());
    }
    for c in &target_comps[common..] {
        if let Component::Normal(os) = c {
            parts.push(os.to_string_lossy().into_owned());
        }
    }

    let joined = parts.join("/");
    if joined.starts_with("../") || joined.starts_with("./") {
        joined
    } else {
        format!("./{joined}")
    }
}

fn find_nullish_prop_dot(source: &str, diag_span: Span, message: &str) -> Option<(String, u32)> {
    let rest = message.strip_prefix("cannot read property `")?;
    let end_tick = rest.find('`')?;
    let prop = &rest[..end_tick];
    let tail = &rest[end_tick + 1..];
    if tail != " of `null`" && tail != " of `undefined`" {
        return None;
    }

    let start = (diag_span.start as usize).min(source.len());
    let end = (diag_span.end as usize).min(source.len());
    let slice = &source[start..end];
    let needle = format!(".{prop}");
    let rel = slice.rfind(&needle)?;
    if rel > 0 && slice.as_bytes()[rel - 1] == b'?' {
        return None;
    }
    Some((prop.to_string(), (start + rel) as u32))
}

fn is_js_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_' || b == b'$'
}

fn is_valid_js_identifier(name: &str) -> bool {
    let bytes = name.as_bytes();
    if bytes.is_empty() || !is_js_ident_start(bytes[0]) {
        return false;
    }
    if !bytes[1..].iter().all(|&b| is_js_ident_continue(b)) {
        return false;
    }
    !matches!(
        name,
        "break"
            | "case"
            | "catch"
            | "class"
            | "const"
            | "continue"
            | "debugger"
            | "default"
            | "delete"
            | "do"
            | "else"
            | "enum"
            | "export"
            | "extends"
            | "false"
            | "finally"
            | "for"
            | "function"
            | "if"
            | "import"
            | "in"
            | "instanceof"
            | "new"
            | "null"
            | "return"
            | "super"
            | "switch"
            | "this"
            | "throw"
            | "true"
            | "try"
            | "typeof"
            | "var"
            | "void"
            | "while"
            | "with"
            | "yield"
            | "let"
            | "await"
    )
}

fn is_external_or_readonly_path(path: &Path) -> bool {
    let s = path.to_string_lossy();
    is_dts_filename(&s)
        || path
            .components()
            .any(|c| c.as_os_str().to_str() == Some("node_modules"))
}

fn collect_matching_workspace_symbols(
    syms: &[DocumentSymbolInfo],
    container: Option<&str>,
    path: &Path,
    query_lower: &str,
    out: &mut Vec<WorkspaceSymbolEntry>,
) {
    for sym in syms {
        if matches_symbol_query(&sym.name, query_lower) {
            out.push(WorkspaceSymbolEntry {
                name: sym.name.clone(),
                kind: sym.kind,
                path: path.to_path_buf(),
                span: sym.selection_span,
                container_name: container.map(str::to_string),
            });
        }
        if !sym.children.is_empty() {
            collect_matching_workspace_symbols(
                &sym.children,
                Some(&sym.name),
                path,
                query_lower,
                out,
            );
        }
    }
}

fn matches_symbol_query(name: &str, query_lower: &str) -> bool {
    if query_lower.is_empty() {
        return true;
    }
    let name_lower = name.to_ascii_lowercase();
    if name_lower.contains(query_lower) {
        return true;
    }
    // Simple fuzzy subsequence match (like gopls/fzf).
    let mut q_chars = query_lower.chars();
    let mut current = q_chars.next();
    for ch in name_lower.chars() {
        if let Some(target) = current
            && ch == target
        {
            current = q_chars.next();
            if current.is_none() {
                return true;
            }
        }
    }
    current.is_none()
}

fn collect_workspace_files_bounded(dir: &Path, out: &mut BTreeSet<PathBuf>, limit: usize) {
    if out.len() >= limit {
        return;
    }
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|x| x.path())).collect();
    paths.sort();
    for p in paths {
        if out.len() >= limit {
            return;
        }
        let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if matches!(
            name,
            ".git" | "node_modules" | "target" | "dist" | "build" | ".next" | ".cache"
        ) {
            continue;
        }
        if p.is_dir() {
            collect_workspace_files_bounded(&p, out, limit);
        } else if is_dts_filename(name)
            || matches!(
                p.extension().and_then(|e| e.to_str()),
                Some("js" | "mjs" | "cjs" | "html" | "htm")
            )
        {
            out.insert(normalize_path(&p, None));
        }
    }
}

fn is_js_ident_continue(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'$'
}

fn classify_completion_kind(name: &str, detail: &str) -> CompletionKind {
    if detail.contains("=>") {
        if name.starts_with(|c: char| c.is_ascii_uppercase()) {
            CompletionKind::Class
        } else {
            CompletionKind::Function
        }
    } else {
        CompletionKind::Variable
    }
}

fn js_candidate_paths(base: &Path) -> Vec<PathBuf> {
    let mut out = vec![base.to_path_buf()];
    if base.extension().is_none() {
        for ext in ["js", "mjs", "cjs", "d.ts", "d.mts", "d.cts"] {
            out.push(base.with_extension(ext));
        }
        for index in ["index.js", "index.mjs", "index.cjs", "index.d.ts"] {
            out.push(base.join(index));
        }
    }
    out
}

/// Convert a bare npm specifier (`foo`, `foo/bar`, `@scope/pkg`) into its DefinitelyTyped
/// `@types/...` lookup specifier (`@types/foo`, `@types/foo/bar`, `@types/scope__pkg`).
fn definitely_typed_specifier(spec: &str) -> Option<String> {
    if spec.starts_with("@types/") {
        return None;
    }
    if let Some(rest) = spec.strip_prefix('@') {
        let mut parts = rest.splitn(3, '/');
        let scope = parts.next()?;
        let pkg = parts.next()?;
        let subpath = parts.next();
        let mangled = format!("@types/{scope}__{pkg}");
        Some(match subpath {
            Some(sub) => format!("{mangled}/{sub}"),
            None => mangled,
        })
    } else {
        Some(format!("@types/{spec}"))
    }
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

    #[test]
    fn supports_cross_file_definition_references_and_structural_completions() {
        let mut ws = Workspace::new("/ide-proj");
        let utils_src = "export function wrap(x) {\n  return [x];\n}\nexport class Box {\n  constructor(v) { this.value = v; }\n  get() { return this.value; }\n}\n";
        let utils_path = ws.set_overlay("utils.js", utils_src);

        let main_src = r#"import { wrap, Box } from "./utils.js";

const items = wrap("hi");
const b = new Box(42);

function greet(user) {
  const upper = user.name.toUpperCase();
  return upper;
}
"#;
        let main_path = ws.set_overlay("main.js", main_src);

        // 1. Go-to-definition from `wrap("hi")` jumps across files straight into `utils.js`!
        let call_wrap_off = main_src.find("wrap(\"hi\")").unwrap() as u32;
        let def = ws
            .goto_definition(&main_path, call_wrap_off)
            .expect("expected cross-file definition");
        assert_eq!(def.path, utils_path);
        assert_eq!(
            &utils_src[def.span.start as usize..def.span.end as usize],
            "wrap"
        );

        // 2. Find references from `wrap` in `utils.js` finds both declaration & cross-file uses!
        let decl_wrap_off = utils_src.find("wrap").unwrap() as u32;
        let refs = ws.find_references(&utils_path, decl_wrap_off, true);
        assert!(refs.iter().any(|r| r.path == utils_path));
        assert!(
            refs.iter()
                .any(|r| r.path == main_path && r.span.start == call_wrap_off)
        );

        // 3. Mid-typing dot completion on `b.` suggests imported class fields & methods!
        let main_b_dot = main_src.replace("const b = new Box(42);", "const b = new Box(42);\nb.");
        ws.update_file(&main_path, &main_b_dot);
        let b_dot_off = (main_b_dot.find("b.\n").unwrap() + 2) as u32;
        let b_comps = ws.completions_at(&main_path, b_dot_off);
        let b_labels: Vec<&str> = b_comps.iter().map(|c| c.label.as_str()).collect();
        assert!(b_labels.contains(&"value"), "got: {b_comps:?}");
        assert!(b_labels.contains(&"get"), "got: {b_comps:?}");

        // 4. Mid-typing dot completion on uncalled parameter `user.` suggests `name` from upper bound!
        let main_user_dot = main_src.replace("  return upper;", "  user.\n  return upper;");
        ws.update_file(&main_path, &main_user_dot);
        let user_dot_off = (main_user_dot.find("user.\n").unwrap() + 5) as u32;
        let user_comps = ws.completions_at(&main_path, user_dot_off);
        assert!(
            user_comps.iter().any(|c| c.label == "name"),
            "expected upper-bound property `name` on uncalled param, got: {user_comps:?}"
        );

        // 5. HTML `<script src>` go-to-definition & DOM dot-completion (`document.`)!
        let html_src = "<!doctype html>\n<script src=\"./utils.js\"></script>\n<script>\n  const list = wrap(1);\n</script>\n";
        let html_path = ws.set_overlay("index.html", html_src);
        let html_wrap_off = html_src.find("wrap(1)").unwrap() as u32;
        let html_def = ws
            .goto_definition(&html_path, html_wrap_off)
            .expect("expected HTML script-src definition");
        assert_eq!(html_def.path, utils_path);
        assert_eq!(
            &utils_src[html_def.span.start as usize..html_def.span.end as usize],
            "wrap"
        );

        let html_doc_dot = html_src.replace(
            "const list = wrap(1);",
            "const list = wrap(1);\n  document.",
        );
        ws.update_file(&html_path, &html_doc_dot);
        let doc_dot_off = (html_doc_dot.find("document.\n").unwrap() + "document.".len()) as u32;
        let doc_comps = ws.completions_at(&html_path, doc_dot_off);
        assert!(
            doc_comps.iter().any(|c| c.label == "getElementById"),
            "expected DOM completion `getElementById`, got: {doc_comps:?}"
        );
    }

    #[test]
    fn goto_definition_reuses_cached_dependency_summary_without_reanalyzing() {
        let mut ws = Workspace::new("/def-cache");
        let lib_path = ws.set_overlay("lib.js", "export function helper(x) { return x; }\n");
        let app_src = "import { helper } from './lib.js';\nconst out = helper(1);\n";
        let app_path = ws.set_overlay("app.js", app_src);

        // Analyzing `app.js` computes `lib.js`'s summary (diagnostics_only).
        let _ = ws.analyze_file(&app_path).unwrap();
        let runs_after_open = ws.analysis_runs();

        // Cross-file goto_definition should read `lib.js`'s cached summary directly without
        // triggering a full IDE analysis of `lib.js`.
        let call_off = app_src.find("helper(1)").unwrap() as u32;
        let def = ws
            .goto_definition(&app_path, call_off)
            .expect("expected definition");
        assert_eq!(def.path, lib_path);
        assert_eq!(ws.analysis_runs(), runs_after_open);
    }

    #[test]
    fn resolves_package_types_at_types_ambient_dts_and_rich_dom_libs() {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("jscheck_dts_ws_test_{unique}"));
        fs::create_dir_all(dir.join("node_modules/cool-pkg")).unwrap();
        fs::create_dir_all(dir.join("node_modules/@types/tiny-util")).unwrap();

        // 1. Package with `package.json` `"types"` pointing to `.d.ts` (even though JS is minified/opaque)
        fs::write(
            dir.join("node_modules/cool-pkg/package.json"),
            r#"{"name":"cool-pkg","main":"index.js","types":"index.d.ts"}"#,
        )
        .unwrap();
        fs::write(
            dir.join("node_modules/cool-pkg/index.js"),
            "module.exports = eval('opaque');\n",
        )
        .unwrap();
        fs::write(
            dir.join("node_modules/cool-pkg/index.d.ts"),
            "export function greet(name: string): string;\nexport function box<T>(v: T): T[];\n",
        )
        .unwrap();

        // 2. Package typed via `@types/tiny-util`
        fs::write(
            dir.join("node_modules/@types/tiny-util/package.json"),
            r#"{"name":"@types/tiny-util","types":"index.d.ts"}"#,
        )
        .unwrap();
        fs::write(
            dir.join("node_modules/@types/tiny-util/index.d.ts"),
            "export function double(n: number): number;\n",
        )
        .unwrap();

        // 3. Ambient workspace `globals.d.ts` typing a CDN library loaded in HTML
        let globals_dts = r#"
declare namespace gsap {
    export function to(target: any, vars: { x?: number; duration?: number }): { pause(): void };
    export const version: string;
}
"#;
        let globals_path = normalize_path(&dir.join("globals.d.ts"), None);
        fs::write(&globals_path, globals_dts).unwrap();

        fs::write(
            dir.join("app.js"),
            r#"
import { greet, box } from "cool-pkg";
import { double } from "tiny-util";

const msg = greet("world");
const nums = box(42);
const strs = box("hi");
const doubled = double(21);
"#,
        )
        .unwrap();

        let html_src = r##"<!doctype html>
<script src="https://cdn.example.com/gsap.min.js"></script>
<script>
const tw = gsap.to("#box", { x: 100, duration: 1 });
const ver = gsap.version;
const u = new URL("https://example.com/a?x=1");
const host = u.hostname;
const cloned = structuredClone("hello");
const el = document.getElementById("box");
if (el) {
  const rect = el.getBoundingClientRect();
  const w = rect.width;
}
</script>
"##;
        fs::write(dir.join("index.html"), html_src).unwrap();

        let mut ws = Workspace::new(&dir);

        let app_res = ws.analyze_file(dir.join("app.js")).unwrap();
        assert!(
            app_res.diagnostics.is_empty(),
            "unexpected app.js diagnostics: {:?}",
            app_res.diagnostics
        );
        assert_eq!(binding_type(&app_res, "msg"), "string");
        assert_eq!(binding_type(&app_res, "nums"), "number[]");
        assert_eq!(binding_type(&app_res, "strs"), "string[]");
        assert_eq!(binding_type(&app_res, "doubled"), "number");

        let html_path = dir.join("index.html");
        let html_res = ws.analyze_file(&html_path).unwrap();
        assert!(
            html_res.diagnostics.is_empty(),
            "unexpected index.html diagnostics: {:?}",
            html_res.diagnostics
        );
        assert_eq!(binding_type(&html_res, "ver"), "string");
        assert_eq!(binding_type(&html_res, "host"), "string");
        assert_eq!(binding_type(&html_res, "cloned"), "string");
        assert_eq!(binding_type(&html_res, "w"), "number");

        // Go-to-definition on `gsap` inside HTML jumps straight into `globals.d.ts`!
        let gsap_off = html_src.find("gsap.to").unwrap() as u32;
        let gsap_def = ws
            .goto_definition(&html_path, gsap_off)
            .expect("expected ambient dts definition");
        assert_eq!(gsap_def.path, globals_path);

        // Dot completion on `gsap.` lists `to` and `version`!
        let gsap_dot_off = (html_src.find("gsap.to").unwrap() + 5) as u32;
        let comps = ws.completions_at(&html_path, gsap_dot_off);
        let labels: Vec<&str> = comps.iter().map(|c| c.label.as_str()).collect();
        assert!(labels.contains(&"to"), "got: {comps:?}");
        assert!(labels.contains(&"version"), "got: {comps:?}");

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn surfaces_jsdoc_prose_in_local_cross_file_dts_and_html_hover_and_completion() {
        let mut ws = Workspace::new("/jsdoc-proj");
        let math_dts = r#"
/**
 * Linearly interpolates between `a` and `b`.
 * @param {number} a - Start value
 * @param {number} b - End value
 * @returns {number} Interpolated number
 */
export function lerp(a: number, b: number, t: number): number;
"#;
        ws.set_overlay("math.d.ts", math_dts);

        let app_src = r#"import { lerp } from "./math.d.ts";

/** Greets a user by display name. */
function greet(name) {
  return "Hello, " + name;
}

const r = lerp(0, 10, 0.5);
const g = greet("Ada");
"#;
        let app_path = ws.set_overlay("app.js", app_src);

        // 1. Cross-file `.d.ts` JSDoc appears when hovering `lerp(...)` in `app.js`!
        let lerp_off = app_src.find("lerp(0").unwrap() as u32;
        let lerp_hover = ws
            .hover_info_at(&app_path, lerp_off)
            .expect("expected lerp hover");
        let lerp_doc = lerp_hover.doc.expect("expected cross-file d.ts JSDoc");
        assert!(
            lerp_doc.contains("Linearly interpolates"),
            "got: {lerp_doc}"
        );
        assert!(
            lerp_doc.contains("`@param` `a` — Start value"),
            "got: {lerp_doc}"
        );

        // 2. Local JS JSDoc appears when hovering `greet(...)`!
        let greet_off = app_src.find("greet(\"Ada\")").unwrap() as u32;
        let greet_hover = ws
            .hover_info_at(&app_path, greet_off)
            .expect("expected greet hover");
        assert_eq!(
            greet_hover.doc.as_deref(),
            Some("Greets a user by display name.")
        );

        // 3. Identifier completions include JSDoc documentation for both local & imported symbols!
        let comp_off = app_src.find("greet(\"Ada\")").unwrap() as u32 + 2;
        let comps = ws.completions_at(&app_path, comp_off);
        let greet_item = comps
            .iter()
            .find(|c| c.label == "greet")
            .expect("expected greet completion");
        assert_eq!(
            greet_item.doc.as_deref(),
            Some("Greets a user by display name.")
        );

        // 4. JSDoc `@param {User}` provides dot-completion on an uncalled function parameter!
        let param_src = r#"
/**
 * @typedef {{ id: number, email: string }} Account
 */
/** @param {Account} acct */
function inspectAccount(acct) {
  acct.
}
"#;
        let param_path = ws.set_overlay("param_hint.js", param_src);
        let acct_dot_off = (param_src.find("acct.\n").unwrap() + 5) as u32;
        let acct_comps = ws.completions_at(&param_path, acct_dot_off);
        let acct_labels: Vec<&str> = acct_comps.iter().map(|c| c.label.as_str()).collect();
        assert!(acct_labels.contains(&"id"), "got: {acct_comps:?}");
        assert!(acct_labels.contains(&"email"), "got: {acct_comps:?}");
    }

    #[test]
    fn provides_signature_help_and_read_write_document_highlights() {
        let mut ws = Workspace::new("/sig-proj");
        let src = r#"
/** Multiplies two numbers. */
function mul(a, b) {
  return a * b;
}
let total = mul(2, 3);
total = mul(total, 
"#;
        let path = ws.set_overlay("calc.js", src);

        // Signature help right after `mul(total, ` (mid-typing unclosed call, active param = 1!)
        let cursor = src.len() as u32;
        let sig = ws
            .signature_help_at(&path, cursor)
            .expect("expected signature help");
        assert_eq!(sig.active_parameter, 1);
        assert!(sig.label.contains("a:"), "got: {}", sig.label);
        assert!(sig.label.contains("b:"), "got: {}", sig.label);
        assert_eq!(sig.doc.as_deref(), Some("Multiplies two numbers."));

        // Document highlights on `total` distinguish write vs read!
        let clean_src = src.replace("total = mul(total, \n", "total = mul(total, 4);\n");
        ws.update_file(&path, &clean_src);
        let total_off = clean_src.find("total = mul(2").unwrap() as u32;
        let hl = ws.document_highlights_at(&path, total_off);
        assert_eq!(hl.len(), 3, "expected 3 occurrences of total, got: {hl:?}");
        assert!(hl.iter().any(|h| h.kind == HighlightKind::Write));
        assert!(hl.iter().any(|h| h.kind == HighlightKind::Read));
    }

    #[test]
    fn renames_symbols_across_files_respects_aliases_and_rejects_builtins() {
        let mut ws = Workspace::new("/rename-proj");
        let utils_src = "export function wrap(x) {\n  return [x];\n}\n";
        let utils_path = ws.set_overlay("utils.js", utils_src);
        let app_src =
            "import { wrap } from './utils.js';\nconst a = wrap(1);\nconst m = Math.max(1, 2);\n";
        let app_path = ws.set_overlay("app.js", app_src);
        let alias_src = "import { wrap as myWrap } from './utils.js';\nconst b = myWrap(2);\n";
        let alias_path = ws.set_overlay("alias.js", alias_src);

        // Builtin `Math` is rejected by prepare_rename!
        let math_off = app_src.find("Math").unwrap() as u32;
        assert!(ws.prepare_rename(&app_path, math_off).is_none());

        // Invalid keyword target rejected!
        let call_off = app_src.find("wrap(1)").unwrap() as u32;
        assert!(ws.rename_symbol(&app_path, call_off, "return").is_err());

        // Renaming aliased `myWrap` renames ONLY inside `alias.js`!
        let alias_call_off = alias_src.find("myWrap(2)").unwrap() as u32;
        let alias_edits = ws
            .rename_symbol(&alias_path, alias_call_off, "boxValue")
            .expect("alias rename");
        assert_eq!(alias_edits.len(), 1);
        assert!(alias_edits.contains_key(&alias_path));
        assert_eq!(alias_edits[&alias_path].len(), 2);

        // Renaming `wrap` from `app.js` updates BOTH `utils.js` and `app.js`!
        let edits = ws
            .rename_symbol(&app_path, call_off, "pack")
            .expect("cross-file rename");
        assert!(edits.contains_key(&utils_path), "got: {edits:?}");
        assert!(edits.contains_key(&app_path), "got: {edits:?}");
        assert_eq!(edits[&utils_path].len(), 1);
        assert_eq!(edits[&app_path].len(), 2);
    }

    fn apply_replacements(src: &str, mut edits: Vec<TextReplacement>) -> String {
        edits.sort_by_key(|a| std::cmp::Reverse(a.span.start));
        let mut out = src.to_string();
        for e in edits {
            out.replace_range(e.span.start as usize..e.span.end as usize, &e.new_text);
        }
        out
    }

    #[test]
    fn provides_auto_import_completions_and_merges_existing_imports() {
        let mut ws = Workspace::new("/auto-imp-proj");
        ws.set_overlay(
            "math.js",
            "/** Clamps a number. */\nexport function clamp(x, lo, hi) { return x; }\nexport function add(a, b) { return a + b; }\n",
        );

        // 1. Fresh file gets a new `import { clamp } from "./math.js";`
        let app_src = "const r = cla";
        let app_path = ws.set_overlay("app.js", app_src);
        let comps = ws.completions_at(&app_path, app_src.len() as u32);
        let clamp = comps
            .iter()
            .find(|c| c.label == "clamp")
            .expect("expected clamp auto-import completion");
        assert!(clamp.detail.contains("./math.js"), "got: {}", clamp.detail);
        assert_eq!(clamp.doc.as_deref(), Some("Clamps a number."));
        assert_eq!(clamp.additional_edits.len(), 1);
        let patched = apply_replacements(app_src, clamp.additional_edits.clone());
        assert_eq!(
            patched,
            "import { clamp } from \"./math.js\";\nconst r = cla"
        );

        // 2. Existing import from `./math.js` merges `, clamp` into the named list!
        let merged_src = "import { add } from \"./math.js\";\nconst r = cla";
        let merged_path = ws.set_overlay("merged.js", merged_src);
        let comps2 = ws.completions_at(&merged_path, merged_src.len() as u32);
        let clamp2 = comps2
            .iter()
            .find(|c| c.label == "clamp")
            .expect("expected merged clamp completion");
        let patched2 = apply_replacements(merged_src, clamp2.additional_edits.clone());
        assert_eq!(
            patched2,
            "import { add, clamp } from \"./math.js\";\nconst r = cla"
        );

        // 3. HTML `<script type="module">` auto-import inserts inside the module script block!
        let html_src = "<!doctype html>\n<script type=\"module\">\n  const r = cla\n</script>\n";
        let html_path = ws.set_overlay("index.html", html_src);
        let cursor = (html_src.find("cla\n").unwrap() + 3) as u32;
        let comps3 = ws.completions_at(&html_path, cursor);
        let clamp3 = comps3
            .iter()
            .find(|c| c.label == "clamp")
            .expect("expected HTML module auto-import");
        let patched3 = apply_replacements(html_src, clamp3.additional_edits.clone());
        assert_eq!(
            patched3,
            "<!doctype html>\n<script type=\"module\">\n  import { clamp } from \"./math.js\";\n  const r = cla\n</script>\n"
        );
    }

    #[test]
    fn provides_gopls_style_code_actions() {
        let mut ws = Workspace::new("/actions-proj");
        ws.set_overlay(
            "helpers.js",
            "export function formatUser(u) { return u.name; }\nexport function unusedHelper() { return 1; }\n",
        );

        // 1. Auto-import quick fix for unresolved symbol `formatUser`.
        let src1 = "const s = formatUser({ name: \"Ada\" });\n";
        let path1 = ws.set_overlay("one.js", src1);
        let off1 = src1.find("formatUser").unwrap() as u32;
        let acts1 = ws.code_actions(&path1, off1, off1 + 10);
        let imp_act = acts1
            .iter()
            .find(|a| a.title.contains("Import `formatUser`"))
            .expect("expected auto-import quick fix");
        assert_eq!(imp_act.kind, CodeActionKindInfo::QuickFix);
        assert!(imp_act.is_preferred);
        let after1 = apply_replacements(src1, imp_act.edits.clone());
        assert!(
            after1.starts_with("import { formatUser } from \"./helpers.js\";\n"),
            "got: {after1}"
        );

        // 2. Optional chaining `?.` quick fix on guaranteed null deref!
        let src2 = "const user = null;\nconst n = user.name;\n";
        let path2 = ws.set_overlay("two.js", src2);
        let off2 = src2.find("user.name").unwrap() as u32;
        let acts2 = ws.code_actions(&path2, off2, off2 + 9);
        let opt_act = acts2
            .iter()
            .find(|a| a.title.contains("optional chaining"))
            .expect("expected optional chaining quick fix");
        assert_eq!(opt_act.kind, CodeActionKindInfo::QuickFix);
        let after2 = apply_replacements(src2, opt_act.edits.clone());
        assert_eq!(after2, "const user = null;\nconst n = user?.name;\n");

        // 3. Generate JSDoc with inferred `@param` & `@returns` types!
        let src3 =
            "  function greet(user) {\n    return \"Hi, \" + user.name.toUpperCase();\n  }\n";
        let path3 = ws.set_overlay("three.js", src3);
        let off3 = src3.find("greet").unwrap() as u32;
        let acts3 = ws.code_actions(&path3, off3, off3);
        let doc_act = acts3
            .iter()
            .find(|a| a.title == "Generate JSDoc for `greet`")
            .expect("expected generate JSDoc action");
        assert_eq!(doc_act.kind, CodeActionKindInfo::Refactor);
        let after3 = apply_replacements(src3, doc_act.edits.clone());
        assert!(after3.contains("  /**\n   * @param {"), "got:\n{after3}");
        assert!(after3.contains("* @returns {string}"), "got:\n{after3}");
        assert!(
            after3.contains("   */\n  function greet(user)"),
            "got:\n{after3}"
        );

        // 4 & 5. Remove unused imports + Organize imports (bare packages before relative, sorted).
        let src4 = "import { unusedHelper, formatUser } from \"./helpers.js\";\nimport { z } from \"pkg-z\";\nconst r = formatUser({ name: \"Ada\" });\nconst x = z;\n";
        let path4 = ws.set_overlay("four.js", src4);
        let off4 = src4.find("unusedHelper").unwrap() as u32;
        let acts4 = ws.code_actions(&path4, off4, off4);
        assert!(
            acts4
                .iter()
                .any(|a| a.title == "Remove unused imports"
                    && a.kind == CodeActionKindInfo::QuickFix),
            "expected Remove unused imports quick fix, got: {acts4:?}"
        );
        let org_act = acts4
            .iter()
            .find(|a| a.kind == CodeActionKindInfo::SourceOrganizeImports)
            .expect("expected Organize imports action");
        let after4 = apply_replacements(src4, org_act.edits.clone());
        assert_eq!(
            after4,
            "import { z } from \"pkg-z\";\nimport { formatUser } from \"./helpers.js\";\nconst r = formatUser({ name: \"Ada\" });\nconst x = z;\n"
        );
    }

    #[test]
    fn preserves_conditional_branch_pruning_across_esm_modules() {
        let mut ws = Workspace::new("/cond-proj");
        ws.set_overlay(
            "maybe.js",
            "export function maybeReturn(o) {\n  if (o.doSomething) {\n    return o.doSomething();\n  } else {\n    return null;\n  }\n}\n",
        );
        let main_src = "import { maybeReturn } from \"./maybe.js\";\nconst o = { doSomething: () => 10 };\nconst y = maybeReturn(o);\nconst n = maybeReturn({});\n";
        let main_path = ws.set_overlay("main.js", main_src);
        let res = ws.analyze_file(&main_path).expect("analyze main.js");
        assert!(res.diagnostics.is_empty(), "got: {:?}", res.diagnostics);

        let y_ty = res
            .bindings
            .iter()
            .find(|b| b.name == "y")
            .map(|b| b.inferred_type.as_str());
        let n_ty = res
            .bindings
            .iter()
            .find(|b| b.name == "n")
            .map(|b| b.inferred_type.as_str());
        assert_eq!(y_ty, Some("number"));
        assert_eq!(n_ty, Some("null"));
    }

    #[test]
    fn exports_and_imports_auto_inferred_predicate_functions_across_modules() {
        let mut ws = Workspace::new("/pred-proj");
        ws.set_overlay(
            "guards.js",
            "export const isString = (x) => typeof x === \"string\";\nexport function hasRunner(o) {\n  return Boolean(o && typeof o.run === \"function\");\n}\n",
        );
        let app_src = "import { isString, hasRunner } from \"./guards.js\";\nfunction f(o) {\n  if (isString(o.label)) return o.label.toUpperCase();\n  return null;\n}\nfunction g(o) {\n  if (hasRunner(o)) return o.run();\n  return null;\n}\nconst a = f({ label: \"ok\" });\nconst b = f({});\nconst c = g({ run: () => 7 });\nconst d = g(null);\n";
        let app_path = ws.set_overlay("app.js", app_src);
        let res = ws.analyze_file(&app_path).expect("analyze app.js");
        assert!(res.diagnostics.is_empty(), "got: {:?}", res.diagnostics);

        let ty_of = |name: &str| {
            res.bindings
                .iter()
                .find(|b| b.name == name)
                .map(|b| b.inferred_type.as_str())
        };
        assert_eq!(ty_of("a"), Some("string"));
        assert_eq!(ty_of("b"), Some("null"));
        assert_eq!(ty_of("c"), Some("number"));
        assert_eq!(ty_of("d"), Some("null"));
    }

    #[test]
    fn propagates_dynamic_prototype_extension_across_esm_modules() {
        let mut ws = Workspace::new("/tsl-proj");
        ws.set_overlay(
            "Node.js",
            "export default class Node {\n  constructor() {\n    this.isNode = true;\n  }\n}\n",
        );
        ws.set_overlay(
            "AttributeNode.js",
            "import Node from \"./Node.js\";\nexport class AttributeNode extends Node {}\nexport const attribute = () => new AttributeNode();\n",
        );
        ws.set_overlay(
            "TSLCore.js",
            "import BaseNode from \"./Node.js\";\nconst Chaining = {};\nObject.setPrototypeOf(BaseNode.prototype, Chaining);\nexport const tslReady = true;\n",
        );
        ws.set_overlay("TSLBase.js", "export * from \"./TSLCore.js\";\n");
        ws.set_overlay(
            "Closed.js",
            "export class Closed {\n  constructor() { this.x = 1; }\n}\n",
        );
        let mat_path = ws.set_overlay(
            "Material.js",
            "import { attribute } from \"./AttributeNode.js\";\nimport \"./TSLBase.js\";\nimport { Closed } from \"./Closed.js\";\nconst pos = attribute();\nconst v = pos.lessThan(1).xyz();\nconst c = new Closed();\nc.nonexistent();\n",
        );

        let res = ws.analyze_file(&mat_path).expect("analyze Material.js");
        assert_eq!(
            res.diagnostics.len(),
            1,
            "expected only the Closed.nonexistent() error, got: {:?}",
            res.diagnostics
        );
        assert!(
            res.diagnostics[0]
                .message
                .contains("cannot call value of type `undefined`"),
            "unexpected diagnostic: {:?}",
            res.diagnostics[0]
        );
    }

    #[test]
    fn per_export_fingerprints_only_invalidate_importers_of_changed_exports() {
        let mut ws = Workspace::new("/fine-grain");
        let hub = ws.set_overlay(
            "hub.js",
            "export function alpha(x) { return x + 1; }\nexport function beta(s) { return s.toUpperCase(); }\n",
        );
        let uses_alpha = ws.set_overlay(
            "uses_alpha.js",
            "import { alpha } from \"./hub.js\";\nexport const a = alpha(1);\n",
        );
        let uses_beta = ws.set_overlay(
            "uses_beta.js",
            "import { beta } from \"./hub.js\";\nexport const b = beta(\"hi\");\n",
        );
        let barrel = ws.set_overlay("barrel.js", "export * from \"./hub.js\";\n");
        let downstream_alpha = ws.set_overlay(
            "downstream_alpha.js",
            "import { a } from \"./uses_alpha.js\";\nexport const a2 = a + 1;\n",
        );

        for f in [&uses_alpha, &uses_beta, &barrel, &downstream_alpha] {
            let res = ws.analyze_file(f).expect("analyze");
            assert!(res.diagnostics.is_empty(), "{f:?}: {:?}", res.diagnostics);
        }

        // 1. Adding a brand-new unused export to `hub.js` MUST NOT invalidate `uses_alpha`,
        //    `uses_beta`, or `downstream_alpha` — only `hub.js` itself and wildcard `barrel.js`!
        let inv_add = ws.update_file(
            &hub,
            "export function alpha(x) { return x + 1; }\nexport function beta(s) { return s.toUpperCase(); }\nexport const extra = 42;\n",
        );
        assert!(inv_add.contains(&hub));
        assert!(inv_add.contains(&barrel));
        assert!(
            !inv_add.contains(&uses_alpha),
            "unused export should not invalidate uses_alpha: {inv_add:?}"
        );
        assert!(
            !inv_add.contains(&uses_beta),
            "unused export should not invalidate uses_beta: {inv_add:?}"
        );
        assert!(!inv_add.contains(&downstream_alpha));

        // Re-warm barrel so it is cached again.
        let _ = ws.analyze_file(&barrel);

        // 2. Changing `alpha`'s return type invalidates `uses_alpha`, `downstream_alpha`, and
        //    wildcard `barrel`, while leaving `uses_beta` completely untouched!
        let inv_alpha = ws.update_file(
            &hub,
            "export function alpha(x) { return \"changed\"; }\nexport function beta(s) { return s.toUpperCase(); }\nexport const extra = 42;\n",
        );
        assert!(inv_alpha.contains(&hub));
        assert!(inv_alpha.contains(&uses_alpha));
        assert!(inv_alpha.contains(&downstream_alpha));
        assert!(inv_alpha.contains(&barrel));
        assert!(
            !inv_alpha.contains(&uses_beta),
            "changing alpha must not invalidate uses_beta: {inv_alpha:?}"
        );

        // 3. Internal-only edit (no export signature change) invalidates ONLY `hub.js`.
        let _ = ws.analyze_file(&uses_alpha);
        let inv_noop = ws.update_file(
            &hub,
            "// comment\nexport function alpha(x) { return \"changed\"; }\nexport function beta(s) { return s.toUpperCase(); }\nexport const extra = 42;\n",
        );
        assert_eq!(inv_noop, vec![hub]);
    }

    #[test]
    fn deterministic_incremental_and_ide_work_count_regression_gate() {
        let mut ws = Workspace::new("/perf-gate");

        // 5 hub modules, each exporting two independent functions (`alpha{i}`, `beta{i}`).
        let mut hubs = Vec::new();
        for i in 0..5 {
            hubs.push(ws.set_overlay(
                format!("src/hub_{i}.js"),
                format!(
                    "export function alpha{i}(x) {{ return [x]; }}\n\
                     export function beta{i}(n) {{ return n + 1; }}\n"
                ),
            ));
        }

        // 20 feature modules (10 import only `alpha`, 10 import only `beta`) forming a diamond.
        let mut features = Vec::new();
        for i in 0..20 {
            let h = i % 5;
            let src = if i < 10 {
                format!(
                    "import {{ alpha{h} }} from './hub_{h}.js';\n\
                     export const res{i} = alpha{h}({i});\n"
                )
            } else {
                format!(
                    "import {{ beta{h} }} from './hub_{h}.js';\n\
                     export const res{i} = beta{h}({i});\n"
                )
            };
            features.push(ws.set_overlay(format!("src/feat_{i}.js"), src));
        }

        // 5 HTML pages importing a single feature module via `<script type="module">`.
        let mut pages = Vec::new();
        for i in 0..5 {
            pages.push(ws.set_overlay(
                format!("page_{i}.html"),
                format!(
                    "<script type=\"module\">\n\
                     import {{ res{i} }} from './src/feat_{i}.js';\n\
                     const out = res{i};\n\
                     </script>\n"
                ),
            ));
        }

        // 1. Cold check analyzes every file at most once (no redundant diamond re-analysis).
        for f in hubs.iter().chain(&features).chain(&pages) {
            let res = ws.check_file(f).expect("check_file");
            assert!(res.diagnostics.is_empty(), "{f:?}: {:?}", res.diagnostics);
        }
        assert_eq!(ws.analysis_runs(), 30);

        // 2. Warm hover & cross-file go-to-definition must trigger ZERO re-analyses.
        let feat0 = &features[0];
        let _ = ws.analyze_file(feat0);
        let runs_after_open = ws.analysis_runs();
        let feat0_src = ws.read_file_content(feat0).unwrap();
        let hover_off = feat0_src.find("res0").unwrap() as u32;
        let def_off = feat0_src.find("alpha0").unwrap() as u32;
        assert!(ws.hover_at(feat0, hover_off).is_some());
        assert!(ws.goto_definition(feat0, def_off).is_some());
        assert_eq!(
            ws.analysis_runs(),
            runs_after_open,
            "warm hover and go-to-definition must not trigger re-analysis"
        );

        // 3. Internal body edit on `hub_0.js` invalidates ONLY `hub_0.js` (+1 run).
        let hub0 = &hubs[0];
        let runs_before = ws.analysis_runs();
        let inv_internal = ws.update_file(
            hub0,
            "export function alpha0(x) { const y = x; return [y]; }\n\
             export function beta0(n) { return n + 1; }\n",
        );
        assert_eq!(inv_internal.len(), 1);
        assert_eq!(ws.analysis_runs() - runs_before, 1);

        // 4. Adding an unused export on `hub_0.js` invalidates ONLY `hub_0.js` (0 dependents).
        let runs_before = ws.analysis_runs();
        let inv_unused = ws.update_file(
            hub0,
            "export function alpha0(x) { const y = x; return [y]; }\n\
             export function beta0(n) { return n + 1; }\n\
             export const unusedProbe = 123;\n",
        );
        assert_eq!(inv_unused, vec![hub0.clone()]);
        assert_eq!(ws.analysis_runs() - runs_before, 1);

        // 5. Changing `alpha0`'s signature invalidates ONLY `alpha0` importers (feat_0, feat_5,
        //    page_0) and NOT `beta0` importers (feat_10, feat_15)!
        let inv_alpha = ws.update_file(
            hub0,
            "export function alpha0(x) { return 'changed'; }\n\
             export function beta0(n) { return n + 1; }\n\
             export const unusedProbe = 123;\n",
        );
        assert!(inv_alpha.contains(&features[0]));
        assert!(inv_alpha.contains(&features[5]));
        assert!(inv_alpha.contains(&pages[0]));
        assert!(!inv_alpha.contains(&features[10]));
        assert!(!inv_alpha.contains(&features[15]));
    }
}
