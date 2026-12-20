# Benchmarks & Incremental Architecture Evaluation

This document records reproducible latency and memory benchmarks for `jscheck-workspace` across both a deterministic offline synthetic repository and the real-world [Three.js](https://github.com/mrdoob/three.js) codebase (`src/` and `examples/`), along with the profiling-driven optimizations and our evaluation of `salsa` memoization.

---

## 1. How to Reproduce

All measurements are collected in `--release` mode using the repeatable harness in [`crates/jscheck-workspace/examples/bench_workspace.rs`](../crates/jscheck-workspace/examples/bench_workspace.rs):

```bash
# 1. Offline synthetic 500-file workspace (450 JS modules with diamond imports + 50 HTML pages)
cargo run --release -p jscheck-workspace --example bench_workspace

# 2. Real-world repositories (pass one or more directory paths)
cargo run --release -p jscheck-workspace --example bench_workspace -- /path/to/three.js/src
cargo run --release -p jscheck-workspace --example bench_workspace -- /path/to/three.js/examples
```

---

## 2. Results

Measured on Linux (`--release`), single-threaded, covering:
1. **Synthetic 500-file workspace:** 50 polymorphic leaf utility modules, 400 diamond-imported feature modules, and 50 HTML pages mixing `<script src>` and `<script type="module">`.
2. **Three.js `src/`:** 766 real-world ES modules (`Vector3.js`, `Object3D.js`, `BufferGeometry.js`, `WebGLRenderer.js`, TSL/WebGPU nodes, etc.).
3. **Three.js `examples/`:** 1,118 real-world files (622 interactive `.html` demos resolving 4.6 MB `build/` bundles via `<script type="importmap">` plus `examples/jsm/` add-on modules).

### Summary Table (After LSP Query Optimizations)

| Metric | Synthetic (500 files) | Three.js `src/` (766 JS) | Three.js `examples/` (1,118 HTML+JS) |
|---|---:|---:|---:|
| **Cold check (all files)** | 113.5 ms (0.23 ms/file) | 9.46 s (12.36 ms/file) | 34.03 s (30.44 ms/file) |
| **Open file (IDE analyze) p50 / p95** | — | 9.89 ms / 210.3 ms | 27.40 ms / 97.3 ms |
| **Hover (warm) p50 / p95** | **0.007 ms / 0.008 ms** | **0.017 ms / 0.025 ms** | **0.014 ms / 0.024 ms** |
| **Go-to-definition p50 / p95** | **0.012 ms / 0.013 ms** | **0.013 ms / 0.257 ms** | **0.011 ms / 0.173 ms** |
| **Find references (cross-file) p50 / p95** | 5.72 ms / 5.85 ms | — | — |
| **Dot completion (on-demand) p50 / p95** | **0.198 ms / 0.210 ms** | **7.35 ms / 51.9 ms** | **19.04 ms / 88.2 ms** |
| **Warm internal edit (hot hub file)** | **0.14 ms** (`leaf_0.js`, inv=1) | **42.7 ms** (`Vector3.js`, inv=1) | **91.2 ms** (`Addons.js`, inv=1) |
| **Warm signature edit (hot hub file)** | 6.57 ms (`leaf_0.js`, inv=85, 5 tabs) | 5.49 s (`Vector3.js`, inv=455, 12 tabs) | 93.7 ms (`Addons.js`, inv=1) |
| **Peak RSS** | 16.9 MB | 606.3 MB | 736.8 MB |

---

## 3. Profiling Hotspots Found & Fixed

Running the initial baseline against Three.js `src/` immediately exposed three interactive LSP hotspots that were invisible on small unit fixtures:

| Query (Three.js `src/` p95 / max) | Before | After | Speedup | Root Cause & Fix |
|---|---:|---:|---:|---|
| **Dot completion (`completions_at`)** | **4,375.7 ms** | **51.9 ms** | **84.3x** | Previously called `collect_type_members` and `format_type` on *every* expression/binding in the file and compacted a discarded `ModuleSummary`. Added `AnalyzeOptions::dot_completion(include_dom, offset)` so `InferCtx::finish` inspects only the narrowest candidate spans covering `recv_offset` (1 `collect_type_members` call instead of ~3,000), skips hover/semantic-node/summary materialization, and pre-blanks dangling dots to avoid double-parsing. |
| **Go-to-definition (`goto_definition`)** | **68.4 ms** | **0.257 ms** | **266x** | Cross-file jump previously called `analyze_file(&target_path)` (triggering full IDE hover + reference materialization on un-opened target files) even though it only reads `ModuleSummary::export_span`. Now reuses the already-cached `ModuleSummary` (falling back to `check_file` only if absent). |
| **Hover (`hover_at`)** | **1.29 ms** | **0.025 ms** | **51.6x** | Previously cloned the entire cached `AnalysisResult` on every hover/definition query. Added zero-clone internal `analyze_file_ref`. |

On Three.js `examples/`, the same fixes cut warm hover p95 from `0.953 ms` → `0.024 ms` (40x), go-to-definition p95 from `7.30 ms` → `0.173 ms` (42x), and dot completion p95 from `237.5 ms` → `88.2 ms` (2.7x).

---

## 4. `salsa` Memoization Decision

**Decision: Defer `salsa` for now; keep the current Flow-style `ModuleSummary` fingerprint cache.**

### Evidence
1. **Interactive LSP latency budgets are already met on real repositories:**
   - Warm hover (`≤ 0.025 ms` p95), go-to-definition (`≤ 0.26 ms` p95), and on-demand dot completion (`51.9 ms` p95 on Three.js `src/`, `88.2 ms` p95 on `examples/` with 4.6 MB importmap bundles) all feel instantaneous in Neovim/editors.
2. **Common-case edits already achieve 0-dependent invalidation:**
   - Editing the implementation body of `Vector3.js` (imported directly by 76 modules and transitively by 455 modules) leaves its exported `ModuleSummary::fingerprint` unchanged, invalidating **1 file** in **42.7 ms** with **0** dependents re-checked.
3. **Where a bottleneck *does* remain (signature-changing edits on central hubs):**
   - Adding a new export to `Vector3.js` changes its whole-file fingerprint, which currently evicts all 455 transitive dependent summaries eagerly; re-analyzing 12 open tabs then takes **5.49 s** because intermediate modules (`Matrix4.js`, `Box3.js`, `Object3D.js`, etc.) are re-analyzed transitively without per-export granularity or early-cutoff verification.
   - Note that adding a full `salsa` database does **not** speed up cold checks or single-file inference; its primary win here would be **lazy early-cutoff** (stopping propagation at direct importers whose own summary did not change) and **per-export fingerprints** (so adding an unused export to `Vector3.js` does not invalidate importers of `Vector3`).

### Trigger for Revisiting
Adopt per-export summary fingerprints with lazy dirty-flag early-cutoff (or `salsa` if query graphs grow significantly more complex) if real-world multi-thousand-file monorepo sessions show frequent signature-edit stalls (`> 200 ms` on open-tab re-checks).
