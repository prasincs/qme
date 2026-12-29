---
trigger: model_decision
description: Apply when designing, implementing, or modifying Core-QME Grade-0 (Obs_0) visualizations, content-addressed InfoTree queries, qme-viz projections, static SVG/HTML exports, or deterministic Live Probes.
---
# Grade-0 Visualization & Projection Rules (`Obs_0`)

- **Strict Universe Ordering (`Exec <= Prop_0 < Obs_0`):** Every visualization construct (`@[view_for(T)]`, `#probe(expr)`, `#diagram[...]`) produces `View : Obs_0` at QTT grade `0`.
  - **Runtime Erasure (`Obs_0 -/-> Exec_{>=1}`):** No runtime term may match or branch on `Obs_0`; the erasure pass replaces all `Obs_0` expressions with `()` prior to MIR lowering with zero binary/runtime overhead.
  - **Kernel Proof Isolation (`Obs_0 -/-> Prop_0`):** No dependent type index, definitional equality, or kernel proof term may depend on `Obs_0` (blocking metaprogram-to-kernel forgery).
- **Content-Addressed `InfoTree` Caching:** Key `qme-salsa` `InfoTree` and `qme-viz` widget caches strictly by the SHA-256 content hash of the enclosing definition to guarantee 0 spurious reloads on unrelated edits.
- **Deterministic Non-Perturbing Live Probes:** Execute probes exclusively under `provide { std.tasks.Tasks.Deterministic }`. Probes NEVER mutate live memory; interactive GUI manipulations emit hygienic source `TextEdit` rewrites only, which must pass full elaboration and kernel type-checking.
- **Headless Pure-Rust Snapshot Exports:** Export deterministic standalone SVG/HTML snapshots of Ownership Mode Graphs, Lexical Effect Scope Trees, Proof-State Inspectors, and Verified Semantic Zoom Lattices to `artifacts/viz/` via `crates/qme-viz` (no Node/React/headless browser dependencies).
