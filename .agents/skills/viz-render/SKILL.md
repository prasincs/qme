---
name: viz-render
description: >-
  Generates Pure-Rust Grade-0 (Obs_0) visual projections (Ownership Mode Graph, Lexical Effect Scope Tree, Proof-State Inspector, Verified Semantic Zoom Lattice) as deterministic SVG/HTML snapshots via qme-viz. Use when previewing M0 demos or refreshing walkthrough.md visual artifacts.
---
# Grade-0 Visualization & Snapshot Rendering (`qme-viz`)

Consult `.agents/rules/grade0-viz.md` to ensure strict `Exec <= Prop_0 < Obs_0` isolation and zero runtime/proof leakage.

## Workflow Steps
1. **Export Standalone M0 HTML/SVG Preview:**
   ```bash
   cargo run -p qme-viz -- --demo-html target/m0_demo.html
   ```
   Or run the full end-to-end M0 demo (hooks + core invariants + HTML/SVG export):
   ```bash
   cargo run -p qme-harness -- demo --html target/m0_demo.html
   ```
2. **Export Milestone Audit Snapshots (M2–M3):**
   Export refreshed Ownership Mode Graph, Lexical Effect Scope Tree, and Verified Semantic Zoom snapshots (e.g., `artifacts/viz/channel_zoom.html`) using `cargo run -p qme-viz -- ...` — strictly pure Rust with zero Node/React/headless browser tools.
3. **Verify `InfoTree` Cache Stability & Erasure:**
   ```bash
   cargo test -p qme-salsa
   cargo test -p qme-viz
   ```
   Confirm content-addressed `DefinitionHash` keys incur 0 spurious invalidations on unrelated edits and every `Obs_0` construct erases to `()` prior to MIR lowering.
4. **Inspect & Link in `walkthrough.md`:**
   Confirm the generated HTML/SVG file exists, renders clean self-contained SVG diagrams, and surfaces explicit `TI`/`TS`/`LIVE` badges (flagging any `TI` warning visibly).
