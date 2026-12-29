---
name: gate1-fuzz
description: >-
  Runs Core-QME Gate 1 pure-Rust property fuzzing (bolero + proptest) to falsify Progress, Preservation, Mode Integrity, Control-Flow Linearity, Fire Triangle safety, and Grade-0 erasure equivalence. Use when validating core calculus changes or before invoking Gate 2 mechanized proofs.
---
# Gate 1: Pure-Rust Soundness Property Fuzzing

## Prerequisites
- Pure-Rust workspace compiles cleanly (`cargo test --workspace`).
- Target thresholds defined in `benchmarks/frozen/benchmark_targets.toml` (default 60 s budget, 0 counterexamples).

## Workflow Steps
1. **Run Gate 1 via the Rust harness:**
   ```bash
   cargo run -p qme-harness -- gate1
   ```
2. **Run targeted `qme-core` property and unit tests directly:**
   ```bash
   cargo test -p qme-core
   ```
   In M1+, run coverage-guided `bolero` + `proptest` fuzz targets for:
   - Progress & Preservation (Subject Reduction)
   - QTT 5-point semiring `{0, 1, Aff, Rel, omega}` non-promotability of `0`
   - OxCaml 3-axis mode integrity (`unique`/`aliased`, `once`/`many`, `local`/`global`)
   - Control-Flow Linearity ($F^\circ_{\text{eff}}$: multishot rejection of `once`/`unique`, abortive discharge)
   - CBPV Fire Triangle value-restriction & `Obs_0` erasure equivalence
3. **Handle Counterexamples Verbatim:**
   - If ANY counterexample is produced (`gate1_counterexamples > 0`), halt immediately before Gate 2.
   - Record the exact shrunk counterexample and verbatim stdout/stderr in `walkthrough.md` (never paraphrase or suppress failing seeds).
   - Fix the underlying rule or implementation in `crates/qme-core` (never weaken the property generator) and re-run until 0 counterexamples are reported.
