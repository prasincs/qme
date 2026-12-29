---
name: bvr-bench
description: >-
  Executes Core-QME Gate 3 systems, incremental-latency, Wasm-size, and Semantic Zoom compression benchmarks via qme-harness and records KEEP/DISCARD receipts in bench/results.jsonl and walkthrough.md. Use when evaluating compiler/runtime performance or closing M3 benchmark iterations.
---
# Gate 3: Reproducible Systems & Zoom Benchmarking (`qme-harness`)

Benchmark targets are pinned in `benchmarks/frozen/benchmark_targets.toml` (sourced from `@docs/research_baseline.md` §4.5).

## Workflow Steps
1. **Verify Governance & Frozen Spec Integrity First:**
   ```bash
   cargo run -p qme-harness -- check-governance
   ```
   Never proceed to Gate 3 if frozen `specs/` or `benchmarks/frozen/` hashes fail verification (post-freeze) or if Gate 1 / Gate 2 failed.
2. **Run Gate 3 Evaluation via Pure-Rust Harness:**
   ```bash
   cargo run -p qme-harness -- gate3
   ```
   Evaluates:
   - Single-line incremental check latency (`< 250 ms` target on 100k LOC prototype; `0` spurious widget reloads)
   - Runtime ratio vs. Rust (`<= 1.05x`), 1-shot handler resume (`<= 15 ns`), gzipped Wasm size, and `0` Grade-0 binary overhead
   - Verified Semantic Zoom compression ratio (`L0 LOC / L3 LOC >= 10x`) and `100%` explicit `TI`/`TS`/`LIVE` badge coverage
3. **Log Immutable Receipts:**
   - Append the `GateMetrics` JSONL entry (`KEEP` or `DISCARD`) to `bench/results.jsonl`.
   - Refresh `bench/scorecard.md` and embed verbatim Gate 1–3 outputs, Mermaid zoom lattice, and `artifacts/viz/` links into `walkthrough.md`.
   - Never fabricate or smooth metrics; if a threshold regresses, record `DISCARD` honestly.
