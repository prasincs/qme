# Core-QME Gate 3 Benchmark Scorecard

Frozen targets (`benchmarks/frozen/benchmark_targets.toml`): incremental check `<= 250 ms` (scale `100000` LOC, `<= 0` spurious reloads), runtime vs. Rust `<= 1.05x`, 1-shot handler resume `<= 15 ns`, Grade-0 binary overhead `<= 0 B`, Semantic Zoom compression `>= 10.0x` (`L0<=L1 >= TS`, composite `LIVE`).

| # | Label | Timestamp (UTC) | Commit | Profile | Decision | Pass | Incr. (ms) | Spurious | Runtime vs Rust | 1-Shot (ns) | Grade-0 | Zoom (L0/L3) | Badges | SMT |
|---:|---|---|---|---|---|---|---:|---:|---:|---:|---:|---:|---|---:|
| 1 | `m3-iter-1-baseline` | `2026-12-29T20:51:58Z` | `e166d6e` | `release` | **KEEP** | PASS | 16.89 | 0 | 0.897x (7.36 vs 8.21 ms) | 3.39 | 0 B | 43.85x (570/13) | `TS -> LIVE` | 13 |
| 2 | `m3-iter-2-reproducibility` | `2026-12-29T20:52:15Z` | `e166d6e` | `release` | **KEEP** | PASS | 15.54 | 0 | 0.909x (7.34 vs 8.07 ms) | 3.36 | 0 B | 43.85x (570/13) | `TS -> LIVE` | 13 |
| 3 | `m3-iter-3-release-confirm` | `2026-12-29T20:52:32Z` | `e166d6e` | `release` | **KEEP** | PASS | 16.60 | 0 | 0.918x (7.53 vs 8.20 ms) | 3.28 | 0 B | 43.85x (570/13) | `TS -> LIVE` | 13 |
| 4 | `gate3-m4-parity` | `2026-12-30T01:21:13Z` | `77f3640` | `release` | **KEEP** | PASS | 21.18 | 0 | 1.015x (20.11 vs 19.81 ms) | 1.29 | 0 B | 29.38x (382/13) | `TS -> LIVE` | 51 |
