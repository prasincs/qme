# QME (Quantitative · Modal · Effectful) — Milestone M4 & v0.1 Public Alpha Walkthrough & Three-Gate Verification Report

> **Status:** Milestones **M0 -> M1 -> M2 -> M2.5 -> M3 -> M4 -> v0.1 Public Alpha COMPLETE (`ADR-028`)**
> **Frozen Spec Integrity (`specs/SHA256SUMS`):** **7/7 OK** (zero unapproved edits to `specs/`, `benchmarks/frozen/`, `docs/research_baseline.md`, or `LICENSE`)
> **Workspace Hygiene:** 7 Pure-Rust crates (`crates/qme-{salsa,core,smt,viz,harness,hooks,web}`), `#![forbid(unsafe_code)]`, **0** Python/Node/TS/shell scripts, **0** clippy warnings, **295** workspace tests, **76/76** `.qme` corpus (`37` runnable + `39` must-fail adversarial)

---

## 1. Flagship Case Study: 4-Layer Colorless-Async Bounded FIFO Channel (`LIVE`)

Implemented in [async_channel_l3.qme](examples/async_channel_l3.qme) matching frozen [async_channel_l3.md](specs/async_channel_l3.md), compiled unmodified (full live `L0+L1+L2` past `-C lto=fat`) to both native `-O3` and `wasm32`, verified by [m3_channel_oracle.rs](crates/qme-core/tests/m3_channel_oracle.rs) and [m4_compiled_effects.rs](crates/qme-core/tests/m4_compiled_effects.rs), and mechanized across 4 distinct Lean 4 state machines (`RingSchedL0`, `OwnedSeqL1`, `ModalFiberL2`, `SpecL3`) in [ChannelL0L3.lean](proofs/SemanticZoom/ChannelL0L3.lean) & [FairLiveness.lean](proofs/SemanticZoom/FairLiveness.lean):

```mermaid
flowchart TB
  subgraph TOWER["Verified Semantic Zoom Refinement Chain — examples/async_channel_l3.qme"]
    direction LR
    L0["L0: RingSchedL0 (382 LOC)<br/>unique Array · Perceus reuse<br/>tail_eq · close_rx FIFO drain"]:::src
    L1["L1: OwnedSeqL1<br/>Owned algebraic Seq<br/>Event-B witness: ring_slice(buf, h, n)"]:::smt
    L2["L2: ModalFiberL2<br/>Yield (LinearOneShot)<br/>Cancel (AbortiveOneShot) + defer"]:::core
    L3["L3: SpecL3 (13 LOC)<br/>0 ≤ len ≤ cap · strict FIFO<br/>zero-leak close_rx → Seq"]:::proved

    L0 -->|"ChannelL0ToL1 [TS]<br/>sequential_bounded: true<br/>collapse unique → pure"| L1
    L1 -->|"ChannelL1ToL2 [LIVE]<br/>fair cooperative scheduler<br/>wet_ts_prefix_lift_live"| L2
    L2 -->|"ChannelL2ToL3 [LIVE]<br/>collapse once via lexical_defer<br/>Blaze ctx-local Yield"| L3
  end

  subgraph CERT["Certified Receipts & Anti-Laundering"]
    direction LR
    M1["29.38× Compression<br/>382 L0 / 13 L3 LOC (≥ 10×)<br/>4 distinct Lean 4 models · WET"]:::proved
    M2["51 Tier-1 SMT Discharges<br/>qme-smt Farkas/LRAT kernel<br/>bounds · Nat · ring invariants"]:::smt
    M3["25 Erased obs Probes (0 B)<br/>Native -O3 & Wasm32<br/>27,500 B == 27,500 B SHA-256"]:::obs
    M4["Anti-Laundering: TI ≺ TS ≺ LIVE<br/>Meet κ₁ ⊓ κ₂ · 100% badges<br/>No silent TI → LIVE promotion"]:::warn
  end

  TOWER ==> CERT

  classDef src fill:#1e293b,stroke:#94a3b8,stroke-width:2px,color:#f8fafc
  classDef smt fill:#451a03,stroke:#fbbf24,stroke-width:2px,color:#fffbeb
  classDef core fill:#1e1b4b,stroke:#818cf8,stroke-width:2px,color:#eef2ff
  classDef proved fill:#064e3b,stroke:#34d399,stroke-width:2.5px,color:#ecfdf5
  classDef obs fill:#083344,stroke:#22d3ee,stroke-width:2px,color:#ecfeff
  classDef warn fill:#4c0519,stroke:#fb7185,stroke-width:2px,stroke-dasharray: 4 2,color:#fff1f2

  style TOWER fill:transparent,stroke:#34d399,stroke-width:1.5px,stroke-dasharray: 5 4
  style CERT fill:transparent,stroke:#64748b,stroke-width:1.5px,stroke-dasharray: 5 4
```

- **Honest Zoom Compression Ratio:** `382 L0 LOC / 13 L3 LOC` = **`29.38×`** (frozen Gate 3 target `>= 10.0×`; test/demo drivers were moved outside `L0 END` in Wave 3 per `ADR-025`, replacing the padded M3 `570/13 = 43.85×` count).
- **Badge & Anti-Laundering Certification:** `100%` explicit badge coverage (`TS`, `LIVE`, `LIVE`), `L0 <= L1` = `TS` (zero collapsed effects, `sequential_bounded = true`), lifting validly under `LIVE` via `wet_ts_prefix_lift_live` routed through `CoreQME.Zoom.ts_lifts_under_live` & proof-carrying `CertifiedZoomEdge`.
- **Zero-Loss Linear Payload Safety (`ADR-013`):** `channel_l0_close_rx` drains every remaining buffered element in strict FIFO order (proved by `SemanticZoom.ChannelL0L3.ring_l0_close_rx_drains_exact` & `ring_l0_close_rx_preserves_tail_eq` in Lean 4 and differentially fuzzed against Rust `VecDeque`).
- **Fail-Closed Tier-1 SMT Discharges:** **`51`** linear refinement, unsigned/Nat non-negativity, and static array-bounds VCs inside [async_channel_l3.qme](examples/async_channel_l3.qme) discharged by `qme-smt` (`oxiz 0.3.4` behind our fail-closed Farkas/LRAT proof kernel).
- **Live L0+L1+L2 `0 B` Grade-0 Erasure:** `25` erased `obs` statements produce byte-for-byte identical native `-O3` Rust output and identical `wasm32` binaries (`27,500 B == 27,500 B`, SHA-256 `d7cdb3a02702e2e3`).

---

## 2. Three-Gate Autoresearch Scorecard & `bench/results.jsonl` Provenance

Logged immutably (append-only) to [bench/results.jsonl](bench/results.jsonl) and summarized in [bench/scorecard.md](bench/scorecard.md):

| # | Run Label | Commit | Decision | Gate 1 | Gate 2 | Incr. (`100k+` LOC) | Spurious | Runtime vs Rust (`-O3`) | 1-Shot Resume | Grade-0 Overhead | Zoom (`L0/L3`) | SMT | Badges |
|---:|---|---|---|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| **1** | `m3-iter-1-baseline` *(historical M3)* | `e166d6e` | **KEEP** | PASS (`0` ce) | PASS (`57` thms) | `16.89 ms` | `0` | `0.897×` *(1-shot 2M)* | `3.39 ns` *(synth)* | **`0 B`** | `43.85×` *(570/13)* | `13` | `TS -> LIVE` |
| **2** | `m3-iter-2-reproducibility` *(historical M3)* | `e166d6e` | **KEEP** | PASS (`0` ce) | PASS (`57` thms) | `15.54 ms` | `0` | `0.909×` *(1-shot 2M)* | `3.36 ns` *(synth)* | **`0 B`** | `43.85×` *(570/13)* | `13` | `TS -> LIVE` |
| **3** | `m3-iter-3-release-confirm` *(historical M3)* | `e166d6e` | **KEEP** | PASS (`0` ce) | PASS (`57` thms) | `16.60 ms` | `0` | `0.918×` *(1-shot 2M)* | `3.28 ns` *(synth)* | **`0 B`** | `43.85×` *(570/13)* | `13` | `TS -> LIVE` |
| **4** | **`gate3-m4-parity`** *(M4 Wave 4.5)* | **`77f3640`** | **KEEP** | **PASS (`0` ce)** | **PASS (`71` thms)** | **`21.18 ms`** *(49 edges)* | **`0`** | **`1.015×`** *(100k×150)* | **`1.29 ns`** *(real .qme)* | **`0 B`** *(L0+L1+L2)* | **`29.38×`** *(382/13)* | **`51`** | **`TS -> LIVE`** |

> **Provenance Note (`e166d6e` vs. `77f3640`):**
> `bench/results.jsonl` is strictly append-only; rows **#1–#3** (`e166d6e`) are preserved verbatim as historical M3 receipts and are **not** rewritten. Adversarial audits in Waves 2–4 (`ADR-024`, `ADR-025`, `ADR-026`) identified four measurement weaknesses in M3 Gate 3 and replaced all four in row **#4** (`77f3640`, `gate3-m4-parity`):
> 1. **Honest L0 LOC (`570 -> 382`, `43.85× -> 29.38×`):** Demo/test drivers were moved outside `L0 END` so only real ring-buffer implementation lines count toward L0.
> 2. **Real Compiled User Effect Handlers (`3.28 ns` synthetic -> `1.28–1.29 ns` real `.qme`):** Deleted the hardcoded Rust closure microbench (`ONESHOT_YIELD_HANDLER_BENCH_RS`) and benchmarked real compiled user-defined stateful handlers from `examples/effect_handler_bench.qme` (both direct `1.29–1.31 ns` and cross-function cap-passed `1.28 ns`).
> 3. **Steady-State Runtime & Cross-Module Salsa:** Replaced noisy ~7 ms single-shot sieve timing with steady-state `sieve_inplace(100_000)×150` (`0.968×–1.015×`) and wired `49` real cross-module `// use` dependency edges in Step 2 (`18.65–21.18 ms`, `0` spurious reloads).
> 4. **Non-DCE Live L0+L1+L2 Erasure:** Removed L0 amputation so L0+L1+L2 stay live past `-C lto=fat` (`erased=25`, `0 B` diff, `51` SMT discharges).

---

## 3. Extended M4 Wave 4.5 Benchmark Coverage

Beyond the frozen Gate 3 thresholds, M4 Waves 1–4.5 added four empirical systems benchmark suites:

| Suite | Workloads | Key Verified M4 Wave 4.5 Metrics |
|---|---|---|
| **Compute & Crypto (`-O3` ABBA)** | `clbg_nbody`, `clbg_fannkuch`, `clbg_spectral_norm`, `fe25519_mul` (vs `curve25519-dalek`), `pdqsort_inplace_slices`, `clbg_binary_trees_arena` | **`0.933×–1.038×`** vs. hand-written Rust (`0.933×` nbody, `0.934×` fannkuch, `0.970×` spectral_norm, `0.978×` fe25519_mul); exact bit/checksum parity |
| **Blood-Class Real File-I/O Apps (`-O3`)** | `examples/blood_json_parser.qme`, `examples/blood_bgrep.qme` | `blood_json_parser`: **`0.951×–1.073×`** Rust; `blood_bgrep`: **`0.943×–0.999×`** Rust; `0 B` Grade-0 erasure diff |
| **Direct Cranelift x86-64 ELF (`--backend cranelift`)** | 6 real `.qme` benchmarks + `R5-1`/`R5-2` stress tests (`--opt-level none\|speed\|speed_and_size`) | **`30.8–56.5 ms`** compile+link (**`4.2×–10.8×` faster** than `rustc`), **`13.2 KB`** binary vs. **`4.53 MB`** Rust debug, **`0 B`** Grade-0 `.o` SHA-256 diff, `0` leaks (`QME_CHECK_LEAKS=1`), `< 512 KB` peak on 500-iter array reassignment, clean `exit(101)` on OOB/alloc-overflow/`i64::MIN / -1` |
| **1M LOC Cross-Module Salsa (`qme-salsa`)** | `500` modules × `2,000` LOC = **`1,000,000` LOC** (`100,000` fns), 2-tier signature/body cutoff | **`17.42–17.53 ms`** leaf/mid body edit with **`0`** downstream invalidations; `19.02 ms` mid-chain signature break touching only `2` modules (`0.162 ms` warm no-op) |
| **WebAssembly (`wasm32-unknown-unknown`)** | `qme-harness wasm-bench` (`-C opt-level=z -C lto=fat -C panic=abort -C strip=symbols`) | `combined_6_workloads`: **`16,646 B`** gzip-9 (**`1.008×`** Rust `16,513 B`), `43,108 B` raw (`1.040×`); **`0 B`** raw/gzip Grade-0 diff + identical SHA-256 on live L0+L1+L2 `async_channel_l3` (`27,500 B == 27,500 B`) and `fe25519_mul` (`23,988 B == 23,988 B`) |

---

## 4. Verbatim Wave 5.5 Three-Gate & Wasm Receipts

Captured from the independent 10/10 Wave 5.5 verification audit (post-Roast #6 closure, `ADR-027`):

### Workspace & Governance Hygiene
- `cargo clippy --workspace --all-targets -- -D warnings` + `cargo clippy -p qme-web --target wasm32-unknown-unknown -- -D warnings`: **PASS** (`0` errors, `0` warnings across all 7 crates)
- `cargo test --workspace`: **PASS** (`292 passed; 0 failed; 0 ignored` across all 7 crates, including 2 compile-fail doc-tests)
- `cargo run -p qme-harness -- suite`: **PASS** (`76/76 passed, 0 failed` — `39/39` adversarial `01..39` + `37/37` runnable examples)
- `cargo run -p qme-harness -- check-governance`: **PASS** (`8/8 governance checks passed`)
- `sha256sum -c specs/SHA256SUMS`: **PASS** (`7/7 OK`)

### Gate 1 — Pure-Rust Soundness Property Fuzzing (`qme-harness gate1`)
- **Result:** `GATE 1: PASS — 0 counterexamples | 29 unit + 25 property tests + 76/76 adversarial .qme suite (8.23s / 90s cap)` across all 7 frozen required properties (`progress`, `preservation`, `qtt_zero_non_promotability`, `mode_integrity_unique_once_local`, `control_flow_linearity_multishot_abortive`, `cbpv_fire_triangle_safety`, `grade0_obs0_erasure_equivalence`).

### Gate 2 — Lean 4 `v4.37.0` + Comparator + Pinned `doppio` (`qme-harness gate2`)
```text
[Step 1/8] Policy Loaded      : Lean `leanprover/lean4:v4.37.0` | allowed_axioms=["propext", "Quot.sound", "Classical.choice"] | max_sorry=0
[Step 2/8] Frozen Integrity   : PASS (7 file(s) verified against specs/SHA256SUMS)
[Step 3/8] Process Isolation  : PASS (/proc/self/status TracerPid: 0)
[Step 4/8] Doppio SHA-256     : PASS (`$HOME/.cache/core-qme/bin/doppio` sha256=ad803a392c206e5ace44983dac0fac5e2b6b59371b280e47b41e69c58fa17bfa)
[Step 5/8] Banned Token Scan  : PASS (11 `.lean` file(s) scanned, 0 banned tokens, toolchain `leanprover/lean4:v4.37.0`)
[Step 6/8] Lake Build         : PASS (0 warnings)
[Step 7/8] Axiom Closure Audit: PASS (71 theorem(s) verified within ["propext", "Quot.sound", "Classical.choice"])
[Step 8/8] Export & Kernel    : Exported CoreQME.ndjson (27,794,092 bytes, 0 bytes stderr)
  -> con-ron --compare matched frozen benchmarks/frozen/challenge.ndjson (35/35 challenge axioms justified, 3,595 decls)
  -> pinned doppio: verdict 0 (2.12s)
GATE 2: PASS — 11 Lean file(s), 71 audited theorem(s), 0 banned tokens, independent kernel verified
```

### Gate 3 — Systems Runtime, Cross-Module Salsa, & Honest Semantic Zoom (`qme-harness --release gate3`)
```text
[Step 1/4] Frozen Integrity   : PASS (7/7 files verified against specs/SHA256SUMS)
[Step 2/4] Incremental Salsa  : 100737 LOC (51 modules, 49 cross-mod edges) | root-body-edit=16.30ms | spurious_reloads=0
[Step 3/4] Systems & Grade-0  : sieve_of_eratosthenes::sieve_inplace(100000)x150 -> qme=18.53ms vs rust=18.43ms (ratio=1.005x <= 1.05x) | 1-shot=1.19ns/resume | grade0_overhead=0B (sha256_equal=true, erased=25, L0+L1+L2 live)
[Step 4/4] Semantic Zoom      : L0=382 LOC / L3=13 LOC = 29.38x | badge_coverage=100% | L0<=L1=TS | composite=LIVE | smt_discharged=51 | WET=true | no_TI_launder=true
GATE 3: PASS [KEEP] — incr=16.30ms (0 spurious) | runtime=1.005x | 1-shot=1.19ns | grade0=0B | zoom=29.38x (LIVE) (15.32s)
```
*(Distinct-commit `77f3640` receipt recorded in `bench/results.jsonl` row #4: `incr=21.18ms`, `runtime=1.015x`, `1-shot=1.29ns`, `grade0=0B`, `zoom=29.38x`, `smt=51`.)*

### `wasm32-unknown-unknown` Size & Grade-0 Erasure (`qme-harness --release wasm-bench` + Live Browser Proof)
```text
std combined_6_workloads (bin)     : raw=43108 B (1.040x Rust) | gzip=16646 B (1.008x Rust)
no_std combined_6_workloads (cdylib): raw=20567 B | gzip=8171 B (1.93x smaller than Rust std cdylib 15759 B; 0.978x Rust no_std cdylib 8355 B)
async_channel_l3 (L0+L1+L2, std)   : 25 erased | 27500 B == 27500 B | 0 B raw/gz diff | IDENTICAL SHA256 d7cdb3a02702e2e3
fe25519_mul (no_std, cdylib)       :  1 erased |  7210 B ==  7210 B | 0 B raw/gz diff | IDENTICAL SHA256 339ad23b832133f9
qme-web browser runner (cdylib)    : 25597 B == 25597 B | 0 B diff | WebMCP PASS | CONSOLE_ERRORS=0
```

---

## 5. Grade-0 (`Obs_0`) Visual Artifacts, Lean 4 Proofs, & Decision Log

- **4-Layer Bounded Channel Snapshot:** [async_channel_l3.html](artifacts/viz/async_channel_l3.html) (`103,753 B`, zero JS, deterministic SVG/HTML)
- **Radix-Polymorphic Curve25519 Snapshot:** [fe25519_mul.html](artifacts/viz/fe25519_mul.html) (`67,103 B`, zero JS, deterministic SVG/HTML)
- **Lean 4 Proofs (`71` Continuously Audited Theorems in [AxiomAudit.lean](proofs/AxiomAudit.lean)):**
  - Core Calculus (`35` frozen Stage B theorems): [QTT.lean](proofs/CoreQME/QTT.lean), [Modes.lean](proofs/CoreQME/Modes.lean), [Effects.lean](proofs/CoreQME/Effects.lean), [CBPV.lean](proofs/CoreQME/CBPV.lean), [Zoom.lean](proofs/CoreQME/Zoom.lean), [Metatheory.lean](proofs/CoreQME/Metatheory.lean)
  - Semantic Zoom & Channel (`36` additive M3/M4 theorems): [ChannelL0L3.lean](proofs/SemanticZoom/ChannelL0L3.lean) (ring-buffer refinement, `tail_eq` preservation, exact FIFO drain), [FairLiveness.lean](proofs/SemanticZoom/FairLiveness.lean) (distinct `RingSchedL0`/`OwnedSeqL1`/`ModalFiberL2`/`SpecL3` state machines, proof-carrying `CertifiedZoomEdge`, `LIVE` composition), [QttSplitting.lean](proofs/SemanticZoom/QttSplitting.lean) (graded context-splitting substitution & linearity)
- **Architecture Decision & Tradeoff Log:** [docs/decisions.md](docs/decisions.md) (`ADR-001` through `ADR-028`)
