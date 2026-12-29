# Core-QME Milestone M3 Walkthrough & Three-Gate Verification Report

> **Status:** Milestones **M0 -> M1 -> M2 -> M2.5 -> M3 COMPLETE**
> **Frozen Spec Integrity (`specs/SHA256SUMS`):** **7/7 OK** (zero unapproved edits to `specs/`, `benchmarks/frozen/`, `docs/research_baseline.md`, or `LICENSE`)
> **Workspace Hygiene:** 6 Pure-Rust crates (`crates/qme-{salsa,core,smt,viz,harness,hooks}`), `#![forbid(unsafe_code)]`, **0** Python/Node/TS/shell scripts, **0** clippy warnings

---

## 1. Flagship M3 Case Study: 4-Layer Colorless-Async Bounded FIFO Channel (`LIVE`)

Implemented in [async_channel_l3.qme](file:///home/antigravity/prasincs/core-qme/examples/async_channel_l3.qme) matching frozen [async_channel_l3.md](file:///home/antigravity/prasincs/core-qme/specs/async_channel_l3.md) and verified by [m3_channel_oracle.rs](file:///home/antigravity/prasincs/core-qme/crates/qme-core/tests/m3_channel_oracle.rs) (both `eval.rs` and compiled `-O3` native binary) and mechanized in Lean 4 under [ChannelL0L3.lean](file:///home/antigravity/prasincs/core-qme/proofs/SemanticZoom/ChannelL0L3.lean) & [FairLiveness.lean](file:///home/antigravity/prasincs/core-qme/proofs/SemanticZoom/FairLiveness.lean):

```mermaid
flowchart BT
  L0["L0: Ring Buffer & Perceus In-Place Reuse (570 LOC)\nunique Array, wrap-around indexing, close_rx FIFO drain"]
  L1["L1: Owned Algebraic Seq Channel (ChannelL1Spec)\nGluing witness: ring_slice(buf, head, count)"]
  L2["L2: Colorless-Async Cooperative Fibers (ChannelL2Spec)\nYield (LinearOneShot) + Cancel (AbortiveOneShot) + lexical defer"]
  L3["L3: Pure Functional Spec AsyncChannelL3 (13 LOC)\n0 <= buf.len() <= cap, strict FIFO, zero-leak close_rx -> Seq"]

  L0 -- "ChannelL0ToL1 [TS]\ncollapse unique -> pure\n(sequential_bounded: true)" --> L1
  L1 -- "ChannelL1ToL2 [LIVE]\nfair cooperative scheduler" --> L2
  L2 -- "ChannelL2ToL3 [LIVE]\ncollapse once tx/rx via lexical_defer\ncollapse Yield via context_local" --> L3
```

- **Zoom Compression Ratio:** `570 L0 LOC / 13 L3 LOC` = **`43.85×`** (frozen Gate 3 target `>= 10.0×`).
- **Badge & Anti-Laundering Certification:** `100%` explicit badge coverage (`TS`, `LIVE`, `LIVE`), `L0 <= L1` = `TS` (zero collapsed effects, `sequential_bounded = true`), lifting validly under `LIVE` to composite badge **`LIVE`** via `CoreQME.Zoom.ts_lifts_under_live` & `wrapper_elimination_theorem`.
- **Zero-Loss Linear Payload Safety (`ADR-013`):** `channel_l0_close_rx` drains every remaining buffered element in strict FIFO order (proved by `SemanticZoom.ChannelL0L3.ring_l0_close_rx_drains_exact` in Lean 4 and differentially fuzzed against Rust `VecDeque`).
- **Tier-1 SMT Discharges:** `13` linear refinement VCs inside [async_channel_l3.qme](file:///home/antigravity/prasincs/core-qme/examples/async_channel_l3.qme) discharged by `qme-smt` (`oxiz 0.3.4` behind our fail-closed Farkas/LRAT proof kernel).

---

## 2. Three-Gate Autoresearch Scorecard (3 Controlled Runs)

Logged immutably to [bench/results.jsonl](file:///home/antigravity/prasincs/core-qme/bench/results.jsonl) and summarized in [bench/scorecard.md](file:///home/antigravity/prasincs/core-qme/bench/scorecard.md):

| # | Run Label | Decision | Gate 1 | Gate 2 (57 Thms) | Incr. (`100,734` LOC) | Spurious | Runtime vs Rust (`-O3`) | 1-Shot Resume | Grade-0 Overhead | Zoom (`L0/L3`) | Badges |
|---:|---|---|---|---|---:|---:|---:|---:|---:|---:|---|
| **1** | `m3-iter-1-baseline` | **KEEP** | PASS (`0` ce) | PASS (`verdict 0`) | `16.89 ms` (`<=250`) | `0` | `0.897×` (`<=1.05×`) | `3.39 ns` (`<=15`) | **`0 B`** | `43.85×` (`>=10×`) | `TS -> LIVE` |
| **2** | `m3-iter-2-reproducibility` | **KEEP** | PASS (`0` ce) | PASS (`verdict 0`) | `15.54 ms` (`<=250`) | `0` | `0.909×` (`<=1.05×`) | `3.36 ns` (`<=15`) | **`0 B`** | `43.85×` (`>=10×`) | `TS -> LIVE` |
| **3** | `m3-iter-3-release-confirm` | **KEEP** | PASS (`0` ce) | PASS (`verdict 0`) | `16.60 ms` (`<=250`) | `0` | `0.918×` (`<=1.05×`) | `3.28 ns` (`<=15`) | **`0 B`** | `43.85×` (`>=10×`) | `TS -> LIVE` |

---

## 3. Verbatim Three-Gate Receipts (Iteration 3 — Release Confirm)

### Gate 1 — Pure-Rust Soundness Fuzzing (`qme-harness gate1`)
- **Result:** `GATE 1: PASS — 0 counterexamples` across all 7 frozen required properties (`progress`, `preservation`, `qtt_zero_non_promotability`, `mode_integrity_unique_once_local`, `control_flow_linearity_multishot_abortive`, `cbpv_fire_triangle_safety`, `grade0_obs0_erasure_equivalence`) + **57/57** `.qme` examples & adversarial soundness suite (`29` runnable + `28` must-fail).

### Gate 2 — Lean 4 `v4.37.0` + Comparator + Pinned `doppio` (`qme-harness gate2`)
```text
[Step 1/8] Policy Loaded      : Lean `leanprover/lean4:v4.37.0` | allowed_axioms=["propext", "Quot.sound", "Classical.choice"] | max_sorry=0
[Step 2/8] Frozen Integrity   : PASS (7 file(s) verified against specs/SHA256SUMS)
[Step 3/8] Process Isolation  : PASS (/proc/self/status TracerPid: 0)
[Step 4/8] Doppio SHA-256     : PASS (`/home/antigravity/.cache/core-qme/bin/doppio` sha256=ad803a392c206e5ace44983dac0fac5e2b6b59371b280e47b41e69c58fa17bfa)
[Step 5/8] Banned Token Scan  : PASS (11 `.lean` file(s) scanned, 0 banned tokens, toolchain `leanprover/lean4:v4.37.0`)
[Step 6/8] Lake Build         : PASS (24 jobs, 0 warnings)
[Step 7/8] Axiom Closure Audit: PASS (57 theorem(s) verified within ["propext", "Quot.sound", "Classical.choice"])
[Step 8/8] Export & Kernel    : Exported CoreQME.ndjson (24492346 bytes, 461825 NDJSON lines, 0 bytes stderr)
  -> con-ron --compare matched frozen benchmarks/frozen/challenge.ndjson (35/35 challenge axioms justified)
  -> pinned doppio: verdict 0
GATE 2: PASS — 11 Lean file(s), 57 audited theorem(s), 0 banned tokens, independent kernel verified
```

### Gate 3 — Systems Runtime, Incremental Salsa, & Semantic Zoom (`qme-harness gate3`)
```text
[Step 1/4] Frozen Integrity   : PASS (7/7 files verified against specs/SHA256SUMS)
[Step 2/4] Incremental Salsa  : 100734 LOC (51 modules) | single-def=16.60ms | channel-edit=4.41ms | comment-edit=13.56ms | spurious_reloads=0
[Step 3/4] Systems & Grade-0  : sieve_of_eratosthenes::sieve_inplace(2000000) -> qme=7.52ms vs rust=8.20ms (ratio=0.918x) | 1-shot=3.28ns/resume | grade0_overhead=0B (sha256_equal=true, erased=23)
[Step 4/4] Semantic Zoom      : L0=570 LOC / L3=13 LOC = 43.85x | badge_coverage=100% | L0<=L1=TS | composite=LIVE | smt_discharged=13 | WET=true | no_TI_launder=true
GATE 3: PASS [KEEP] — incr=16.60ms (0 spurious) | runtime=0.918x | 1-shot=3.28ns | grade0=0B | zoom=43.85x (LIVE) (4.28s)
```

---

## 4. Grade-0 (`Obs_0`) Pure-Rust Visual Artifacts & Proof Links

- **4-Layer Bounded Channel Snapshot:** [async_channel_l3.html](file:///home/antigravity/prasincs/core-qme/artifacts/viz/async_channel_l3.html) (`103,753 B`, zero JS, deterministic SVG/HTML)
- **Radix-Polymorphic Curve25519 Snapshot:** [fe25519_mul.html](file:///home/antigravity/prasincs/core-qme/artifacts/viz/fe25519_mul.html) (`67,103 B`, zero JS, deterministic SVG/HTML)
- **Lean 4 M3 Semantic Zoom Proofs:**
  - [ChannelL0L3.lean](file:///home/antigravity/prasincs/core-qme/proofs/SemanticZoom/ChannelL0L3.lean) (10 ring-buffer refinement & exact FIFO drain theorems)
  - [FairLiveness.lean](file:///home/antigravity/prasincs/core-qme/proofs/SemanticZoom/FairLiveness.lean) (5 fair-scheduler progress & 4-layer `LIVE` composition theorems)
  - [QttSplitting.lean](file:///home/antigravity/prasincs/core-qme/proofs/SemanticZoom/QttSplitting.lean) (7 graded context-splitting substitution & linearity theorems)
- **Decision & Tradeoff Log:** [decisions.md](file:///home/antigravity/prasincs/core-qme/docs/decisions.md) (`ADR-001` through `ADR-022`)
