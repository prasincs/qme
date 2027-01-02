# Core-QME Decision & Tradeoff Log

This version-controlled Architecture Decision Record (ADR) log tracks every major architectural decision, tradeoff, assumption, and clean backtrack path made from **M0** onward (and maintained across **M1–M3**). `docs/research_baseline.md` remains an untouched historical baseline; deviations and concrete resolutions live here.

Status legend:
- **Accepted** — Active architectural decision enforced by specs, rules, and tests.
- **Reversible** — Active default with low-to-moderate migration cost if a trigger fires.
- **Superseded** — Replaced by a newer ADR (link target ADR when superseding).

---

## ADR-001: Three Core OxCaml Mode Axes in M0–M2 (Q1)
- **Decision ID & Status:** `ADR-001` — **Accepted (Reversible)**
- **Context & Tradeoff:** `docs/research_baseline.md` lists five OxCaml mode axes (`unique`/`aliased`, `once`/`many`, `local`/`global`, plus thread-safety `uncontended`/`shared`/`corrupted`/`contended` and `portable`/`nonportable`), whereas `ORIGINAL_REQUEST.md` specifies the three sequential/region axes (`unique`/`aliased`, `once`/`many`, `local`/`global`). Limiting M0–M2 to the 3 core axes keeps the M1 Lean 4 metatheory formalization (`proofs/CoreQME/`) and M2 bidirectional elaborator tractable, eliminating Rust `'a` lifetimes and capturing past uniqueness vs. future linearity without premature shared-memory concurrency complexity. Tradeoff: multi-threaded data-race freedom across OS threads is deferred until post-M3.
- **Assumptions / Backtrack Triggers:**
  1. M3 verifies a cooperative single-domain fiber-scheduled channel (`ADR-003`) rather than multi-threaded atomic CAS lock-free concurrency.
  2. Trigger to reverse: a requirement emerges in M2/M3 to support multi-threaded parallel actors, shared-memory atomics, or OS-thread work-stealing within Core-QME.
- **Backtrack / Migration Path:**
  - Extend `Mode` product lattice in `specs/core_qme_calculus.md` (§3) and `crates/qme-core/src/modes.rs` with two orthogonal fields (`Contention::{Uncontended, Shared, Corrupted, Contended}`, `Portability::{Portable, Nonportable}`).
  - Extend Lean 4 mode product structure and mode-splitting lemmas in `proofs/CoreQME/Modes.lean` and `proofs/Lib/ModeAlgebra.lean`.
  - Add thread-boundary capture checks to `crates/qme-core/src/effects.rs` and `crates/qme-viz` Ownership Mode Graph projections.

---

## ADR-002: QTT 5-Point Semiring Interval Semantics & OxCaml Coupling (Q2)
- **Decision ID & Status:** `ADR-002` — **Accepted**
- **Context & Tradeoff:** `docs/research_baseline.md` specifies the 5-point semiring `{0, 1, Aff, Rel, ω}` without fixing exact edge-case Cayley entries (`1 + ω`, `Aff * Rel`) or how QTT grades couple with OxCaml `once`/`many`. We adopt **exact interval semantics over $\mathbb{N}$**:
  - `0 = {0}`, `1 = {1}`, `Aff = {0, 1}`, `Rel = ℕ_{≥1}`, `ω = ℕ`.
  - Consequently `1 + ω = Rel` (preserving at-least-once relevance rather than absorbing to `ω`), `Aff + Aff = ω`, `Aff * Rel = ω`, and sub-usaging `demand ≤ supply` strictly forbids promoting `0` supply to any runtime demand (`{1, Aff, Rel, ω}`).
  - **Coupling:** QTT grades track *binder usage multiplicity*; OxCaml `once`/`many` constrains *future consumption* of a handle/closure (a `once` handle binds at grade `1` for non-droppable linear resources or `Aff` for droppable one-shot values); `unique`/`aliased` tracks *past aliasing exclusivity* independently of future multiplicity.
  - Alternative considered: absorbing-top semiring where `1 + ω = ω` (simpler table, but loses relevance information when adding a guaranteed use to an unrestricted context).
- **Assumptions / Backtrack Triggers:**
  1. Preserving `Rel` under `1 + ω = Rel` does not create unacceptable constraint-solving friction in M2 bidirectional elaboration.
  2. Trigger to reverse: M1 Lean 4 semiring proofs or M2 type-inference benchmarks show frequent unintuitive `Rel` vs. `ω` unification failures or >15% elaboration overhead.
- **Backtrack / Migration Path:**
  - Update the Cayley tables in `specs/core_qme_calculus.md` (§2) prior to Stage A freeze (or via formal spec revision), adjust `Grade::add` / `Grade::mul` in `crates/qme-core/src/qtt.rs`, and update the corresponding `Semiring` instance in `proofs/CoreQME/Qtt.lean`.

---

## ADR-003: Cooperative Fiber-Scheduled Colorless-Async Bounded Channel for M3 (Q3)
- **Decision ID & Status:** `ADR-003` — **Accepted (Reversible)**
- **Context & Tradeoff:** `docs/research_baseline.md` describes M3 as both a "lock-free bounded channel" and a deterministic cooperative `Yield`/`Recv`/`Send` ITree protocol over a `unique` ring buffer with `once` `Sender`/`Receiver` handles and a Lion-style fair-scheduler ghost log. We select the **cooperative fiber-scheduled colorless-async bounded channel** for M3, paired with a mandatory **`L0 ⊑ L1` badge `≥ TS`** so the composite chain `L0 ⊑ L1 ⊑ L2 ⊑ L3` validly earns `LIVE` under the badge meet law (`TI < TS < LIVE`). Alternative considered: multi-threaded atomic CAS lock-free channel, which requires a weak-memory axiomatic model (C11/Acquire-Release) and thread-safety mode axes (`ADR-001`), risking M3 stall without adding signal to Verified Semantic Zoom's effect/mode-collapse thesis.
- **Assumptions / Backtrack Triggers:**
  1. Single-domain cooperative fiber concurrency faithfully exercises colorless async, `unique` Perceus ring-buffer reuse, `once` handle cancellation safety, Blaze context-local scheduler collapse, and Lion fair-scheduler `LIVE` proofs.
  2. Trigger to reverse: stakeholders require hardware multi-core lock-free verification in M3 rather than post-M3.
- **Backtrack / Migration Path:**
  - Trigger `ADR-001` migration first to add contention/portability axes.
  - Add an atomic memory-model layer in `proofs/SemanticZoom/MemoryModel.lean` and swap `L1`/`L0` channel implementations in `examples/async_channel/` while keeping `specs/async_channel_l3.md` (`L3` pure FIFO `Seq<T>`) unchanged—leveraging Semantic Zoom's vertical factorization.

---

## ADR-004: Official `elan` + Lean 4 `v4.37.0` with Cached Commit-Pinned `doppio` & `TracerPid == 0` Check (Q4)
- **Decision ID & Status:** `ADR-004` — **Accepted (Reversible)**
- **Context & Tradeoff:** `leanprover/doppio` has no GitHub Releases/Tags; its proved x86-64 Linux ELF binary (`checker/bin/doppio`, 4.99 MB) is committed at `519cff12133ef034313107a7b46c8822be52f905` with `Doppio.sound` SHA-256 `ad803a392c206e5ace44983dac0fac5e2b6b59371b280e47b41e69c58fa17bfa` and `lean-toolchain = leanprover/lean4:v4.37.0`. We pin official `elan` + `leanprover/lean4:v4.37.0` as the primary authoring toolchain (with optional `vjeux/slean` `v4.37.0-slean.1.28.0` drop-in backend), store the commit-pinned `doppio` binary in a gitignored cache (`~/.cache/core-qme/bin/doppio` or `.tools/doppio`) verified by SHA-256 at every Gate 2 startup, and check `/proc/self/status` `TracerPid == 0` (handling absent Yama `/proc/sys/kernel/yama/ptrace_scope` cleanly on devbox kernels). Alternative considered: committing the 5 MB ELF binary into git (bloats repo history) or defaulting strictly to `slean` before empirically confirming `.ndjson` export parity with `doppio`.
- **Assumptions / Backtrack Triggers:**
  1. `leanexport` from `leanprover/lean4:v4.37.0` matches `doppio` commit `519cff12...` with zero format drift.
  2. Trigger to reverse: `leanprover/doppio` advances to a newer Lean release (`v4.38+`), adds Arm64 support, or `vjeux/slean` proves 100% `leanexport` parity and 2× faster builds in M1 benchmarks.
- **Backtrack / Migration Path:**
  - Update `[lean]` and `[doppio]` (`commit`, `sha256`) in `specs/axiom_whitelist.toml` and `proofs/lean-toolchain` via a single approved plan artifact.
  - Flip default backend flag in `crates/qme-harness/src/gate2.rs` between `elan` and `slean`; `con-ron`/`con-leche` fallback routing remains unchanged.

---

## ADR-005: Two-Stage Spec Freeze Across M0 → M1 (Q5)
- **Decision ID & Status:** `ADR-005` — **Accepted**
- **Context & Tradeoff:** Gate 2 requires a frozen `benchmarks/frozen/challenge.ndjson` exported by Lean 4's `leanexport` so `lake comparator --paranoid` / `con-ron --compare` can detect statement swaps. However, `challenge.ndjson` cannot be validly generated until Lean 4 is installed and Core-QME's Lean AST definitions exist in M1. We therefore split freezing into two auditable checkpoints:
  - **Stage A (post-M0 human review & `/grill-me`):** Freeze `specs/` (`core_qme_calculus.md`, `semantic_zoom_contract.md`, `axiom_whitelist.toml`, `async_channel_l3.md`) and `benchmarks/frozen/benchmark_targets.toml` by generating `specs/SHA256SUMS`.
  - **Stage B (start of M1, before `@metatheory-prover` proves theorems):** Human-review and freeze `benchmarks/frozen/metatheory_challenges.lean` + deterministically exported `benchmarks/frozen/challenge.ndjson`, extending `specs/SHA256SUMS`.
  - Alternative considered: fabricating a dummy placeholder `challenge.ndjson` in M0 (violates anti-cheat integrity and would immediately require thawing in M1).
- **Assumptions / Backtrack Triggers:**
  1. `qme-hooks` supports pre-freeze draft editing when `specs/SHA256SUMS` is absent (while still allowing `QME_ENFORCE_FROZEN=1` to exercise frozen denial in M0 tests/demos) and locks `specs/` + `benchmarks/frozen/` immediately once `specs/SHA256SUMS` is generated.
  2. Trigger to reverse: Lean 4 toolchain is preinstalled before M0 completes and the team wants a single-stage freeze.
- **Backtrack / Migration Path:**
  - Generate `benchmarks/frozen/metatheory_challenges.lean` + `challenge.ndjson` and regenerate `specs/SHA256SUMS` in one step; `crates/qme-hooks` and `crates/qme-harness` require zero code changes.

---

## ADR-006: Pure-Rust Workspace Overrides, Canonical `.agents/` Paths, Fail-Closed Hooks Wrapper, & `model_decision` Audit Rule (Q6)
- **Decision ID & Status:** `ADR-006` — **Accepted**
- **Context & Tradeoff:** `docs/research_baseline.md` references Python/bash hook scripts, a Python SDK benchmark runner, React/ESModule `viz/`, root `/hooks.json` and `/mcp_config.json`, and `trigger: manual` for `release-audit.md`. We keep `docs/research_baseline.md` untouched as the immutable baseline and apply four authoritative overrides:
  1. **Pure-Rust 6-crate workspace** (`crates/qme-{salsa,core,smt,viz,harness,hooks}`) with zero Python/Node/TS/React/bash scripts.
  2. **Canonical Antigravity paths:** `.agents/hooks.json` and `.agents/mcp_config.json` (required by Antigravity discovery; relative hook commands execute with CWD = `.agents/`).
  3. **Fail-closed `PreToolUse` binary wrapper:** Because Antigravity workspace hooks fail open on missing binary/non-zero exit, `.agents/hooks.json` wraps `../target/release/qme-hooks pre-tool-use || printf '{"decision":"deny",...}'` and matches both active and legacy edit tool names plus `run_command`.
  4. **`trigger: model_decision` for `release-audit.md`:** Antigravity CLI ignores `trigger: manual`; `model_decision` works identically across Desktop App, IDE, and CLI. `.agents/teamwork/` is gitignored while `.agents/{rules,skills,agents,hooks.json,mcp_config.json}` are committed.
- **Assumptions / Backtrack Triggers:**
  1. `cargo build -p qme-hooks --release` is fast (<10s) and produces a self-contained static/dynamic binary usable in offline sandboxes.
  2. Trigger to reverse: Antigravity changes workspace hook discovery paths, natively supports fail-closed workspace `PreToolUse` policies, or adds CLI support for `trigger: manual`.
- **Backtrack / Migration Path:**
  - Update `.agents/hooks.json`, `.agents/mcp_config.json`, `.agents/rules/release-audit.md`, and `AGENTS.md`; update validation expectations in `crates/qme-harness/src/governance.rs`.

---

## ADR-007: `qme-smt` Library-Level `oxiz 0.3.4` + Fail-Closed Independent Rust Proof-Checker Kernel (Q7a)
- **Decision ID & Status:** `ADR-007` — **Accepted (Reversible)**
- **Context & Tradeoff:** `ORIGINAL_REQUEST.md` mandates pure-Rust Tier-1 SMT via `oxiz` + small Rust proof-checker kernel (replacing Z3 C++ FFI). Live verification of `oxiz 0.3.4` revealed that SMT-LIB2 `(get-proof)` still errors and open soundness bugs (`#P2b-31`, `#P2b-81`) exist, while library-level `oxiz-sat` (online LRAT) and `oxiz-proof` (DRAT/LRAT/Alethe) are available. We therefore isolate `oxiz 0.3.4` strictly behind a **fail-closed Rust proof-checker kernel** (`crates/qme-smt/src/kernel.rs`): `ProofCert` has private fields constructible ONLY by `kernel::verify_certificate`; any unverified or malformed `oxiz` `Unsat` is downgraded to `SmtVerdict::Unknown(SmtTelemetry)`. Tradeoff: slightly narrower Tier-1 auto-discharge coverage in M2 until Alethe/EUF+LIA certificate coverage matures, in exchange for an airtight TCB.
- **Assumptions / Backtrack Triggers:**
  1. LRAT + Alethe covers M2/M3 refinement obligations (bounds checks, Event-B gluing arithmetic) with explicit witnesses reducing quantifier load.
  2. Trigger to reverse: `oxiz` (>0.3.4) resolves `(get-proof)` and soundness bugs, OR `oxiz`'s theory proof export proves insufficient for M3 LIA/EUF obligations requiring either Lean `omega`/`grind` delegation or an optional external Alethe-producing solver (e.g., `cvc5` behind a non-default feature flag, still verified by the same Rust kernel).
- **Backtrack / Migration Path:**
  - Keep `crates/qme-smt/src/kernel.rs` (`ProofCert` trust boundary) completely unchanged.
  - Swap or extend only the untrusted solver backend adapter behind the `RefinementSolver` trait in `crates/qme-smt/src/solver.rs`.

---

## ADR-008: `qme-viz` Split Between Pure-Rust Headless Graph/SVG/HTML Exporter and `eframe`/`egui_graphs` UI Shell (Q7b)
- **Decision ID & Status:** `ADR-008` — **Accepted (Reversible)**
- **Context & Tradeoff:** `egui_graphs 0.33.0` (`egui ^0.38`, `eframe ^0.38`, `petgraph ^0.8`) is marked upstream as *"not in active development. Feel free to fork it"*, `egui` renders GPU triangles rather than SVG DOM (needed for `artifacts/viz/*.svg` and `artifacts/viz/channel_zoom.html` in `walkthrough.md`), and headless Linux CI/devboxes lack native OpenGL/Wayland/xkbcommon headers (`libxkbcommon-dev`, `libgl-dev`, `libwayland-dev`). Splitting `crates/qme-viz` into (a) a zero-GUI-dependency **pure-Rust headless graph layout + deterministic SVG/HTML snapshot exporter** (usable immediately in M0 and headless CI) and (b) a feature-gated `eframe`/`egui_graphs` dual native+WASM interactive shell (M2) unblocks M0 demos and CI snapshot testing with zero host apt installs.
- **Assumptions / Backtrack Triggers:**
  1. Headless SVG/HTML exports cover CI verification, M0 demos, and `walkthrough.md` audit artifacts, while `egui 0.38.1` + `egui_graphs 0.33.0` covers M2 interactive desktop/WASM inspection.
  2. Trigger to reverse: `egui` advances past `0.38` breaking `egui_graphs 0.33.0` compatibility, or richer graph layout physics are needed.
- **Backtrack / Migration Path:**
  - Keep the headless `VizGraph`, `TextEdit`, and SVG/HTML exporter API in `crates/qme-viz/src/lib.rs` stable.
  - Either vendor/fork `egui_graphs` into `crates/qme-viz/src/graph_widget/` or replace the optional UI shell crate while preserving identical `InfoTree` inputs and `TextEdit` outputs.

---

## ADR-009: Self-Contained Lightweight Lean 4 Semantic Zoom Kernel with Transitive Vertical Composition
- **Decision ID & Status:** `ADR-009` — **Accepted**
- **Context & Tradeoff:** Core-QME's Semantic Zoom synthesizes CertiKOS CAL/CCAL, CCR 2.0, DimSum, ITrees, Event-B, Blaze (POPL 2026), and Simuliris/Lion—most of which exist in literature as Rocq/Iris libraries. Because Gate 2 commits strictly to **Lean 4 + `leanprover/doppio`**, we implement a **self-contained lightweight Lean 4 refinement kernel** in `proofs/SemanticZoom/` rather than adding a dual Rocq/Iris toolchain. Critically, Blaze (POPL 2026) notes that raw step-indexed relational effect theories are **non-transitive**; therefore `specs/semantic_zoom_contract.md` and `proofs/SemanticZoom/` compose vertical zoom chains ($L_0 \sqsubseteq L_1 \sqsubseteq L_2 \sqsubseteq L_3$) via **transitive closed/ITree/CCR behavioral refinement**, invoking Blaze-style context-local handler exclusion lemmas strictly per individual zoom edge.
- **Assumptions / Backtrack Triggers:**
  1. A lightweight coinductive/inductive trace/ITree + CCR wrapper + Lion ghost-log encoding in Lean 4 suffices for Core-QME's metatheory and M3 bounded channel without pulling Mathlib or Iris.
  2. Trigger to reverse: higher-order impredicative state or fine-grained relaxed-memory concurrency requires full step-indexed Iris invariants beyond a lightweight Lean 4 kernel.
- **Backtrack / Migration Path:**
  - Preserve the high-level zoom contract in `specs/semantic_zoom_contract.md` (badges `TI`/`TS`/`LIVE`, Event-B witnesses, Asymmetric Mode Collapse, WET).
  - Swap internal proof modules under `proofs/SemanticZoom/` (e.g., adopting a Lean Iris port such as `lean-iris` when mature) while keeping `benchmarks/frozen/challenge.ndjson` theorem signatures stable.

---

## ADR-010: `rmcp 3.17.1` with `default-features = false` (Mitigating `RUSTSEC-2026-0543`)
- **Decision ID & Status:** `ADR-010` — **Accepted (Reversible)**
- **Context & Tradeoff:** Survey verification identified that `rmcp`'s default feature set pulls in `chrono`, which is affected by security advisory `RUSTSEC-2026-0543`. When wiring the MCP server in `crates/qme-harness` (M2), we configure `rmcp = { version = "3.17.1", default-features = false, features = ["base64", "macros", "server", "transport-io"] }`. Tradeoff: timestamp formatting in `qme-harness` uses `std::time` or a patched non-vulnerable time crate instead of `rmcp`'s re-exported `chrono`.
- **Assumptions / Backtrack Triggers:**
  1. Disabling default features preserves full MCP stdio server and Streamable HTTP capability needed by `.agents/mcp_config.json`.
  2. Trigger to reverse: `rmcp` upgrades past the `RUSTSEC-2026-0543`-affected `chrono` release (verified via `cargo audit`).
- **Backtrack / Migration Path:**
  - Update the `rmcp` dependency line in root `Cargo.toml` / `crates/qme-harness/Cargo.toml`; no public MCP tool schemas or `.agents/mcp_config.json` entries change.

---

## ADR-011: M0.5 Standalone `.qme` Language Combining Rust-Like `Exec` with Explicit Sub-DSLs & First-Class `Prop_0` ASTs
- **Decision ID & Status:** `ADR-011` — **Accepted (Reversible)**
- **Context & Tradeoff:** Before freezing Stage A `specs/`, `/grill-me` surfaced that abstract Rust algebra demos alone do not test surface ergonomics or concrete `.qme` counterexamples. We considered (a) minimal S-expression syntax (rejected by user as unreadable), (b) embedded Rust proc-macros inside `.rs` files (constrained by `rustc`'s borrow checker), and (c) a **standalone `.qme` language** combining clean Rust-like `Exec` code (with `omega (aliased, many, global)` inferred defaults, bounded `for x in a..b` / `a..=b` loops, and auto-inferred monotone `while` termination) with explicitly delimited sub-language DSL blocks (`effect`, `spec`, `proof { decreases ...; assert ...; }`, `obs { ... }`, `zoom ... { ... }`). Crucially, `invariant`, `ensures`, `proof { decreases ...; }`, and `witness` clauses parse as **first-class `Prop_0` AST expressions** rather than opaque string literals or dangling Dafny-style `while ... decreases` headers so syntax, scope, CBPV Fire Triangle (`T-DependentIndex-Pure`), and `Obs_0` isolation are genuinely typechecked.
- **Assumptions / Backtrack Triggers:**
  1. A zero-dependency recursive-descent `.qme` parser in `crates/qme-core/src/lang/` scales directly into M2's full bidirectional elaborator with minimal throwaway code.
  2. Trigger to reverse: users want direct interop inside existing Cargo crates via Rust proc-macros (`qme!`, `spec!`, `zoom!`) or prefer an ML/Lean indentation grammar.
- **Backtrack / Migration Path:**
  - Keep the core AST (`crates/qme-core/src/lang/ast.rs`) and checker (`crates/qme-core/src/lang/checker.rs`) decoupled from concrete token syntax in `lexer.rs`/`parser.rs`.
  - Swap only `lexer.rs`/`parser.rs` (or add a thin proc-macro frontend crate) without changing `qme-core` algebra, `qme-viz`, or `specs/`.

---

## ADR-012: Two-Tier Zoom — Inferred `Obs_0` Debug Zoom vs. Opt-In `Prop_0` Verified Semantic Zoom
- **Decision ID & Status:** `ADR-012` — **Accepted**
- **Context & Tradeoff:** Requiring manual `zoom` blocks on ordinary functions creates unnecessary proof ceremony, obscuring day-1 utility. Because every `.qme` function already exposes static QTT grades, 3-axis modes, `region` scopes, `perform` effects, per-binding `defer` handlers, and `decreases` measures, we split Zoom into two cleanly stratified tiers:
  1. **Tier 1 — Inferred Debug Zoom (`Obs_0`, zero boilerplate):** Automatically projects *any* checked `.qme` function into 3 comprehension views (Full Impl → Ownership/Effect Skeleton → Caller Summary) tagged honestly as **`AUTO [TI | TS]`**. Strictly observational (`Obs_0`): never enters `Prop_0` or claims `VERIFIED`.
  2. **Tier 2 — Opt-In Verified Semantic Zoom (`Prop_0`):** Explicit `zoom L_low <=[BADGE] L_high { invariant ...; witness ...; }` blocks reserved for high-leverage primitives (channels, locks, allocators), upgraded to **`VERIFIED [TI | TS | LIVE]`** via Lean 4 / Doppio.
- **Assumptions / Backtrack Triggers:**
  1. Keeping `AUTO` debug zoom in `Obs_0` provides immediate debugging/comprehension value on every `.qme` program without weakening `specs/semantic_zoom_contract.md`.
  2. Trigger to reverse: users confuse `AUTO [TS]` heuristic badges with machine-checked `VERIFIED [TS]` proofs in UI snapshots.
- **Backtrack / Migration Path:**
  - Adjust badge labeling/styling in `crates/qme-core/src/lang/debug_zoom.rs` and `crates/qme-viz/src/html.rs` (e.g., separate visual palette or hide `AUTO` badges behind `--debug-zoom`).

---

## ADR-013: Six Pre-Freeze `/grill-me` Soundness Hardening Patches
- **Decision ID & Status:** `ADR-013` — **Accepted**
- **Context & Tradeoff:** Adversarial `/grill-me` review of unfrozen draft `specs/` and M0 `crates/qme-core` / `qme-hooks` surfaced 6 concrete soundness holes, all patched prior to Stage A spec freeze:
  1. **`many` closure QTT coupling:** Non-zero captures in `many` closures must have grade `omega` (symmetric with `Multishot`), rejecting `1`/`Aff`/`Rel`.
  2. **Thunk / `Obs_0` isolation in `Prop_0`:** Effectful `thunk(M)` ($\zeta \neq \emptyset$) and any nested `Obs_0` subterm are banned from `T-DependentIndex-Pure` and `T-DefEq-Pure`.
  3. **Per-binding `defer` + cleanup purity:** Removed coarse scope-wide `scope_has_lexical_defer` flag; every live `once`/linear binding needs its own lexical `defer`, and cleanup bodies may only use pure ($\emptyset$) or `LinearOneShot` effects.
  4. **Linear `once` channel payload safety:** `AsyncChannelL3::close_rx` returns drained `Seq<T>` instead of `()`, preventing silent drop of `once` payloads (e.g., `once Fd`).
  5. **Strict lower-prefix `ts_lifts_under_live`:** Lifting `TS` under `LIVE` requires zero `TI` edges, all `TS` edges strictly *below* all `LIVE` edges, `sequential_bounded_steps == true`, and zero collapsed/hidden effects on lifted `TS` edges.
  6. **Lean 4 / Doppio bypass hardening:** Expanded `banned_lean_tokens` in `specs/axiom_whitelist.toml` and `qme-hooks` to reject `sorryAx`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `@[implemented_by`, `@[extern`, and Lean `unsafe`, plus mandatory `challenge.ndjson` SHA-256 & non-empty export checks in Gate 2.
- **Assumptions / Backtrack Triggers:**
  1. Slight tightening (e.g., rejecting `Rel` captures in `many` closures and returning `Seq<T>` from `close_rx`) preserves airtight soundness for M1 mechanization with minimal ergonomic cost.
  2. Trigger to reverse: M3 ergonomic case studies need a convenience `close_rx_discard` helper for `Aff`/`many` payloads or `Rel`-callable closures.
- **Backtrack / Migration Path:**
  - Add an opt-in `close_rx_discard` wrapper constrained by `T : Aff` on top of `close_rx -> Seq<T>` without weakening the core linear contract; refine `modes.rs` closure capture rules only alongside a matching Lean 4 soundness proof in `proofs/CoreQME/Modes.lean`.

---

## ADR-014: Hybrid Vertical Semantic Zoom Layers + Horizontal Verified Rewrites (Deferred to M2/M3)
- **Decision ID & Status:** `ADR-014` — **Accepted (Deferred to M2/M3)**
- **Context & Tradeoff:** Prototyping `examples/sieve_of_eratosthenes.qme` showed that **vertical Semantic Zoom (`zoom`)** excels across genuine abstraction boundaries (dropping `unique` ownership, discharging `once` handles, collapsing private `Yield`/`Cancel` handlers into a pure FIFO spec with a `LIVE` badge), whereas repeating full implementations for intra-layer loop/layout optimizations (basic sieve → odd-only → bit-packed `u64` → cache-segmented) produces noisy code duplication. Adopting a 2D model — **Vertical `zoom` layers** for mode/effect/liveness abstractions + **Horizontal Halide/Exo-style `optimize` schedules** composed of pre-verified `TS` semantics-preserving rewrites (`proofs/Rewrites/` + `qme-smt` side-conditions) — lets algorithms be written *once* and inherit vertical `zoom` correctness automatically via badge transitivity. We defer implementing the `optimize` rewrite DSL to M2/M3 so M1 stays laser-focused on mechanizing the core calculus and vertical zoom soundness proofs first.
- **Assumptions / Backtrack Triggers:**
  1. Every horizontal rewrite proves a `TS` observational equivalence (`impl_{i+1} <=[TS] impl_i`) with zero collapsed effects, so it composes seamlessly under `zoom` without altering `specs/semantic_zoom_contract.md`.
  2. Trigger to reverse: horizontal schedule syntax proves too rigid for non-local algorithmic restructurings (e.g., switching from array sieve to segmented wheel with auxiliary prime tables), in which case explicit `zoom` edges remain the universal escape hatch.
- **Backtrack / Migration Path:**
  - Keep `optimize` strictly as an additive elaboration layer compiling down to standard `VerifiedZoomEdge` (`TS`) certificates; removing or modifying `optimize` never invalidates `qme-core` or `proofs/SemanticZoom/`.

---

## ADR-015: Minimal v0 Grade-0 Visualization Design (Iterate Empirically With More Programs)
- **Decision ID & Status:** `ADR-015` — **Accepted (Active for M0.5–M1)**
- **Context & Tradeoff:** Over-designing interactive graph editors, 2D rewrite sliders, or `egui`/`egui_graphs` chrome with only 3 example programs risks building speculative UI that misses real developer comprehension bottlenecks. For v0 (M0.5 through M1), we freeze `crates/qme-viz` at a **minimal, headless Pure-Rust design** strictly inside `Obs_0` (erased to `()`, deterministic SVG/HTML):
  1. **Text-first CLI (`--zoom`) + single-file HTML/SVG snapshot (`--viz-html`)** — zero GUI runtime or WASM bundle overhead until M2.
  2. **Three fixed views only:** (a) **Inferred Debug Zoom card** (`L0`/`L1`/`L2`, honest `AUTO [TS|TI]` badge), (b) **Ownership Mode & Lexical Effect Graph** (highlighting `unique`/`once`/`local` handles, `region`/`defer` scopes, and `F°_eff` handlers), and (c) **Verified Semantic Zoom Lattice** (rendered only when explicit `zoom` edges exist).
  3. **Zero speculative widgets:** Defer live-probe value timelines, interactive `TextEdit` graph manipulators, and 2D horizontal/vertical rewrite explorers until we have a broader corpus (~8–10 real `.qme` programs across algorithms, concurrency, I/O, and state machines) to validate what actually clarifies bugs.
- **Assumptions / Backtrack Triggers:**
  1. Deterministic headless SVG/HTML snapshots + CLI `--zoom` give immediate visual inspection in artifacts and CI diffs while keeping `crates/qme-viz` tiny (<1,000 LoC) and fast to compile.
  2. Trigger to reverse: once we reach ~8–10 realistic `.qme` programs (or enter M2's interactive workbench phase) and observe recurring visual noise (e.g., too many trivial scalar `SHARED` nodes in the mode graph, or need for interactive click-to-zoom on multi-function call graphs), iterate on `qme-viz` based on concrete failure cases.
- **Backtrack / Migration Path:**
  - `crates/qme-viz` consumes only `qme_core::lang::CheckReport` (and later `qme-salsa` `InfoTree` snapshots), completely decoupled from the typechecker and proofs. Upgrading from static SVG/HTML to interactive `egui`/`egui_graphs` (native + WASM) in M2 requires zero changes to `qme-core`, `qme-smt`, or `proofs/`.

---

## ADR-016: Three-Tier Type Architecture — Refinement-First `Exec`, Pure `TS` `comptime`, and `Prop_0` Proof Escape Hatch
- **Decision ID & Status:** `ADR-016` — **Accepted (Target for M2 Elaborator & M2/M3 Crypto Rewrites)**
- **Context & Tradeoff:** Empirical evaluation across 9 runnable `.qme` programs plus systems-programming requirements (zero-copy wire formats, multi-level page tables, typed protocol combinators, and Fiat-Crypto-style constant-time prime-field arithmetic) showed that full runtime-dependent `Π`-type reduction (Idris/Agda) imposes severe `n + m == m + n` `transport`/`cast` overhead and hurts `< 250ms` incremental IDE latency, whereas pure refinement types alone cannot compute distinct struct/limb/register types from static parameters. We therefore adopt a **3-tier stratified architecture** fully compliant with the frozen CBPV Fire Triangle (`specs/core_qme_calculus.md` & `proofs/CoreQME/CBPV.lean`):
  1. **Tier 1 — Refinement-First `Exec` (Default):** Length-indexed containers like `Array<T, n>` desugar to refinement types `{ a: Array<T> | a.len() == n }` and arithmetic refinements `{ i: Nat | i < cap }` discharge invisibly via `qme-smt` (`oxiz` + fail-closed Rust proof kernel), eliminating manual equality-transport casts while staying strictly orthogonal to `unique`/`once`/`local` modes.
  2. **Tier 2 — Pure `TS` `comptime` Evaluation:** Pure terminating CBPV functions (effect row $\zeta = \emptyset$, zero `Obs_0`, `TS` termination) may execute at compile time (`comptime`) to compute fixed-size crypto limb counts/radices (e.g., Curve25519 5×51-bit unsaturated limbs, Montgomery constants), zero-copy packet layouts, page-table hierarchies, and effect-row transforms — replacing untyped proc-macros/`build.rs` codegen while keeping compile-time reduction decidable and Fire-Triangle-sound.
  3. **Tier 3 — Grade-0 `Prop_0` Proofs, `zoom`, & Horizontal `optimize` Schedules (`ADR-014`):** Deep inductive/algebraic correctness (e.g. prime-field equivalence $\bmod\,p$, fair-scheduler `LIVE` concurrency) lives in `Prop_0`/`zoom` verified by Lean 4 + `doppio`, while horizontal `optimize` schedules derive carry-chain, unrolled, Montgomery, and SIMD-vectorized crypto kernels from a single clean reference implementation without duplicating code or breaking constant-time invariants.
- **Assumptions / Backtrack Triggers:**
  1. Restricting type-level computation to pure `TS` `comptime` values captures ~95% of real systems and cryptographic use cases with decidable typechecking and zero runtime `transport` boilerplate.
  2. Trigger to reverse: a core M2/M3 library genuinely requires runtime-dependent `Π`-types whose return type shape varies on dynamic (non-`comptime`) runtime values without an enum/existential wrapper.
- **Backtrack / Migration Path:**
  - Because `specs/core_qme_calculus.md` and `proofs/CoreQME/CBPV.lean` already enforce general CBPV value-restriction (`Val` indices only), Tier 1 + Tier 2 `comptime` is a strict sound subset; full runtime-dependent `Π`-type reduction can be enabled additively in `qme-core` without breaking refinement-first code or frozen Gate 2 proofs.

---

## ADR-017: Radix-Polymorphic Algebraic Primitives (`carry_split`, `comptime Radix`, `batch<VL>`) for Multi-Architecture & SIMD/RVV Crypto
- **Decision ID & Status:** `ADR-017` — **Accepted (Validated in `examples/fe25519_mul.qme` + `fe25519_dalek_oracle.rs`)**
- **Context & Tradeoff:** Prototyping Curve25519 ($\mathbb{F}_{2^{255}-19}$) revealed that hardcoding scalar shifts (`>> 51`) and bitmasks (`0x7ffff_ffffffff`) in `.qme` source couples the mathematical specification to x86-64 scalar `u64`, forcing separate manual implementations for AVX2 (`10×25.5` on `u32x8` `vpmuludq`), AVX-512 IFMA (`5×51` on 52-bit `vpmadd52luq`/`huq`), BMI2/ADX & ARM64 (`4×64` saturated carry-chains with $2^{256} \equiv 38$), WASM32 (`10×25.5`), and **RISC-V RVV 1.0** (Vector-Length Agnostic `vsetvli` strip-mining with `SEW=32` widening `vwmaccu.vv` on `10×25.5` or `SEW=64` `vmul.vv`/`vmulhu.vv` on `5×51`). We therefore separate **math** from **target lowering**:
  1. **Math layer (written once, zero hardcoded shifts/masks):** Parameterize field algorithms over a pure `TS` `comptime` `Radix` width descriptor and semantic `carry_split(x, width) -> (lo, carry)` (`x == lo + carry * 2^width ∧ 0 <= lo < 2^width`), linked to `Field25519Spec` by **one** vertical `zoom` edge.
  2. **Architecture & SIMD schedule layer (`optimize` + `batch<VL>`):** Fixed-width SIMD (`batch<4>` for AVX2/IFMA) and scalable Vector-Length Agnostic SIMD (`batch<VL>` for RISC-V RVV 1.0 / ARM SVE) lower `carry_split` and lane parallelism without duplicating proofs; `qme-smt` discharges per-target lane width bounds (`< 2^64` for AVX2/RVV `SEW=32`, `< 2^52` for IFMA, `< 2^128` for `u64`).
- **Assumptions / Backtrack Triggers:**
  1. Keeping `carry_split` purely algebraic preserves portability across scalar, fixed-width SIMD, VLA RVV/SVE, and hardware carry-flag ISAs while keeping `examples/fe25519_mul.qme` 100% executable and bit-verified against `curve25519-dalek`.
  2. Trigger to reverse: a target ISA requires bespoke carry-propagation topologies (e.g., redundant signed digits or delayed-reduction Montgomery ladders) that cannot be expressed cleanly via unsigned `carry_split`, in which case signed `carry_split_signed` or an explicit `zoom` edge remains available.
- **Backtrack / Migration Path:**
  - `carry_split` is a pure builtin with a trivial 2-line algebraic spec; adding `carry_split_signed` or specialized target intrinsics in M2/M3 codegen requires zero changes to frozen `specs/` or `proofs/`.

---

## ADR-018: 10-Domain Algorithm Validation & M2 Language Surface Priorities (`enum` Invariants, `comptime` Traits, `secret` CT Qualifier)
- **Decision ID & Status:** `ADR-018` — **Accepted (Validated across 18 `.qme` programs + 3 differential oracle suites)**
- **Context & Tradeoff:** Stress-testing Core-QME across 10 major algorithm domains — prime-field crypto (`fe25519_mul.qme`), post-quantum NTT (`ntt_kyber.qme`), constant-time bitsliced AES-256 (`aes256_consttime.qme`), dense linear algebra (`gemm_tiled.qme`), dynamic programming (`edit_distance_dp.qme`), GraphBLAS sparse semirings (`graph_semiring.qme`), parallel Blelloch scan & bitonic sort (`scan_and_bitonic.qme`), SIMD bitmask JSON lexing (`simd_json_mask.qme`), adaptive 3-container Roaring Bitmaps (`roaring_bitmap.qme`), and colorless async concurrency (`bounded_channel_zoom.qme`, `async_lock.qme`, `ring_buffer_fifo.qme`, `tx_retry_defer.qme`) — proved that **no single polymorphism axis covers all systems algorithms**, validating our 3-axis model:
  1. **Axis A (`comptime` representation/layout/schedule polymorphism)** cleanly covers radix-polymorphic fields, Barrett/Montgomery NTTs, tiled exact GEMM, wavefront DP, GraphBLAS formats, Blelloch scan, and batch-width bitsliced AES — but **breaks** on algorithmic paradigm shifts (`simdjson` `clmul` vs byte DFA, bitsliced vs byte AES), IEEE-754 float non-associativity, adaptive control flow (TimSort), and runtime data-dependent representations (Roaring Bitmaps).
  2. **Axis B (Vertical `zoom` isomorphism & existential representation invariants)** cleanly bridges paradigm shifts (`simd_json_mask`, `aes256_consttime`), runtime-adaptive containers (`roaring_bitmap` `Array|Bitmap|Run`), and error-bounded FP schedules.
  3. **Axis C (Modes & Modal Lexical Effects)** covers zero-copy mutation, arena graphs, abortive `defer` cleanup, and `LIVE` async fairness.
  Empirically, authoring these 18 programs prioritized **four concrete M2 language additions** over speculative features: (a) **`struct` + tagged `enum` with per-variant refinement invariants** (eliminating flat tag-packed arrays in Roaring Bitmaps and Ring Buffers), (b) **`comptime` traits/interfaces** (`Radix`, `Semiring`, `Monoid`, `Layout`) replacing integer dispatch tags, (c) a **first-class `secret` constant-time qualifier** statically rejecting secret-dependent branches, secret-indexed memory loads, and variable-time div/mod (proven essential by AES-256 and Curve25519), and (d) ergonomic syntax sugar (`[a, b, c]` array literals, `let (a, b) = ...`, `arr[i] = v` `unique` update, and contextual grade keywords so `omega` works as an identifier).
- **Assumptions / Backtrack Triggers:**
  1. Keeping `secret` as a lightweight non-interference qualifier orthogonal to QTT grades and OxCaml modes preserves the frozen CBPV Fire Triangle (`specs/core_qme_calculus.md`) and requires zero changes to frozen Stage A / Stage B proofs.
  2. Trigger to reverse: if `secret` information-flow tracking interacts non-trivially with `Obs_0` probes or abortive effects, restrict `secret` strictly to pure `TS` functions (`zeta = empty`) until mechanized in a dedicated Lean module.
- **Backtrack / Migration Path:**
  - All four M2 features elaborate into the existing frozen Core-QME calculus (`qme-core`) without modifying `specs/SHA256SUMS` or `proofs/CoreQME/`; each can be landed independently behind Gate 1 property tests.

---

## ADR-019: Carbon Adversarial Audit — Live Crack A/B Checker Hardening, `declassify_ct`/`carry_split_signed`, & Explicit Non-Goal Boundaries
- **Decision ID & Status:** `ADR-019` — **Accepted (Live Cracks A & B Fixed; 3 Stress-Test Prototypes Verified)**
- **Context & Tradeoff:** An adversarial cross-domain audit (`carbon-breaker`) stress-tested our frozen calculus and 18 examples against 9 harder domains (ML-DSA rejection sampling, in-place `pdqsort`/Chase-Lev, `io_uring` DMA cancellation, weak-memory EBR/RCU, CDCL/E-graphs, Zstd `rANS`/`LZ77`, ZK Pippenger MSM, crash-consistent `LMDB`, and mixed-precision Krylov CG) and caught **three live cracks**:
  1. **Live Crack A (Fixed in `checker.rs` + `tx_retry_defer.qme` + `19_defer_post_consume_double_free.qme`):** Performing an `AbortiveOneShot` effect after already consuming a `defer`-protected linear binding would fire `defer` cleanup a second time; `checker.rs` now rejects `has_lexical_defer && is_consumed` on abort with `E-CFL-Violation`. Validated via `examples/io_uring_dma_cancel.qme` (`IdleBuf -> 1 once unique DmaTicket -> CompletedBuf`, `LIVE` badge).
  2. **Live Crack B (Fixed in `checker.rs` + `fe25519_mul.qme` + `20`/`21` adversarial tests):** Same-call duplicate `unique` arguments (e.g., `fe25519_mul(radix, a, a)`) are now rejected with `E-Mode-UniqueAlias`, and borrowing a parent via `region r` freezes that parent until region exit (`E-Mode-BorrowFrozen`). Validated via `examples/pdqsort_inplace_slices.qme`.
  3. **Probabilistic PQC & Signed Splits (`examples/mldsa_rej_sign.qme`):** Added `carry_split_signed(x, width)` (`ADR-017` trigger #2) and explicit `declassify_ct(val)` audit boundary + fuel-bounded `TS` retry so rejection sampling lifts cleanly under `LIVE` async channels without weakening `Z-No-Launder`.
  4. **Explicit M2–M3 Scope Boundaries:** (a) Weak-memory EBR/RCU/Chase-Lev stay isolated in `crates/qme-core/src/runtime_tcb/` (exposed safely via `region` guards); (b) relational specs (`decode(encode(x)) == x`, Live Crack C) will be modeled via an additive `RelBehavior` Lean module without altering frozen `Zoom.Behavior`; (c) verified IEEE-754 floating-point error bounds and `QF_FP` are explicitly scoped post-M3 (M2–M3 verified numerics target exact integers, finite fields, and quantized `int8 -> int32`).
- **Assumptions / Backtrack Triggers:**
  1. Enforcing `E-Mode-UniqueAlias` and `E-Mode-BorrowFrozen` in `qme-core` closes immediate aliasing holes without forcing `'a` lifetime annotations; M2 will extend this with lexical `region r split(buf, mid)` and branded/generational arena handles (`NodeId<r>`) for cyclic graphs/trees.
  2. Trigger to reverse: if a core M3 case study genuinely requires lock-free reclamation or relational `L3` specs inside verified user code, add the additive `RelBehavior` Lean module or promote the primitive via an approved `/plan`.
- **Backtrack / Migration Path:**
  - All checker tightenings, pure builtins (`carry_split_signed`, `declassify_ct`, `Array::clone`), and new adversarial tests live strictly outside frozen `specs/` and `benchmarks/frozen/`, keeping Stage A + Stage B `specs/SHA256SUMS` (`7/7`) intact.

---

## ADR-020: Milestone M2 Completion — Pure-Rust `salsa 0.29`, `oxiz 0.3.4` Proof Kernel, `rmcp`/`ACP`, M2 Core Language, & Data-Structure Benchmarks
- **Decision ID & Status:** `ADR-020` — **Accepted (M2 Independently Verified: PASS, 0 Defects, 182/182 Workspace Tests)**
- **Context & Tradeoff:** Completed all four Milestone M2 pillars strictly inside the Pure-Rust `#![forbid(unsafe_code)]` workspace without touching any frozen Stage A/Stage B files (`specs/SHA256SUMS` `7/7 OK`):
  1. **M2 Core Language (`crates/qme-core`):** Added `struct`, recursive tagged `enum` + exhaustive `match` (`examples/fbip_rbtree.qme`), first-class `secret` constant-time qualifier (`E-CT-SecretBranch`, `E-CT-SecretIndex`, `E-CT-VarTimeOp`, `examples/ct_secret_audit.qme`, `adversarial/22..24`), `[...]` array literals, `let (a, b)` destructuring, `arr[i] = v` `unique` mutation sugar, contextual `omega`, and pure `TS` `comptime` folding (`comptime.rs`).
  2. **Incremental `InfoTree` Engine (`crates/qme-salsa`):** Wired real `salsa 0.29.0` cleanly under `#![forbid(unsafe_code)]` with span-independent SHA-256 canonicalization, early-cutoff memoization, `0` spurious recomputations on comment/unrelated edits, and `2.2–6.9 ms` release single-definition re-check latency on large `.qme` modules (`< 250 ms` Gate 3 budget).
  3. **Tier-1 Proof-Checked SMT (`crates/qme-smt`):** Wired pure-Rust `oxiz-core`/`oxiz-sat`/`oxiz-solver 0.3.4` strictly behind our small trusted Rust kernel (`ProofCert` and `ArithProofCert` private fields, no `Deserialize`, independent RUP-LRAT & checked-`i128` Farkas+CG verifiers; unchecked `Unsat` fails closed to `SmtVerdict::Unknown`).
  4. **Standalone MCP/ACP & Empirical `qme-viz` v0.2 (`crates/qme-harness`, `crates/qme-viz`):** Wired `rmcp 3.17.1` (`default-features = false`, `chrono` absent per `ADR-010`) stdio MCP server (`mcp`/`mcp-serve`), official `agent-client-protocol 5.10.0` ACP stdio bridge (`acp-bridge`), and `qme-viz` trivial-`SHARED` grouping + zero-FS `wasm_api.rs` (`ADR-008`, `ADR-015`).
  5. **Empirical Rust Head-to-Head Benchmarks (`crates/qme-core/tests/tree_perf_bench.rs`):** Validated lowered layouts in `--release`: 8-ary flat B-Tree (`107 ns`, `2.31x` vs `Vec::binary_search`, `1.61x` vs `BTreeSet` at `524k` keys), Eytzinger BFS (`46.6 ns`, `2.19x` vs `BTreeSet` at `65k` keys), flat `unique` Arena Splay (`2.08x` vs `Rc<RefCell>`), Perceus FBIP `unique` RB-Tree (`3.12x` vs `Box`, `1.66x` vs `Arc::make_mut`), and Roaring Bitmaps (`2.7x–7,808x` vs `BTreeSet<u16>`).
- **Assumptions / Backtrack Triggers:**
  1. Runtime comparisons against compiled languages (`anomalyco/blood-benchmarks` `bvr41`/`clbg-kernels`/`wireguard`, Perceus `rbtree-ck`, `effect-handlers-bench`) require a native/Wasm codegen backend (Cranelift/LLVM or bootstrap Rust/C MIR emitter) post-M2, while `compile-scale` incremental latency is benchmarkable directly on `qme-salsa` today.
  2. Trigger to reverse: if `salsa 0.29` or `oxiz 0.3.4` introduces breaking macro/API regressions on future Rust toolchains, both sit behind stable Core-QME facade modules (`qme_salsa` & `qme_smt::kernel`) that can be swapped without touching `qme-core` or `proofs/`.
- **Backtrack / Migration Path:**
  - All M2 crate upgrades are strictly additive over M1 APIs; Gate 1 (`0` counterexamples) and Gate 2 (`35` Lean theorems, `con-ron --compare`, `doppio verdict 0`) remain untouched and green.

---

## ADR-021: Stage-0 Grade-0-Erased Native Rust Backend (`qme-harness compile`) & M2.5 Checker/SMT/Zoom Credibility Hardening
- **Decision ID & Status:** `ADR-021` — **Accepted (Reversible; Validated via Paired ABBA Native Benchmarks & M2.5 Credibility Suite)**
- **Context & Tradeoff:** Addressing the M2 native-performance gap (`ADR-020` trigger) and adversarial roast findings (`#29`), we adopt a **Stage-0 Grade-0-Erased Native Rust Backend** (`crates/qme-core/src/codegen_rust.rs`, exposed via `qme-harness compile <file.qme> [--emit-rust <out.rs>] [--out <bin>] [--int-width i64|i128] [--entry <fn_name>]`) paired with four Tier-1 M2.5 frontend credibility fixes:
  1. **Zero-Overhead Grade-0-Erased Rust Codegen (`rustc -C opt-level=3 -C target-cpu=native`):** Lowering fail-closed checked, comptime-folded, Grade-0-erased Core-QME ASTs into safe (`#![forbid(unsafe_code)]`) Rust leverages LLVM's full optimization pipeline immediately without writing a bespoke instruction selector or register allocator in M2.5. Fixed-point interprocedural read-only borrow analysis (`&[T]`/`&Struct`/`&Enum`), backward place-level move liveness, Perceus `unique` in-place writes, and recursive ADT `Box<T>` lowering achieve **`0.934x–1.038x` vs hand-written Rust** across 5 real `.qme` workloads (all strictly within Gate 3's `<= 1.05x` budget) and **provable `0 B` Grade-0 `.text` overhead** (byte-for-byte identical emitted Rust SHA-256 and `.text` section size on `fe25519_mul.qme` with vs. without `obs { #probe(...); }`). Verbatim paired ABBA release receipts (5 pairs, `-C opt-level=3 -C target-cpu=native`):
     - `sieve N=2_000_000`: `8.313 ms` QME vs `8.103 ms` Rust (`1.026x`), `.text` `245955/245955 B`, `77/77` x86-64 asm insns, checksum `148933`
     - `fe25519_mul 20_000 muls`: `4.670 ms` QME vs `4.775 ms` Rust (`0.978x`), `.text` `248195/251011 B`, `273/348` x86-64 asm insns, checksum `19808420681042057`
     - `pdqsort N=100_000`: `9.357 ms` QME vs `9.013 ms` Rust (`1.038x`), `.text` `247203/246851 B`, `110/110` x86-64 asm insns, checksum `112155467563`
     - `clbg_fannkuch N=10`: `389.175 ms` QME vs `416.888 ms` Rust (`0.934x`), `.text` `246547/246643 B`, `307/320` x86-64 asm insns, checksum `73196,38`
     - `clbg_binary_trees_arena d=16`: `146.784 ms` QME vs `141.646 ms` Rust (`1.036x`), `.text` `246883/246883 B`, `223/223` x86-64 asm insns, checksum `14985902`
     - Tradeoff: full AOT compilation incurs `rustc`/LLVM invocation latency (~0.3–1.0 s per binary) compared to a direct JIT; we therefore position **Cranelift** as a future dev-JIT / fast-compile plugin consuming the exact same Grade-0-erased Core-QME IR while retaining Rust/LLVM AOT for peak release codegen.
  2. **M2.5 Credibility Fixes in `crates/qme-core`:** Closed all four Tier-1 static-checker gaps without relaxing any frozen invariant:
     - **Real base type checking (`E-Type-Mismatch`)** via explicit `ty: Option<TypeExpr>` on `Binding` and `ExprInfo` (checking annotations, operators, `if`/`while` conditions, and return types).
     - **Explicit `extern fn` declarations & callee/arity resolution** (`E-Unknown-Fn`, `E-Arity-Mismatch`) across `fn`, `comptime fn`, `extern fn`, enum constructors, and builtins.
     - **Live `qme-smt` (`oxiz 0.3.4` + fail-closed Rust proof kernel) wired directly into `qme-core`** for `proof { assert ...; }` linear integer VCs (recording `smt_discharged` on kernel-verified `Unsat` and emitting `E-SMT-Refuted` with concrete counterexamples on `Sat`).
     - **Non-honor-system `zoom` verification:** `source_layer`/`target_layer` must resolve (`E-Zoom-UnknownLayer`), `invariant`/`witness` expressions check against the real source binding environment (`E-Zoom-UnboundVar`), and `lexical_discharge_proved` / `outer_context_cannot_intercept` derive directly from verified `Stmt::Defer` and lexical `provide` handlers in the source AST (`E-Zoom-OnceCollapse`).
     - **Real `"hello world"` `String` literals** (`Token::StrLit`, `Expr::Str`, `print_str`, `print_int`, `examples/hello_world.qme`) runnable in both `eval.rs` and `codegen_rust.rs`, while strictly forbidding `Expr::Str` inside `spec`, `invariant`, `witness`, and `proof` blocks (`E-Spec-StringLogic`).
- **Assumptions / Backtrack Triggers:**
  1. Emitting `#![forbid(unsafe_code)]` Rust from Grade-0-erased Core-QME IR achieves `<= 1.05x` native parity for all M2.5/M3 sequential and cooperative-fiber workloads without weakening Core-QME's TCB or frozen Stage A/Stage B `specs/`.
  2. Trigger to reverse: (a) sub-50 ms REPL/edit-run compile-and-execute latency is required (triggering a Cranelift dev-JIT plugin over the erased IR), or (b) native multishot delimited continuations / stack-switching or custom SIMD/RVV intrinsics exceed safe emitted Rust's expressiveness (triggering direct Cranelift/LLVM IR emission alongside `runtime_tcb/`).
- **Backtrack / Migration Path:**
  - Keep Grade-0 erasure (`erase_fn_grade0`) and pure `TS` `comptime` folding (`fold_comptime_program`) strictly frontend-side prior to backend dispatch so `codegen_rust.rs` and a future Cranelift dev-JIT / LLVM backend share the exact same erased Core-QME IR contract and `0 B` Grade-0 erasure proof obligation.
  - Adding `--backend cranelift` to `qme-harness compile` is purely additive; all M2.5 checker/SMT/zoom/string diagnostics live cleanly outside frozen `specs/` and `benchmarks/frozen/`.

---

## ADR-022: Milestone M3 Completion — 4-Layer `LIVE` Bounded Channel, Mechanized `proofs/SemanticZoom/`, & Active Gate 3 Runner
- **Decision ID & Status:** `ADR-022` — **Accepted (M3 Complete; 3 Controlled Three-Gate `KEEP` Runs Logged in `bench/results.jsonl`)**
- **Context & Tradeoff:** Completed all Milestone M3 deliverables while keeping frozen Stage A & Stage B manifests (`specs/SHA256SUMS` `7/7 OK`) untouched:
  1. **4-Layer Colorless-Async Bounded Channel (`examples/async_channel_l3.qme` + `crates/qme-core/tests/m3_channel_oracle.rs`):** Implements concrete ring-buffer `L0` (`570` LOC) refining through owned `Seq` (`L1`, `TS`) and cooperative modal fibers (`L2`, `LIVE`, AST-verified `defer` on `once` `tx`/`rx` + context-local `provide` on `Yield`) to the `13`-LOC `L3` spec (`43.85x >= 10.0x` zoom compression, `13` `qme-smt` discharges, exact FIFO drain on `close_rx`, `0 B` Grade-0 erasure, verified across `eval.rs` and `-O3` native binaries).
  2. **Additive Lean 4 Mechanization (`proofs/SemanticZoom/{ChannelL0L3,FairLiveness,QttSplitting}.lean`):** Added `22` genuine zero-sorry theorems (`57` total audited in `AxiomAudit.lean`, strictly within `{propext, Quot.sound, Classical.choice}`), proving circular ring-buffer-to-`List` send/recv refinement, exact `close_rx` drain, cooperative fair-scheduler send/recv liveness, 4-layer `TS -> LIVE` composition, and genuine QTT grade context-splitting preservation — passing `qme-harness gate2` (`con-ron --compare` against frozen `challenge.ndjson` + pinned `doppio verdict 0`).
  3. **Real Fail-Closed Gate 3 (`crates/qme-harness/src/gate3.rs`, `bench/results.jsonl`, `bench/scorecard.md`, `walkthrough.md`):** Replaced the M0 Gate 3 preflight stub with live measurement of all frozen thresholds in `benchmarks/frozen/benchmark_targets.toml` across 3 controlled Three-Gate iterations (`15.54–16.89 ms` incremental at `100,734` LOC with `0` spurious reloads, `0.897x–0.918x` native `-O3` runtime vs. Rust, `3.28–3.39 ns` 1-shot resume, `0 B` Grade-0 `.text` overhead, `43.85x` `LIVE` zoom compression).
- **Assumptions / Backtrack Triggers:**
  1. Keeping `proofs/SemanticZoom/` additive over `proofs/CoreQME/` preserves Stage B `challenge.ndjson` compatibility (`35/35` axioms justified) while replacing toy stubs with real inductive channel & QTT splitting proofs.
  2. Trigger to reverse: when Core-QME enters M4 (multi-file modules, real `<T>` generics, fixed-width primitives, and Cranelift dev-JIT), freeze a Stage C `challenge_m3.ndjson` manifest covering all `57+` theorems via an approved `/plan`.
- **Backtrack / Migration Path:**
  - `gate3.rs`, `proofs/SemanticZoom/`, `bench/results.jsonl`, and `artifacts/viz/` are purely additive; every threshold remains governed solely by frozen `benchmarks/frozen/benchmark_targets.toml`.

---

## ADR-023: Milestone M4 Wave 1 — IEEE-754 `Float`, Fixed-Width Integers, Parametric `<T>` Generics, Cross-Module 2-Tier Salsa Cutoff, & `wasm32` Size Benchmarks
- **Decision ID & Status:** `ADR-023` — **Accepted (M4 Wave 1 Complete & Independently Verified; 0 Defects)**
- **Context & Tradeoff:** Closed three major gaps separating Core-QME from `anomalyco/blood-benchmarks` (`clbg-kernels`, `compile-scale`, and `benches/wasm`) while keeping `specs/SHA256SUMS` (`7/7 OK`) untouched and `#![forbid(unsafe_code)]` intact across all 6 crates:
  1. **`Float` (`f64`), Fixed-Width Integers (`U8`/`U32`/`U64`/`I64`/`Usize`), & Real Parametric Generics `<T>` (`crates/qme-core/`):**
     - Replaced `skip_optional_generic_params` with real `parse_optional_type_params`, populating `type_params` on `StructDecl`/`EnumDecl`/`FnDecl`, type-parameter unification & substitution in `checker.rs`, and real Rust generic lowering in `codegen_rust.rs`.
     - Added IEEE-754 `Float` literals & builtins (`sqrt_f64`, `abs_f64`, `int_to_float`, `float_to_int`, `print_float`), strict `Int`/`Float` and cross-width `E-Type-Mismatch` checks, `E-CT-VarTimeOp` banning `Float` in `secret` contexts, and strict exclusion of `Float` from exact integer `qme-smt` LIA lowering.
     - Verified exact CLBG `f64` parity in `examples/clbg_nbody.qme` (`-0.169075164 -> -0.169087605`, `0.933x` vs. Rust at `500k` steps) and `examples/clbg_spectral_norm.qme` (`1.274224153` at `N=5500`, `0.970x` vs. Rust at `N=500`), plus `examples/generic_collections.qme` (`Pair<A, B>`, `Maybe<T>`).
  2. **Cross-Module Import Graph & 2-Tier Signature/Body Early Cutoff (`crates/qme-salsa/`):**
     - Added `// use <mod>` / `// import <mod>` dependency resolution and canonical SHA-256 `ModuleInterface` signature tables (`SignatureInput`) strictly excluding function bodies and spans.
     - On a realistic **500-module × 2,000-LOC = 1,000,000 LOC** (`100,000` fns) workspace (`crates/qme-salsa/tests/cross_module_compile_scale.rs`), body edits in leaf/mid modules take **`17.42 / 17.53 ms`** with **`0` downstream invalidations**, while signature breaks in mid-chain `mod_250` recheck only `2` modules in **`19.02 ms`** and immediately emit cross-module mismatch diagnostics (`0.162 ms` warm no-op).
  3. **Real `wasm32-unknown-unknown` Size & `0 B` Grade-0 Verification (`crates/qme-harness/src/wasm_bench.rs`):**
     - Added `qme-harness wasm-bench` compiling 6 real `.qme` workloads individually and combined (`-C opt-level=z -C lto=fat -C panic=abort -C strip=symbols`) vs. faithful hand-written safe Rust baselines (`combined_6_workloads`: `43,088 B` raw / `1.040x`, `16,634 B` `gzip -9` / `1.007x` vs. Rust `16,513 B`), and proved **`0 B` raw & gzip `.wasm` diff + identical `.wasm` SHA-256** with vs. without `obs { #probe(...); }` on `async_channel_l3 (L0)` (`23` erased) and `fe25519_mul`.
- **Assumptions / Backtrack Triggers:**
  1. Using `// use <module_path>` comment headers keeps 100% syntax compatibility with existing `.qme` programs and frozen Stage A/B grammar until a Stage C `use` keyword grammar extension is approved.
  2. Trigger to reverse: M4 Wave 2 will address Roast #2's core compiler/soundness findings—closing the `Nat`/`Int` ex-falso & fail-open SMT holes in `checker.rs`, compiling real `perform`/`provide`/abort-only `defer` in `codegen_rust.rs` (replacing Gate 3's synthetic 1-shot microbench), making `modL0`/`modL1`/`modL2` distinct in `FairLiveness.lean`, and adding `std.io`/`Bytes` + Cranelift dev-JIT.
- **Backtrack / Migration Path:**
  - All M4 Wave 1 additions (`wasm_bench.rs`, `SignatureInput`, `Float`/fixed-width types, `type_params`) are strictly additive and backwards-compatible with all 60 `.qme` examples and adversarial tests.

---

## ADR-024: Milestone M4 Wave 2 — Fail-Closed SMT/Nat Soundness, Abort-Only LIFO `defer` + Full `async_channel_l3.qme` Compilation, & 71 Audited Distinct Lean `L0..L3` Theorems
- **Decision ID & Status:** `ADR-024` — **Accepted (M4 Wave 2 + Roast #3 Track A/C Fixes Complete; 9/9 Independent Verification PASS)**
- **Context & Tradeoff:** Closed all Roast #2 soundness/compiler/Lean defects plus all Roast #3 Track A & Track C adversarial counterexamples while preserving `specs/SHA256SUMS` (`7/7 OK`) and `#![forbid(unsafe_code)]`:
  1. **Fail-Closed SMT, `Nat`/Unsigned, Refinement, Bounds, & Linearity Hardening (`crates/qme-core/src/lang/checker.rs`, `examples/adversarial/29..32`, `tests/m4_soundness_smt.rs`):**
     - Closed `Nat`/`Int` and `U8`/`U32`/`U64`/`Usize` subtraction/negation ex-falso holes (requiring `qme-smt` non-negativity proofs and rejecting unary `-` on unsigned types).
     - Closed `% 0` modulo ex-falso (requiring `rhs > 0` proof), `match`-shadowing negative-to-`Nat` smuggling, `Provide`/`Region`/`Block` + shadowed-`let` loop-widening bugs, generic `StructLit`/`Enum` refinement bypasses, silent `Float` SMT skipping, constant `Array<T, N>` length mismatches, early-`return` linear leaks inside `defer`, and double-consume across local abortive `provide`.
     - Made `qme-smt` strictly fail-closed (`E-SMT-Unproved` on `Unknown` / non-LIA asserts), added static `Expr::Index` bounds checking (`E-SMT-BoundsViolation`), and tightened `check_zoom` context-local exclusion (`E-Zoom-UnusedEffect`).
  2. **Abort-Only LIFO `defer` & Compiled Effects (`crates/qme-core/src/codegen_rust.rs`, `eval.rs`, `tests/m4_compiled_effects.rs`):**
     - Replaced unconditional normal-exit `defer` emission with an abort-only LIFO unwind stack (0 cleanups on normal completion, 1x exact LIFO cleanup on abort).
     - Compiled the full, unmodified 736-line `examples/async_channel_l3.qme` (L0+L1+L2!) natively to `-O3` with `0 B` Grade-0 diff (`erased_obs=25`, identical SHA-256) and exact `eval.rs` parity, alongside `tx_retry_defer.qme`, `io_uring_dma_cancel.qme`, `mldsa_rej_sign.qme`, and `effect_handler_bench.qme` (`2.404 ns/resume`).
  3. **Genuinely Distinct 4-Layer Lean 4 Proofs (`proofs/SemanticZoom/{ChannelL0L3,FairLiveness}.lean`, `proofs/AxiomAudit.lean`):**
     - Added explicit mutable `tail : Nat` + `tail_eq` invariant to `RingL0`; replaced `refines_refl` shortcuts with 4 distinct state machines (`RingSchedL0`, `OwnedSeqL1`, `ModalFiberL2`, `SpecL3`), non-trivial gluing maps, proof-carrying `CertifiedZoomEdge` (zero unconstrained `Prop`s, separate `isPrivateProvide`/`outerCannotIntercept`), and `wet_ts_prefix_lift_live` routed through `ts_lifts_under_live`.
     - Expanded `proofs/AxiomAudit.lean` from `57` to **`71` continuously audited theorems** (all within `{propext, Quot.sound, Classical.choice}`, Gate 2 PASS with `con-ron --compare` `35/35` frozen axioms + pinned `doppio verdict 0`).
- **Assumptions / Backtrack Triggers:**
  1. Roast #3 (`#70`) flagged that Wave 2's `Expr::Provide` still lacked user-defined `op` handler clauses (relying on default generated handlers) and that Gate 3 + dev-compile speed + `std.io`/`Bytes` remain unaddressed; Wave 3 immediately resolves all three.
- **Backtrack / Migration Path:**
  - Every Wave 2 soundness check (`E-SMT-Unproved`, `E-SMT-RefinementFailed`, `E-SMT-BoundsViolation`, `E-Zoom-UnusedEffect`) is strictly fail-closed and verified by `231/231` workspace tests and `65/65` `.qme` suite.

---

## ADR-025: Milestone M4 Wave 3 — User-Defined Algebraic Effect Handlers, Direct `cranelift-object` Native ELF Backend, `std.io`/Blood Apps, & Honest Gate 3
- **Decision ID & Status:** `ADR-025` — **Accepted (M4 Wave 3 Complete & 10/10 Verified; Wave 4 Hardening Queued from Roast #4)**
- **Context & Tradeoff:** Transformed Core-QME from a pure compute prototype into a fast, useful systems language with real user-defined handlers, direct native machine-code generation, real file/string/Vec I/O, and honest Gate 3 measurement — all under `#![forbid(unsafe_code)]` with `specs/SHA256SUMS` (`7/7 OK`) untouched:
  1. **Real User-Defined Effect Handlers, Ergonomics, & `std.io` (`crates/qme-core/`):**
     - Added `provide h : Cap<Eff> with { op name(params) -> Ret { body } } in { ... }` across parser/AST/checker/`eval.rs`/`codegen_rust.rs` supporting multiple distinct handlers per effect, stateful mutable captures, custom non-primitive `AbortiveOneShot` returns with LIFO `defer`, and real branching `Multishot` (`resume(true) / resume(false)`, verified on `multishot_branch_search.qme` for `{0,3,5,8}=true`, `{4,7}=false`).
     - Upgraded `examples/effect_handler_bench.qme` to a real user-defined stateful handler hitting **`1.29–1.31 ns/resume`** (`0.998x` vs. Rust, 50/50 x86-64 insns, `0 B` Grade-0 `.text` diff).
     - Added `break`/`continue`, mutable struct field assignment (`s.field = expr`), `read_file`/`write_file`, `str_{len,byte_at,slice,concat,eq}`, `vec_{new,push,pop,len,get,set}`, and real file-I/O Blood-class apps (`examples/blood_json_parser.qme`, `examples/blood_bgrep.qme`, `examples/user_handlers_demo.qme`).
  2. **Pure-Rust `cranelift-object 0.135` Direct Native ELF Backend (`crates/qme-harness/src/codegen_cranelift.rs`):**
     - Emits x86-64 ELF `.o` object files directly from Grade-0-erased Core-QME AST (`#![forbid(unsafe_code)]`, zero `rustc` middleman) and links via `cc`, achieving **`31–57 ms`** compile+link latency (**`4.1x–8.5x` faster than `rustc -O0`**, **`5.3x–26.6x` faster than `rustc -O3`**), bit-exact `eval.rs` parity on 6/6 real `.qme` benchmarks, and **`0 B` Grade-0 `.o` overhead** (identical `.o` SHA-256).
     - Added `qme-harness compile --backend cranelift|rust` and `qme-harness run --backend eval|cranelift|rust` CLI UX.
  3. **Honest Gate 3 & Full `async_channel_l3.qme` Compilation (`crates/qme-harness/src/{gate3.rs, wasm_bench.rs}`, `examples/async_channel_l3.qme`):**
     - Moved test/demo drivers outside `L0 END` (honest `L0=382 / L3=13 = 29.38x >= 10.0x`), removed L0 amputation in both `gate3.rs` and `wasm_bench.rs`, deleted hardcoded `ONESHOT_YIELD_HANDLER_BENCH_RS` in favor of compiled `effect_handler_bench.qme` (`1.29 ns/resume`), and replaced noisy 7 ms single-shot sieve timing with steady-state `sieve_inplace(100_000)x150` (`1.002x–1.025x`).
- **Assumptions / Backtrack Triggers:**
  1. Roast #4 (`#94`) empirically uncovered Wave 3 soundness cracks (`A1–A6`), Blood app string-indexing/inlining overhead (`A7`: `1.71x`/`1.28x` -> target `<= 1.05x`), Cranelift correctness/speed bugs (`B1–B5`: tail `if`, unsigned `U64`, abort-only `defer`, bounds checks, `free`, `opt_level="speed"`), and Gate 3/Wasm L1/L2 non-DCE + `results.jsonl` refresh (`C1–C4`); Wave 4 immediately closes all of them.
- **Backtrack / Migration Path:**
  - `codegen_cranelift.rs` lives cleanly in `qme-harness` alongside `codegen_rust.rs` in `qme-core`, sharing the identical frontend `check -> fold_comptime -> erase_fn_grade0` pipeline.

---

## ADR-026: Milestone M4 Wave 4 & 4.5 — Adversarial Roast #4/#5 Hardening, Zero-Leak/Trap-Safe Cranelift, & Blood-Class Systems Parity
- **Decision ID & Status:** `ADR-026` — **Accepted (M4 Complete; 10/10 Independent Verification PASS, 251/251 Tests, 73/73 `.qme` Suite, 71/71 Audited Lean Theorems)**
- **Context & Tradeoff:** Closed every single empirically-verified break uncovered by Round-4 (`A1–A7`, `B1–B5`, `C2–C4`) and Round-5 (`R5-1..R5-6`) adversarial roasts while keeping `#![forbid(unsafe_code)]` intact across all 6 crates and `specs/SHA256SUMS` (`7/7 OK`) untouched:
  1. **Compiler Soundness & Linearity Hardening (`crates/qme-core/src/lang/checker.rs`, `examples/adversarial/33..37`):**
     - Pre-invalidated handler-mutated and body-mutated `SmtFactEnv` variables across `Expr::Provide` and `Expr::Match` arms (closing both ex-falso holes `A1` & `R5-3`).
     - Enforced `Mode::global_shared()` capture rules on `LinearOneShot`/`Multishot` clauses, rejected `unique` captures in `AbortiveOneShot`, tracked single-shot `resume_count` across branches/loops/`match` arms (`A2`, `R5-6`).
     - Enforced Fire Triangle / `Obs_0` / `! IO` purity on `read_file`, `write_file`, `print_*`, and transitive `impure_io_fns` wrappers (`A3`, `R5-4`), plus `E-CFL-MultishotSideEffect` purity inside `Multishot` handlers (`A6`).
     - Separated `min_runtime_uses` vs `runtime_uses` across `if`/`match`, forbade outer linear consumption in loops (`E-QTT-LinearLoop`), keyed `loop_scope_stack` by binding `id`, required `mut && unique` + refinement checks on `Stmt::FieldAssign`, and stopped `FieldAssign`/`IndexAssign` from discharging `once`/`1` linear handles (`A4`, `A5`, `R5-5`).
  2. **Blood-Class App Optimization (`codegen_rust.rs`, `examples/{blood_json_parser,blood_bgrep}.qme`):**
     - Added in-place `vec_pop` peephole, direct slice `str_byte_at`, `U64::MAX` literal emission, and register cursors — cutting `blood_json_parser.qme` (`1.719x` -> `0.951x–1.073x`) and `blood_bgrep.qme` (`1.283x` -> `0.943x–0.999x`) down to Rust parity with `0 B` Grade-0 erasure (`A7`).
  3. **Memory-Safe, Zero-Leak, Fast-Compile Cranelift Backend (`crates/qme-harness/src/codegen_cranelift.rs`):**
     - Fixed tail `Stmt::If` values, unsigned `U64`/`Usize` ops, abort-only `Stmt::Defer`, inline single-branch unsigned bounds checks, `qme_rt_array_alloc` multiplication overflow checks, and signed `MIN / -1` traps (clean exit `101`, zero `SIGSEGV`/`SIGFPE`) (`B1–B4`, `R5-2`).
     - Added recursive `block_assigns_any` + `pre_loop_mark` live-slot preservation (`0` UAF, `0` leaks, `< 512 KB` peak vs `40 MB` naive on 500-iter array reassignment), `--opt-level none|speed|speed_and_size` (`30.8–56.5 ms` compile+link = `6.3x–10.8x` faster than `rustc -O3`), and `break`/`continue` (`B5`, `R5-1`).
  4. **Honest Non-DCE Gate 3 & Wasm Verification (`gate3.rs`, `wasm_bench.rs`):**
     - Kept L0+L1+L2 live past `-C lto=fat` (`+6,659 B` real L1+L2 code in `.wasm`, `27,500 B == 27,500 B`, `0 B` Grade-0 diff), wired `49` real cross-module `// use` edges in Gate 3 Step 2 (`18.65 ms`, `0` spurious), and timed both direct (`1.31 ns`) and cross-function cap-passed (`1.28 ns`) 10M-resume user-defined handlers (`C2–C4`).
- **Assumptions / Backtrack Triggers:**
  1. Remaining roadmap limits are explicit and non-soundness: Cranelift currently lowers numeric/array/tuple compute (structs/enums/strings/effects use `--backend rust`), no DWARF emission yet, no `HashMap`/networking/OS threads, and multi-file codegen linking follows `qme-salsa`'s cross-module typechecker.
- **Backtrack / Migration Path:**
  - All Wave 4/4.5 checks and backend flags (`--backend cranelift|rust`, `--opt-level`) are strictly additive; Wave 5 can cleanly layer Rust-compatible functional/lazy syntax (`|>`, `|x|` closures, `{ ..s, f: v }`, `lazy`/`force`) atop the same verified frontend.

---

## ADR-027: Milestone 1 (`v0.1 Public Alpha`) — Wave 5 Functional/Lazy Syntax, Standalone `qme` CLI & LSP, Blood-Style `qme-web` Wasm Playground, & Roast #6 Closure
- **Decision ID & Status:** `ADR-027` — **Accepted (Milestone 1 Complete; 10/10 Independent Verification PASS, 292/292 Tests, 76/76 `.qme` Suite, 71/71 Audited Lean Theorems, 0 Console Errors in Live Chrome CDP WebMCP Audit)**
- **Context & Tradeoff:** Completed all public-alpha readiness tracks tracked under GitHub Milestone 1 (`v0.1 Public Alpha`, Issues `#1–#6`) while preserving Pure-Rust workspace hygiene (`#![forbid(unsafe_code)]` across all 7 crates, zero Node.js/Python/C++ build chains, `specs/SHA256SUMS` `7/7 OK`):
  1. **Wave 5 Rust-Compatible Functional & Lazy Syntax (`crates/qme-core/`, `examples/functional_lazy_demo.qme`):**
     - Added pipe operator (`|>`), single-expression function bodies (`fn f(...) -> T = expr;`), FBIP functional struct update (`Point { ..p, x: 10 }`), Rust-syntax local closures (`|x| expr`), explicit CBPV `lazy { ... }` / `force(t)` (`once` zero-box `FnOnce` vs `many` stack `QmeManyLazy`), and fused zero-allocation lazy streams (`range |> filter |> map |> take |> fold/sum`, `1.0422x` vs hand-written Rust loop at `n=5M`, `0 B` Grade-0 `.text` diff).
     - Closed all 7 Roast #6 Track A bugs (`R6-1..R6-7`): `smt_facts` invalidation across `Expr::Lazy`/`Expr::Closure`, capture checking inside `Expr::Lazy` (closing block-wrapped bypass & fixing valid `1 once Lazy` FP), `Locality::Local` propagation on `Expr::Lazy`, pre-bound effectful/IO `Lazy<T>` tracking across `Obs_0`/`Prop_0`/`Multishot`, bare fn ref parameter/effect checks in stream combinators, FBIP `base` side-effect preservation / unsigned `take(n)` / `move ||` escaping `Lazy`, and Unicode char `col` tracking in `lexer.rs`.
  2. **Standalone `qme` CLI & Rust-Style Caret Diagnostics (`crates/qme-harness/src/{bin/qme.rs, diagnostics.rs}`):**
     - Added `[[bin]] name = "qme"` (with `default-run = "qme-harness"` preserving backward compatibility) supporting `qme check`, `run`, `build`, `test`, `viz`, and `lsp`, multi-line caret diagnostics with category help hints and EOF clamping, quiet `qme run --backend rust` stdout, and flexible flag ordering.
  3. **Incremental Pure-Rust LSP & Static Editor Grammars (`crates/qme-harness/src/lsp.rs`, `editors/`):**
     - Implemented JSON-RPC 2.0 stdio LSP (`qme lsp`) backed by `QmeSalsaDb` + `qme-core::lang::lexer` (`publishDiagnostics`, `semanticTokens/full`, `hover`, `documentSymbol`, `definition`, `completion`, 16 MiB `Content-Length` cap, resilient `-32700` Parse Error recovery).
     - Added static TextMate (`editors/textmate/qme.tmLanguage.json`), Neovim (`editors/neovim/`), and Helix (`editors/helix/languages.toml`) grammars requiring zero JS/Node build tooling; deferred optional CodeMirror 6 (~150 KB) + Tree-sitter upgrade to Milestone 2 (Issue `#9`).
  4. **Blood-Style Pure-Rust Browser Wasm Playground & WebMCP (`crates/qme-web/`):**
     - Added 7th workspace crate `crates/qme-web` mirroring `prasincs/akshar`'s exact `Leptos 0.8` CSR + `leptos_router` + `Trunk` + `[profile.wasm-release]` + GitHub Pages (`.github/workflows/pages.yml`) + Netlify PR preview (`netlify.toml`, `.github/workflows/netlify-preview.yml`) + WebMCP bridge (`src/webmcp.rs` registering `navigator.modelContext` + `window.__qmeWebMcp` with 8 tools).
     - Ships 6 real `.qme -> .wasm` showcase binaries + `async_channel_l3_no_obs.wasm` (`25,597 B == 25,597 B`, `0 B` SHA-256 live browser proof, HTTP `fetch` primary + `include_bytes!` fallback), live `qme-core::lang::lexer` highlighting (UTF-8-safe), live `oxiz` SMT checking, in-browser evaluator, and `Obs_0` SVG projections — verified live in headless Chrome CDP across all 8 WebMCP tools with `CONSOLE_ERRORS=0`.
  5. **Public Documentation, Writeup Tracking, & CI Hardening:**
     - Authored `README.md`, `CONTRIBUTING.md`, `SECURITY.md`, `docs/writeup_notes.md`, refreshed `walkthrough.md`, removed untracked legacy `PROJECT.md`, scrubbed all local VM fixture paths, and fixed the debug-profile wall-clock flake in `m4_cranelift_tests.rs:796` (`#[cfg(not(debug_assertions))]`).
- **Assumptions / Backtrack Triggers:**
  1. Remaining systems-completeness work is tracked transparently in GitHub Milestone 2 (`v0.2 Systems Completeness`, Issues `#7–#12`): Cranelift structs/enums/strings/handlers/DWARF (`#7`), multi-file codegen linker & stdlib (`#8`), Tree-sitter + optional CodeMirror 6 (`#9`), Stage C Lean 4 manifest freeze via `/plan` (`#10`), colorless-async ergonomics (`using`/`defer`, `! ρ` inference, `epoll`/`io_uring` reactor, `#11`), and post-public `blood-benchmarks` / PLB / `effect-handlers-bench` runs (`#12`).
- **Backtrack / Migration Path:**
  - `crates/qme-web` is an additive CSR crate; removing or replacing the UI shell never touches `qme-core`, `qme-salsa`, `qme-smt`, or `proofs/`. `qme-harness` keeps `default-run = "qme-harness"` so all existing scripts/CI commands continue working unchanged.

---

## ADR-028: Optional `#![no_std]` Rust/Wasm32 Codegen Profile, Pre-Public Roast #7 Closure, `QME` Rebrand, & Interactive Semantic Zoom Slider
- **Decision ID & Status:** `ADR-028` — **Accepted (Implemented, Apples-to-Apples `cdylib` Verified, Live Zero-Leak Executed, Roast #7 Closed)**
- **Context & Tradeoff:** Default `--backend rust` keeps `std` enabled so `! IO` (`read_file`, `write_file`, `print_*`) and `extern fn` programs compile seamlessly. Because QME statically separates pure compute from `! IO` effects, `std` can be **strictly optional** on `wasm32-unknown-unknown`:
  1. **Isolated Audited Wasm Allocator TCB (`crates/qme-core/src/runtime_tcb/wasm_alloc.rs`):** Added `WASM_NO_STD_RUNTIME_SHIM` providing a `core::arch::wasm32::unreachable()` `#[panic_handler]` and a 21-bucket segregated power-of-two free-list (`16 B .. 16 MiB`) `GlobalAlloc` over `wasm32::memory_grow` with in-place power-of-two `realloc`, non-contiguous `memory_grow` handling, `prev_pages == 0` null guard, compile-time `#[cfg(target_feature = "atomics")] compile_error!`, and explicit `// SAFETY:` invariants. `qme-core` and all emitted user `.qme` modules remain strictly `#[forbid(unsafe_code)]`.
  2. **Optional `#![no_std]` Codegen (`emit_rust_no_std_from_source`, `emit_wasm_no_std_crate`, `qme build --target wasm32 --no-std`):** Uses `core::cell::RefCell`, `alloc::{Box, Vec, String, vec, format}`, and exact 0-ULP IEEE-754 integer-mantissa `sqrt_f64` (covering all subnormals and normals; fixing Roast #7 P0-1), while failing closed on `! IO` host builtins and `extern fn`.
  3. **Apples-to-Apples `--crate-type=cdylib` `wasm32-unknown-unknown` Impact (`qme-harness wasm-bench`, fixing Roast #7 P0-3):**
     - Combined 6-workload `--crate-type=cdylib`: **`20,567 B` raw / `8,171 B` gz (`no_std`)** vs. **`15,759 B` gz** for default Rust `std` compiled with **identical `--crate-type=cdylib` flags** (**`1.93×` smaller than Rust `std`**) and **`8,355 B` gz** for hand-written Rust `#![no_std]` `cdylib` (**`0.978×`**); single workloads up to **`7.67×` smaller** (`sieve`: `839 B` vs `6,431 B` gz).
     - Provable `0 B` Grade-0 erasure holds identically (`fe25519_mul (no_std)`: `7,210 B == 7,210 B`, `0 B` diff, identical SHA-256 `339ad23b832133f9`).
     - Live 51-iteration WebAssembly execution verified bit-for-bit across `sieve` (`777 B`), `clbg_nbody` (`2,678 B`), and `fe25519_mul` (`5,923 B`) with **`0 B` linear-memory growth** after warmup.
  4. **Pre-Public Rebrand (`QME` / `prasincs/qme`) & Interactive Semantic Zoom Slider (`/zoom`):** Branded the public language and repository as **QME** (`prasincs/qme`, Pages `https://prasincs.github.io/qme/`) while retaining **Core-QME** as the frozen mechanized kernel calculus (`specs/SHA256SUMS` `7/7 OK` untouched), upgraded `README.md` with publication-grade SVG/Mermaid visuals and full academic paper/math references, added a live `L0 ↔ L1 ↔ L2 ↔ L3` Verified Semantic Zoom slider (`/zoom` + WebMCP `qme_set_zoom_layer`) in `crates/qme-web`, and fixed `ubuntu-latest` CI `ld SIGBUS` (`ENOSPC`) via `CARGO_PROFILE_DEV_DEBUG=0` / `CARGO_PROFILE_TEST_DEBUG=0`.
- **Assumptions / Backtrack Triggers:**
  1. `WASM_NO_STD_RUNTIME_SHIM` is single-threaded `wasm32-unknown-unknown` only (guarded at compile time against `+atomics`); allocations with `align > 16` or `size > 16 MiB` bump-allocate with `0`-tagged headers.
  2. Always compare `no_std` vs `std` using identical `--crate-type=cdylib` flags and report both `vs Rust std` and `vs Rust no_std` side-by-side.
- **Backtrack / Migration Path:**
  - Strictly additive & opt-in (`--no-std`); default `std` codegen and all existing `emit_rust_from_source` callers remain 100% unchanged.

---

## ADR-029: Abstraction-Driven Safe Rust Codegen (`Array<T, n>` Reslicing, `unique` `&mut [T]`, Perceus Local-Slab Reuse, `Nat` Shift Reduction, & POD `Copy` Structs)
- **Decision ID & Status:** `ADR-029` — **Accepted (Implemented, Soundness-Tested, Paired ABBA Benchmarked vs. `blood-benchmarks` C)**
- **Context & Tradeoff:** Post-public head-to-head benchmarking against `anomalyco/blood-benchmarks` C (`-O3 -march=native`) revealed two fixable codegen gaps where `crates/qme-core/src/codegen_rust.rs` discarded static facts already proved by QME's type/mode/SMT checker:
  1. **`Array<T, n>` Dependent-Length Safe Reslicing + Direct `usize` Loop Indexing:** Preserves immutable integer length parameters `n` on borrowed/`&mut [T]` array parameters via entry reslicing (`let __qme_len_n = n.max(0) as usize; let u = &u[..__qme_len_n];`) paired with direct `usize` loop induction variables (`u[__qme_u_1]`), enabling LLVM to elide inner-loop bounds checks and auto-unroll under `#![forbid(unsafe_code)]`.
  2. **`unique` Pass-Through In-Place Lowering (`compute_inplace_array_fns`):** Greatest fixed-point pass lowering non-resizing pass-through `fn f(..., a: unique Array<T, _>) -> unique Array<T, _>` to `#[inline] fn __qme_inplace_f(..., a: &mut [T])` + ABI-preserving `pub fn` wrapper, eliminating 24-byte `Vec` moves across hot recursive and iterative loops.
  3. **Perceus Local-Slab Reuse Hoisting (`compute_reuse_slab_fns`):** Detects non-recursive callees with strictly local, non-escaping `unique Array::fill` buffers of `Copy` elements invoked in a caller loop or `>= 2` times, hoists a single reusable `Vec<T>` slab into the caller, and **always re-initializes `&mut slab[..len].fill(init)`** for unconditional semantic soundness (verified by adversarial stale-read execution test).
  4. **`Nat` Non-Negative Refinement Strength Reduction & POD `Copy` Struct Derivation (`compute_copy_structs`):** Lowers proven non-negative `/ 2^k` and `% 2^k` to exact shifts/masks (never touching signed `Int`), and derives `Copy` on non-generic all-`Copy` structs (`struct TreeNode { left: U32, right: U32 }`), eliminating `.clone()` on indexed loads and matching `c_arena.c`'s 8-byte `Node` layout.
  5. **Measured Paired 3-Round ABBA Impact (`Intel Xeon @ 2.30GHz`, `rustc 1.100.0`, `gcc 13.3.0`):**
     - `spectral-norm (N=2,500)`: `471.75 ms` (`1.171×` C) → **`419.72 ms` (`1.034×` C)** (`C = 406.00 ms`, exact `1.274224153`; 0 bounds checks, `sar $1` in 4× unrolled loop).
     - `binary-trees-arena (N=16)`: `145.89 ms` (`2.724×` C) → **`92.00 ms`** (`1.837×` C, `0.633×` safe Rust) with zero source edits → **`73.65 ms` (`1.417×` C)** (`C = 51.98 ms`, exact `14985902`, `1.98×` speedup) with 8-byte `TreeNode` + `Nat` depth refinement.
     - Full case-study writeup archived in `docs/case_studies_abstractions.md`.
- **Assumptions / Backtrack Triggers:**
  1. `Array<T, n>` reslicing relies on QME's static length contract `arr.len() >= n` (checked by `checker.rs`); `Nat` shift reduction relies on `checker.rs`/`qme-smt` non-negativity guarantees.
  2. Perceus local-slab hoisting is strictly suppressed inside closures, `lazy` thunks, `provide` handler clauses, and recursive callees so `&mut Vec<T>` slabs never alias or cross closure capture boundaries.
- **Backtrack / Migration Path:**
  - Every `pub fn` wrapper preserves the exact original Rust ABI; disabling any pass in `RustEmitter::new` reverts cleanly to owned `Vec<T>` emission with zero AST, checker, or frozen-spec changes.

---

## ADR-030: Integer Overflow Traps by Default, With Kernel-Proven Trap Elision
- **Decision ID & Status:** `ADR-030` — **Accepted (Reversible)**
- **Context & Tradeoff:** `qme-smt` discharges `proof { assert ...; }`, refinement, and bounds obligations over mathematical integers, and `eval.rs` aborts on overflow, but both compiled backends emitted wrapping machine arithmetic. A kernel-discharged fact could therefore be false in a compiled binary (`examples/adversarial/40_smt_fact_vs_overflow.qme`: `let y = x + 1; proof { assert y > x; }` returned `y <= x` at `x = i64::MAX`), and `fe25519_mul.qme` silently computed garbage at the default 64-bit width. Resolution:
  1. **Trap by default.** `Exec` integer `+`/`-`/`*`/unary `-` abort with `qme runtime error: integer overflow` in the Rust backend (a checked-arithmetic prelude in the emitted source, independent of `rustc` flags) and the Cranelift backend (`*_overflow` + exit `101`). A compiled program either agrees with the solver or stops.
  2. **Proofs buy the speed back.** For each such operation the checker asks `qme-smt` to kernel-verify `-2^62 <= result <= 2^62` from the facts valid at that point (`CheckReport::proven_no_overflow`); backends drop the trap for exactly those nodes. No proofs are recorded for code evaluated later or repeatedly relative to the facts in scope (closure, `lazy`, `thunk`, handler-clause, and `defer` cleanup bodies; `while` guards).
  3. **No gate runs unchecked.** Gate 3, the Wasm benchmarks, and the browser showcase all build in the trapping profile. `sieve_of_eratosthenes.qme` earns its ratio with an `n <= 2^30` refinement and a `p < n` guard that make the hot-loop add provable. `--overflow wrap` remains as an explicit, warned opt-out that no gate or test baseline uses.
  - Measured cost without a proof: `1.24x` (Rust itself with `-C overflow-checks=on`) to `1.29x` on the sieve; with the proof: parity with wrapping Rust.
  - Alternatives rejected: keeping wrap and pointing Gate 3 at it (certifies a configuration where proofs can be false); wrap plus havocking unproven arithmetic in the checker (zero runtime cost, but leaves unverified code silently wrong).
- **Assumptions / Backtrack Triggers:**
  1. Refinements on parameters are discharged statically at `.qme` call sites only; a non-`.qme` caller that violates one can still drive a proven-in-range operation out of range. Wasm exports built with `--export` validate them at the boundary (`ADR-032`); a native test harness calling emitted Rust directly, and the legacy single `qme_entry` export, do not.
  2. Shifts follow the same rule: `x << k` means `x * 2^k` and traps if a bit is lost or `k` is negative or past the width; `x >> k` is floor division and sign-fills past the width (machine shifts mask the amount, so `1 << 64` was `1`). `roaring_bitmap.qme` relied on that wrap at 64-bit width and printed a wrong result; it now aborts there and agrees with the evaluator at `--int-width i128`. Shift checks are never elided by range proofs yet.
  3. Not yet covered: narrowing `as` coercions between fixed-width types. Streams' synthesized accumulators always trap and are never elided.
  4. Trigger to revisit: per-operation SMT queries measurably slow incremental checking, or `oxiz` (which panics on constants near `i64::MAX`; now caught and treated as `Unknown`) proves too weak for common bounds.
- **Backtrack / Migration Path:**
  - Elision is an optimization layered on trapping: clearing `proven_no_overflow` restores check-everything behaviour without touching soundness. `OverflowMode` and `--overflow` are additive.

---

## ADR-031: Labels Claim Only What Was Checked (`CONTRACT-CHECKED` Zoom, Recursion-Aware `AUTO` Badge, No Silent `extern fn` Mocks)
- **Decision ID & Status:** `ADR-031` — **Accepted (Reversible)**
- **Context & Tradeoff:** Three surfaces overstated what the toolchain had established:
  1. **`zoom` edges printed `[VERIFIED TS]`** for any structurally valid contract. `examples/adversarial/41_zoom_contract_is_not_a_refinement_proof.qme` (`not_sort` is `n + 1`, with `invariant n == n`) passed and was labelled verified. The checker validates layer resolution, `Prop_0` purity and scoping of `invariant`/`witness`, badge composition, `once` discharge, and context-local handlers; it does not prove refinement, and `proofs/SemanticZoom/` is hand-written rather than derived from `.qme` source. CLI and HTML now print `CONTRACT-CHECKED <badge>` with the caveat "structure checked; refinement proof is not machine-linked to this source" (`qme_core::zoom::ZOOM_CONTRACT_STATUS`). This narrows `ADR-012`'s "upgraded to `VERIFIED`" wording to edges that are actually tied to a kernel-checked theorem, which no tool does yet.
  2. **`AUTO [TS]` ignored recursion.** `fn spin(n) { spin(n) }` has no loop and was badged terminating. `AUTO [TI — WARNING: unbounded loop or recursion (here or in a callee), unproven]` now applies to every function on a call cycle (self or mutual) and, propagated across the call graph to a fixed point, to every function that calls a `TI` function. A `proof { decreases ...; }` clause does **not** lift a recursive `TI`: the checker does not yet verify recursive descent, so `fn spin(n: Nat) { proof { decreases n; } spin(n) }` would otherwise earn `TS`. (`decreases` on `while`/`loop` is likewise syntactic, and still accepted there as before.)
  3. **`extern fn` compiled to a name-guessing stub.** The Rust backend lowers `extern fn` to a recording test double whose `Bool` result defaults to `true` unless the name contains `fail`/`err`/`cancel`/`abort`, so `extern fn verify_signature(..) -> Bool` answered `true` in a compiled binary while `eval` rejected the program. `qme run`/`qme build` now fail with `E-Extern-Unlinked` unless `--mock-externs` is passed. `--mock-externs` and `--overflow` are parsed by the `run`/`build`/`compile` subcommands only; other subcommands reject them, and repeating `--overflow` is an error. Library callers (`emit_rust_binary_source`, used by oracle tests and Gate 3 with explicit `__qme_extern_*` controls) are unchanged.
- **Assumptions / Backtrack Triggers:**
  1. Trigger to restore a `VERIFIED` label: a `zoom` edge names a Lean theorem in `proofs/` whose statement is generated from, or checked against, the `.qme` layers and Gate 2 accepts it.
  2. All recursion is flagged `TI`, including structural recursion over ADTs and recursion with a `decreases` clause. Trigger to restore `TS`: the checker SMT-verifies the measure decreases at every recursive call (or a structural-descent check lands).
  3. `--mock-externs` goes away for a target once `extern fn` has real linkage there (Wasm host imports first).
- **Backtrack / Migration Path:**
  - All three are presentation or CLI-policy changes outside frozen `specs/`; the `CheckReport` fields `verified_edges`/`verified_chains` keep their names for API stability.

---

## ADR-032: Wasm Host Interface — Named Exports, Real `extern fn` Imports, and a Validated Scalar Boundary
- **Decision ID & Status:** `ADR-032` — **Accepted (Reversible; first increment)**
- **Context & Tradeoff:** A compiled `.qme` Wasm module exposed one scalar `qme_entry()` and was instantiated with zero imports, and `extern fn` lowered to a test double (`ADR-031`), so no interactive browser program could be written. `qme build --target wasm32 --export a,b -o out.wasm` now produces a host-driven module:
  1. **Named exports.** Each listed function is exported under its own name. It must be non-generic, non-`comptime`, effect-free, and take and return only scalars.
  2. **Real imports.** With `--export`, every `extern fn` becomes a Wasm import from module `env` (`RustCodegenOptions::extern_linkage = HostImport`); the user module forwards to a generated `__qme_host` shim. `--mock-externs` is rejected in this mode.
  3. **Validated boundary.** The checker assumes declared types hold; a host is unchecked. Generated glue (`qme_core::runtime_tcb::wasm_host`) therefore validates every untrusted value before `.qme` code sees it — export parameters and import results — and traps (`unreachable`) on violation: `Nat` and unsigned types must fit their range, `Bool` must be `0` or `1`, and each `{ x: T | pred }` refinement is evaluated in checked `i128` arithmetic. This closes `ADR-030` assumption 1 for Wasm exports.
  4. **ABI.** Integers cross as `i64`, `Bool` as `i32`, `Float` as `f64`. A result that does not fit `i64` (`Int` at `i128` width, large `U64`) traps instead of truncating.
  5. **TCB.** The emitted user module stays under `#[forbid(unsafe_code)]`. The glue's only `unsafe` tokens are one `unsafe extern "C"` block (items declared `safe fn`, since scalar-only imports cannot break memory safety) and the `#[unsafe(export_name)]` attributes.
  - Signatures the glue cannot validate fail the build: non-scalar types, refinements on non-integers, refinements mentioning other parameters or using operators beyond `+ - *`, comparisons and boolean connectives, grade-0 parameters, and `secret` results (which must be `declassify_ct`-ed explicitly).
  - Validated by `examples/wasm_host_life.qme`, executed under `wasmi` against an independent reference, a hostile caller, and a host that lies about an import's result (`crates/qme-harness/tests/wasm_host_interface.rs`), on both `std` and `#![no_std]` profiles.
  - Alternatives rejected: a linear-memory buffer ABI first (needs `unsafe` pointer glue and a layout contract before anything is usable); trusting the host's values (silently voids refinement-derived facts).
- **Assumptions / Backtrack Triggers:**
  1. State lives in the host for now (the example keeps its grid there and reads it through imports). Module-held state across calls, and passing arrays or structs, are the next increments.
  2. `secret` values passed as arguments to an import leave the module unaudited; `extern fn` parameters are not yet checked for secrecy.
  3. `i64` parameters require `BigInt` on the JavaScript side. Trigger to add an `i32`/`f64` convenience ABI: the browser demos find that awkward.
  4. `wasmi` (pure Rust) is a dev-dependency of `qme-harness` only, built with `portable-dispatch` because its tail-call dispatch overflows the stack in unoptimised builds.
- **Backtrack / Migration Path:**
  - Strictly additive: without `--export`, `qme_entry` builds and `ExternLinkage::TestDouble` behave as before.

---

## ADR-033: Layout-Robust Gate 3 Sieve Measurement (Best-of-Layouts on Both Sides)
- **Decision ID & Status:** `ADR-033` — **Accepted (Reversible)**
- **Context & Tradeoff:** Gate 3's `runtime_vs_rust_ratio` compares one QME binary against one hand-written Rust binary on a ~13 ms sieve loop. On some x86-64 CPUs that loop is bimodal with code alignment: instruction-for-instruction identical hot loops measured `13.3 ms` or `20–21 ms`, and which binary was slow flipped with unrelated edits to either side (changing only the harness's counting loop flipped the Rust baseline from slow to fast and QME from fast to slow). Observed single-layout ratios for the same emitted sieve: `0.598x` and `1.008x` in CI, `1.34x` in a CI benchmark, `1.52x` and `0.65x` locally. The frozen `1.05x` threshold was therefore being decided by layout luck, in either direction. No single alignment flag fixed every binary (`-x86-branches-within-32B-boundaries` and `-align-loops=64` each repaired some), and the root micro-architectural cause was not pinned down without hardware counters.
  - **Resolution:** `gate3.rs` builds and times **both** sides under three layouts (default, `-align-loops=64`, `-x86-branches-within-32B-boundaries`) and represents each side by its fastest variant's median. The frozen threshold in `benchmarks/frozen/benchmark_targets.toml` is unchanged. Measured after the change: `0.994x–1.003x` across runs on the CPU that produced `1.52x`.
  - Alternative rejected: applying one flag to both sides (still bimodal for some binaries); leaving it (random red or green).
- **Assumptions / Backtrack Triggers:**
  1. Taking each side's best layout measures code quality, not alignment; it cannot hide a real codegen regression, which slows every layout.
  2. `native_codegen_bench` still measures a single layout and can show the same artifact in its informational `vs unchecked` column.
  3. Trigger to revisit: hardware counters identify the cause, or a workload less sensitive to alignment replaces the sieve.
- **Backtrack / Migration Path:**
  - Reducing `SIEVE_LAYOUT_VARIANTS` to the default layout restores the previous single-layout measurement.

---

## ADR-034: Flow-Sensitive OxCaml Uniqueness, Borrowing, 3-Axis Submoding, Mode Crossing, & Cited Literature Soundness Closure
- **Decision ID & Status:** `ADR-034` — **Accepted (Implemented in `checker.rs`, 85/85 `.qme` Suite + 10/10 Dedicated OxCaml/Literature Integration Tests; Follow-Up `checker/` Modularization Queued)**
- **Context & Tradeoff:** Auditing `crates/qme-core/src/lang/checker.rs` against the OxCaml Uniqueness & Modes Reference (`https://oxcaml.org/documentation/uniqueness/reference/`, `https://oxcaml.org/documentation/modes/reference/`, Lorenzen et al. ICFP 2024, Peters et al. 2026) and QME's other cited literature pillars revealed that `unique` had only been enforced for same-call aliasing and `set_inplace` receivers, leaving sequential double-unique moves, post-aliasing mutation, field-level projection trees, 3-axis submoding, `Cap<E>` escape, `LinearOneShot` handler clause purity, `Expr::Thunk` parity, and `zoom` `once` anti-laundering unenforced. To avoid file-split merge conflicts with PR `#14` (`claude/optimistic-gates-nxkvuh`, now merged), all fixes landed directly in `checker.rs` first, with a planned follow-up PR splitting `checker.rs` into domain submodules (`checker/{oxcaml_modes,effects_cfl,fire_triangle,smt_refinements,zoom,types,...}.rs`):
  1. **OxCaml Uniqueness + Borrowing + Mode Crossing (`UniquenessState`, `check_submode`, `apply_path_uniqueness_use`):**
     - Tracks per-binding and per-field projection trees (`FreshUnique`, `Aliased(Span)`, `Consumed(Span)`, `PartialFields(BTreeMap<String, UniquenessState>)`) with OxCaml's dual MAY-consume/MAY-alias branch join across `if`/`else` and `match`, syntactic alias tracking for immutable `unique` renames (`let x = r`), independent element modes when matching tuple literals `match (u, a)`, loop outer-unique consumption rejection without reassignment, and `once`-closure consumption of captured `unique` bindings.
     - Implements **OxCaml Borrowing**: passing a `unique` binding to a `local` (`aliased, many, local`) parameter borrows read-only access without escaping, allowing multiple simultaneous `local` borrows (`fe25519_mul(radix, a, a)`) and restoring `FreshUnique` to the caller upon return, while passing to a `global` `aliased` parameter permanently downgrades the binding to `Aliased` (two-phase initialization).
     - Enforces full 3-axis `T-SubMode` (`unique <= aliased`, `many <= once`, `global <= local`) across `let`, `assign`, `field_assign`, `index_assign`, `call`, `return`, and `enum` constructors, plus immediate scalar & C-like unit-enum mode crossing (nominal structs and heap containers never cross).
     - Updated 18 existing `.qme` examples whose read-only helper parameters were previously mis-annotated `unique` to honest OxCaml `local` borrows (and explicit `Array::clone` only where an in-place mutator is intentionally invoked inside a comparison loop).
  2. **Effekt (OOPSLA 2020) & Blaze (POPL 2026) Second-Class `Cap<E>` Capability Secrecy (`E-Cap-Escape`):**
     - `Cap<E>` parameters and `provide`-bound capabilities are intrinsically `Locality::Local` and cannot escape into `global` returns, assignments, enums, structs, tuples, closures, `lazy`, or `thunk` values while remaining freely passable downward to helpers and `local` closures.
  3. **`F°_eff` Control-Flow Linearity (POPL 2024; Tang et al. Met) Handler-Clause Purity (`E-CFL-Violation`):**
     - `LinearOneShot` handler clauses are statically prevented from invoking unhandled `AbortiveOneShot` or `Multishot` effects that could abort or duplicate their exact-once resumption.
  4. **CBPV Fire Triangle (Levy 1999; Pédrot & Tabareau POPL 2020) `Expr::Thunk` Parity:**
     - `Expr::Thunk` now shares full `Prop_0`/`Obs_0` Fire Triangle enforcement, `SmtFactEnv` invalidation, capture mode checks, and `Cap<E>` secrecy with `Expr::Lazy` and `Expr::Closure`.
  5. **Semantic Zoom Anti-Laundering (`E-Zoom-OnceCollapse`):**
     - `check_zoom` cross-checks `collapse mode x: low_mode -> high_mode` against the actual declared mode/grade of `x` in `fn_meta.bindings`, blocking `unique -> pure` claims from laundering a `1 once` binding.
- **Assumptions / Backtrack Triggers:**
  1. Nominal `struct` types (even scalar-only ones like `struct Token { id: Int }`) intentionally do NOT cross uniqueness or locality so user-defined handles and region-borrowed records remain sound under both axes; immediate register primitives (`Unit`, `Bool`, `Int`, `Nat`, `Float`, `U8`/`U32`/`U64`/`I64`/`Usize`, `Char`) and C-like unit-variant enums cross both axes.
  2. Follow up with the pure refactor PR decomposing `checker.rs` into literature-aligned submodules (`checker/mod.rs` + domain modules) with zero behavioral change.
- **Backtrack / Migration Path:**
  - All changes are strictly additive static soundness checks in `qme-core::lang::checker`; `specs/SHA256SUMS` (`7/7 OK`), runtime/codegen ABIs, and `ADR-029` safe Rust optimizations remain unchanged.


---

## ADR-035: Implicit State Machines Made Explicit (LSP Lifecycle, Example Selectors, Channel Driver, Gate 2 Retry)
- **Decision ID & Status:** `ADR-035` — **Accepted (Reversible)**
- **Context & Tradeoff:** A scan for state encoded in integers, booleans and counters found nine candidates. Seven are resolved here; behaviour is unchanged except where stated.
  1. **Language-server lifecycle (`lsp.rs`) — behaviour change.** Three booleans (`initialized` was written but never read) became one `Lifecycle` enum enforced at the top of `handle_message`. The server previously answered requests before `initialize` and after `shutdown`; it now returns `-32002` (ServerNotInitialized) and `-32600` (InvalidRequest) respectively, drops stray notifications, and honours `exit` in every state. Still open: `exit` without a prior `shutdown` exits successfully, where the protocol asks for exit code `1`.
  2. **`examples/roaring_bitmap.qme`:** the integer tag in element 0 of a flat array became `enum Container { ArrayC, BitmapC, RunC }` carrying only its own payload; 13 tag branches and the `2 +` offsets are gone. The file grew from 566 to 603 lines (per-variant helpers) and SMT discharges fell from 43 to 23.
  3. **`examples/async_channel_l3.qme`:** the batch driver's `turn` counter, `tx_closed`/`eof_seen` flags and integer action tag became `enum DriverTurn { Producer, Consumer, Done }` with each `FiberAction` handled in its own arm. The driver is outside the counted L0 region; the zoom ratio (`29.38x`), 51 SMT discharges and badges are unchanged.
  4. **`examples/{ntt_kyber,graph_semiring,scan_and_bitonic,tree_layout_poly}.qme`:** integer selectors became `Reduction`, `Semiring`, `Monoid` and `TreeLayout`. `Reduction`'s variants carry their own constants, replacing three mode-dependent parameters. `poly_mul_ntt` keeps an integer mode at its public entry (refined to `0..=2`, decoded once) because the Wasm benchmark calls it that way.
  5. **`examples/blood_json_parser.qme`:** magic byte values and stack frame kinds became `comptime` constants that fold back to the same literals; the compiled parser function is unchanged.
  6. **Gate 2 `--work-gib` retry (`gate2.rs`)** returns one `WorkGibRetryOutcome` instead of driving the loop with two booleans; **CLI flag parsing (`main.rs`)** shares one `flag_value` helper across 20 sites. Messages and exit codes are unchanged.
  - No speed-up was measured for any of these; none was claimed.
- **Assumptions / Backtrack Triggers:**
  1. `<<` wrapped silently in compiled code: `roaring_bitmap.qme` computes `1 << 64` at the default 64-bit width and printed `(true, false, true)` where the evaluator prints `(true, true, true)`. Fixed in the following change (shifts now trap; see `ADR-030` assumption 2).
  2. `qme check` does not enforce exhaustiveness for tuple matches over enums (`match (a, b)`); only `rustc` rejects a missing arm.
  3. `blood_json_parser.qme` benchmarks at about `1.29x` hand-written Rust, against the `0.95x–1.07x` recorded in `ADR-026`. No test asserts it; the cause is unconfirmed.
  4. Deferred: the checker's `Binding` lifecycle flags and its parallel scope stacks (candidates 6 and 7), which touch the soundness core and need their own change.
  5. Items 1–3 above were found by this work rather than assumed; 2 and 3 remain open. Trigger to revisit the enum conversions: a measured slowdown in any converted example.
- **Backtrack / Migration Path:**
  - Each item is an independent, behaviour-preserving edit (the LSP change excepted) and can be reverted file by file.

---

## ADR-036: Upstream Conformance Suites for the Examples (and What They Found)
- **Decision ID & Status:** `ADR-036` — **Accepted (Reversible)**
- **Context & Tradeoff:** The example programs that reimplement a known library or standard were tested only against in-repo oracles. Each now also runs its upstream's own tests or official vectors (`crates/qme-core/tests/upstream_*.rs`, data under `tests/upstream/`), and the example was extended or fixed until they pass. Upstream crates are dev-dependencies of `qme-core` only (`roaring`, `aes`, `strsim`, `serde_json`, existing `curve25519-dalek`).
  1. **`roaring_bitmap.qme` vs `roaring` 0.12.0:** 214 tests ported (222 of the 225 non-treemap upstream tests), all passing, results cross-checked against the crate. The example grew from a single 256-value container with four operations to a multi-container 32-bit bitmap with insert/remove, range operations, xor/and-not, subset/disjoint, rank/select, iterators and the portable serialization format. Not applicable: the 64-bit treemap tests (132) and three tests of Rust-specific plumbing.
  2. **`aes256_consttime.qme` vs NIST and RustCrypto `aes` 0.9.4:** FIPS-197 C.3, AESAVS GFSbox/KeySbox/VarKey/VarTxt/MMT (256-bit, both directions), 1,284 NESSIE vectors and the crate's six round-function tests all pass. Encryption needed no fix; table-free, branch-free decryption was added. The AESAVS files come from a GitHub mirror (`pyca/cryptography`) and are cross-checked against the `aes` crate. Not run: Monte Carlo tests.
  3. **`blood_json_parser.qme` vs JSONTestSuite (`1ef36fa`):** the parser wrongly accepted 69 of 188 must-reject inputs (commas, colons, leading zeros, malformed numbers, control characters, bad escapes). Now 95/95 accepted and 188/188 rejected. Twelve must-reject files are not valid UTF-8 and are rejected before reaching the parser.
  4. **`fe25519_mul.qme` vs `curve25519-dalek` 4.1.4:** all 12 field tests pass on three limb layouts; 14 operations added (add, sub, neg, square-twice, `p58` power, sqrt-ratio, byte encode/decode, constant-time equality/select, conditional negate, batch inversion).
  5. **`edit_distance_dp.qme` vs `strsim` 0.11.1:** all Levenshtein tests pass unchanged.
  6. **`pdqsort_inplace_slices.qme` vs the Rust standard library's `sort_unstable` tests:** the 38 applicable tests pass. Fixed: deep recursion that overflowed the evaluator's stack; the sort now recurses into the smaller side and falls back to heapsort on adversarial input.
  7. **`ntt_kyber.qme` vs the Kyber reference:** fixed wrong results from `poly_mul_ntt` for larger primes (reduction constants were fixed-size). Kyber's own 7-layer NTT, inverse and base multiplication were added and match a Rust re-implementation of the reference with the official `zetas` table. This is not FIPS 203 conformance: the KEM itself is not implemented.
  - **JSON benchmark baseline:** the hand-written Rust parser in `JSON_BENCH` was lenient, so after item 3 it no longer did the same work. It is replaced by a strict validator (`tests/upstream/json/rust_strict_baseline.rs`) that a test requires to agree with the QME parser on every suite file. Ratio: about `0.88x` (QME faster); against the old lenient baseline the strict QME parser read about `1.2x`.
- **Assumptions / Backtrack Triggers:**
  1. Constant-time claims for the new AES and field operations are by construction (no data-dependent branches or indices); the examples carry no `secret` annotations. One test annotates an in-memory copy of the AES example with every array `secret` and requires the checker to accept it. Nothing was timing-tested.
  2. The new test files add about four minutes to a debug test run (AES about two minutes, roaring about one). Trigger to revisit: CI time becomes a problem.
  3. `wasm-bench` and `native_codegen_bench` compare whole examples against hand-written Rust baselines that lack the newly added functions, so their size and instruction-count figures are no longer like for like for `fe25519_mul`, `aes256_consttime`, `ntt_kyber` and `pdqsort`. The combined Wasm ratio moved from `1.095x` to `1.127x` for that reason.
  4. Found and not fixed: `qme check` accepts a closure that captures a `let mut` variable which is assigned afterwards, but the Rust backend then fails to compile it (borrow conflict); a scalar bound from a `match` on a `local` enum is treated as `local` and cannot be returned (worked around with `len + 0` in `roaring_bitmap.qme`); a type-level length named like a loop variable produces false bounds errors; the evaluator overflows its stack at a recursion depth between 80 and 160; Cranelift cannot run the enum-converted examples.
- **Backtrack / Migration Path:**
  - Each suite is an independent test file plus additions to one example; removing a suite does not affect the others. Existing function signatures in the examples are unchanged.

---

## ADR-037: Six Defects From the Upstream-Suite Work Fixed (Evaluator Depth, Closure Capture, Dead Code, Payload Locality, Return-Type Lengths, Exhaustiveness)
- **Decision ID & Status:** `ADR-037` — **Accepted (Reversible)**
- **Context & Tradeoff:** `ADR-036` and `ADR-035` listed defects found and left open. They are fixed here; each has regression tests in `crates/qme-core/tests/regressions_adr037.rs`, including the case that must still be rejected where a rule was loosened.
  1. **Evaluator recursion.** Deep recursion aborted the process (stack overflow at depth 80–160 on a test thread). Evaluation now runs on its own 1 GiB-reserved stack and nested `.qme` calls are bounded by `MAX_EVAL_CALL_DEPTH` (4096 native, 64 on `wasm32`, which has no thread to move to); exceeding it is an ordinary evaluation error.
  2. **Closure capture (Rust backend).** A closure captures values, which is what the evaluator implements; the backend captured by reference, so assigning to a captured `let mut` afterwards failed to compile. Closures are now emitted as `move` closures (scalars and references copied in, owned aggregates re-bound as a shared reference at creation). Closures that write an outer variable, or capture something outside that scheme, keep the previous form.
  3. **Dead code after `return` (Rust backend).** The `let x = e; return x;` peephole dropped `x` while later, unreachable statements still named it. Statements after an unconditional `return` in a block are no longer emitted.
  4. **Scalar payloads of a `local` enum.** A scalar bound by a `match` arm inherited the scrutinee's locality and could not be stored in the result. It now crosses locality, as indexing an array of scalars already did (`ADR-034`); aggregate payloads still cannot escape. The `len + 0` workaround in `roaring_bitmap.qme` is removed.
  5. **Array lengths in return types.** `fn zeros(w: Nat) -> Array<Int, w>` gave the caller a value typed `Array<Int, w>`, read against the caller's own `w`. The length is now rewritten to the call argument when that is a literal or an immutable variable, and dropped (unknown) otherwise.
  6. **Exhaustiveness.** Only the outermost constructor was examined, so `match (a, b)` over two enums passed with combinations missing, and `Some(true)`/`Some(false)` was wrongly rejected. `lang/exhaustive.rs` implements the standard pattern-matrix check and reports an uncovered example.
  - Also: the language server now reports `exit` without a prior `shutdown` as a failure (exit code 1), per LSP 3.17.
- **Assumptions / Backtrack Triggers:**
  1. Item 6 is stricter than before; a program that relied on the gap now needs a catch-all arm. All 85 examples pass unchanged.
  2. Item 2 changes the emitted form of most closures. Trigger to revisit: a benchmark regression traced to `move` capture.
  3. Item 5 handles lengths built from literals, parameters and binary operators; anything else is dropped to unknown, which costs a static bounds proof, not soundness.
  4. Not addressed: Cranelift does not lower structs or enums (`ADR-026`, a stated limit rather than a defect), so it cannot run the enum-based examples; and the Rust backend passes some read-only aggregates by value.
- **Backtrack / Migration Path:**
  - The six changes are independent: `eval.rs` (1), `codegen_rust.rs` (2, 3), `checker.rs` (4, 5), `lang/exhaustive.rs` plus one call site (6).

---

## ADR-038: Structs and Non-Recursive Enums in the Cranelift Backend
- **Decision ID & Status:** `ADR-038` — **Accepted (Reversible)**
- **Context & Tradeoff:** The Cranelift backend lowered scalars, arrays and tuples only (`ADR-026`), so the examples converted to enum selectors in `ADR-035` no longer ran on it. It now lowers `struct` and `enum` declarations directly from the AST, as it does everything else:
  1. **Representation.** A struct or enum value is a flat sequence of scalars, exactly like a tuple (`ClType::Nominal`): a struct's fields in declaration order; an enum's tag (the variant's index) followed by the fields of every variant. Only the active variant's fields are meaningful; the others hold zero or a null array pointer that is never dereferenced. Values live in SSA variables and cross calls like tuples (in registers, or through the existing hidden return pointer).
  2. **Operations.** Struct literals (including `{ ..base, f: v }`), field reads, field assignment, enum constructors, and `match` with wildcard, variable, literal, tuple, struct and enum patterns, nested, with guards. Arms are tested in order; the checker's exhaustiveness proof (`ADR-037`) makes falling past the last arm unreachable (a trap).
  3. **Generics.** `Pair<A, B>` and `Maybe<T>` are instantiated from the type at the use site (an annotation, parameter or return type).
  4. **Arrays.** Arrays of structs, enums and tuples store each element inline, field by field, each scalar aligned to its size. (Tuple elements were previously sized as 8 bytes regardless of content.)
  - Tests: `crates/qme-harness/tests/cranelift_structs_enums.rs` requires Cranelift to print what the evaluator computes at 64-bit and 128-bit widths with leak checking enabled, and runs `scan_and_bitonic`, `tree_layout_poly`, `graph_semiring`, `ntt_kyber`, `clbg_binary_trees_arena` and `ct_secret_audit`.
  - Alternative considered: lowering from the shared MIR added on `main`. The Cranelift backend does not consume the MIR yet; moving it is a separate change.
- **Assumptions / Backtrack Triggers:**
  1. Rejected with an explicit error, not lowered: recursive types (`fbip_rbtree.qme`; they need boxing and an ownership story for the arena allocator), arrays whose elements contain arrays (`roaring_bitmap.qme`; the scope-release bookkeeping tracks only top-level array pointers), generic functions (`generic_collections.qme`), and printing a struct or enum returned by the entry function.
  2. An enum costs the sum of its variants' fields, not the largest. Trigger to revisit: an enum with many large variants on a hot path.
  3. Found while testing, not fixed: the Rust backend emits an `Int`-typed literal for an enum field declared `U8` (`Cell::Tagged(3, 100)` fails in `rustc`).
- **Backtrack / Migration Path:**
  - Additive: programs without structs or enums lower as before, apart from the corrected size of tuple array elements.

## ADR-039: Names in a Signature Belong to That Signature
- **Decision ID & Status:** `ADR-039` — **Accepted (Reversible)**
- **Context & Tradeoff:** A refinement that named a callee's parameter was read in the caller's scope (issue #25), so `g(4, 9)` could pass against the caller's own `len = 100`, and a result `{ v: Int | v >= lo }` became a false fact about the caller's `lo`. `instantiate_type` now restates the whole signature at each function call and effect operation:
  1. **Parameter types are obligations.** A linear argument is substituted for its parameter, simultaneously and without capture. Any other argument becomes a symbol no program can spell (`len@`), known only by its type.
  2. **Result types are facts.** Only literals and immutable variables are substituted. A predicate about any other argument is dropped. This extends the array-length rule of `ADR-037` item 5.
  3. **Function values have no parameter names.** A closure or named function used as a value hides them, so calling it with a refinement between its parameters is rejected.
  4. **Undefined names.** A refinement may mention only names bound before it, otherwise `E-Scope-Unknown`. An unbound array length (`Array<Int, n>`) still means "some length".
  - Tests: `crates/qme-core/tests/signature_scope.rs`, `examples/adversarial/46`–`48`.
- **Assumptions / Backtrack Triggers:**
  1. Stricter than before: a constant length argument must match the array's constant length, and struct fields cannot refine each other.
  2. Item 3 rejects some valid calls. Trigger to revisit: a real program that needs dependent closures.
- **Backtrack / Migration Path:**
  - Confined to `checker.rs`; no syntax or codegen change.

---

## ADR-040: A Variable Is Its Binder, Not Its Name
- **Decision ID & Status:** `ADR-040` — **Accepted (Reversible)**
- **Context & Tradeoff:** Types, solver facts and the environment all refer to variables by name, so a second binder with the same name changed what existing types meant (issue #28, cause 1). `lang/binders.rs` now gives every local binder in a function a distinct name before checking, so equal names mean equal variables:
  1. **Renaming.** A binder that reuses a name gets a suffix the lexer rejects. Diagnostics, recorded bindings and overflow keys show the source name. Evaluation and codegen still use the original AST.
  2. **Solver symbols.** The symbol for a refined value (`__qme_ref_v`) carries the same mark, so no program can spell it.
  3. **Field types are closed.** In `struct S { buf: Array<Int, cap>, cap: Nat }`, `cap` used to be captured by any local `cap` where the field was read. A struct or enum field now forgets a length it cannot resolve.
  - Alternative considered: carry binding ids through `LinearExpr` and `SmtFactEnv`. Same guarantee, but every site that handles a name must be right, not just one pass.
  - Tests: renaming every local leaves the checker's report unchanged on every example (`lang/binders.rs`); `crates/qme-core/tests/binder_identity.rs`; `examples/adversarial/49`–`51`.
- **Assumptions / Backtrack Triggers:**
  1. Stricter than before: rebinding a name no longer hides an unconsumed linear value.
  2. `async_channel_l3.qme` reports 50 SMT discharges, not 51. The lost one proved an index against a local `cap` that had captured the field's length. Trigger to revisit: dependent field types (`ch.buf : Array<Int, ch.cap>`) would prove it properly.
  3. Not addressed: argument evaluation order (`ADR-041`) and handler clause types (issue #28, cause 3).
- **Backtrack / Migration Path:**
  - One pass and one call site; no syntax, evaluation or codegen change.

---

## ADR-041: Types and Operands Mention Only Values
- **Decision ID & Status:** `ADR-041` — **Accepted (Reversible)**
- **Context & Tradeoff:** The calculus lets types range over pure values, but the checker also let them mention a `let mut`, so an assignment changed what a type or an earlier operand meant (issue #28, cause 2). After `ADR-040`'s renaming, `lang/values.rs` names the value instead. The checker sees the left side as the right:
  - `let i: { v: Int | v >= m } = 1` becomes `let m' = m; let i: { v: Int | v >= m' } = 1`
  - `g(n, { n = 5; 1 })` becomes `{ let n' = n; g(n', { n = 5; 1 }) }`
  1. **Operands** are named only when a later one may assign what they read, directly or through a call that runs a handler or closure. Evaluation order is kept.
  2. **Signatures** mean the parameters as passed. A body that assigns a parameter its signature mentions gets a copy.
  3. **Assignment starts a new version.** Facts about the old value are kept under a new name instead of deleted.
  4. **Short circuits.** The right side of `&&` and `||` may not run, so what it assigns is unknown afterwards, and what it consumes does not count as consumed.
  - Evaluation and codegen still use the original AST. Error messages show source text.
  - Alternative considered: convert every function to A-normal form. Same guarantee, but it would rename operands in every program to fix the few that need it.
  - Tests: `crates/qme-core/tests/value_restriction.rs` runs every accepted program from a small grammar and checks its contracts; `examples/adversarial/52`–`54`.
- **Assumptions / Backtrack Triggers:**
  1. Naming an operand binds it with `let`, so a linear operand before a conflicting one may be rejected. Trigger to revisit: a real program that needs it.
  2. Not addressed: refinements inside tuple, function and handler clause types are not compared (issue #28, cause 3).
- **Backtrack / Migration Path:**
  - One pass, one solver operation and the `&&`/`||` case in `checker.rs`; no syntax, evaluation or codegen change.

---

## ADR-042: One Dependent Subtyping Judgment
- **Decision ID & Status:** `ADR-042` — **Accepted (Reversible)**
- **Context & Tradeoff:** The spec had submoding but no subtyping, and the checker compared types with refinements erased and with effects, modes, grades and secrecy inside function types ignored. `Array<Int>` passed as `Array<{v >= 100}>`, `fn(Int) -> Int ! IO` as `fn(Int) -> Int`, and `Nat` as `U8` (issue #28, cause 3). Spec §5.4 now defines `A <: B`, and `lang/subtype.rs` implements it.
  - The module is pure. It returns a mismatch or the queries left to prove, so it cannot read "unknown" as "yes". Equal types need no query.
  - Every use of a value goes through it (`T-Sub`), as do branches (including those of a final `if`) and array elements (`T-Join`) and handler clauses (`T-Clause`). The old comparison remains for inference and operators.
  - A function name used as a value used to have no type, so nothing about it was checked. It now has its declared type. A closure that performs `IO` says so in its type, and calling a function variable with `IO` needs `! IO`.
  - Components carry their mode, so a shared array cannot become `unique` by passing through a tuple, array or `Box`. A type argument keeps its mode too, except that a generic function borrows arguments of type `T`.
  - **Trade-offs taken:**

    | Choice | Gain | Cost |
    |---|---|---|
    | A length that names nothing in scope (`Array<T, cap>`) means "some length" | 210 uses in `examples/` keep working | It claims nothing, so a misspelled length is not reported. Indexing is still bounds-checked at run time |
    | An array of unknown length is rejected where a length is expected | No false static length | 10 examples had such annotations. Most now say `Array<Int>`; one, `BitmapC`'s 4 words, was false |
    | Proofs live in `proofs/CoreQME/Subtyping.lean`, outside the frozen challenge | Nothing frozen is re-frozen | The comparator does not pin the theorem statements yet |
    | Unknown, timeout and non-linear queries reject | Sound | Some true programs need a simpler refinement |
    | `I64` and `Int` are interchangeable | Matches the default 64-bit `Int` | With `--int-width i128`, `I64` is not range-checked |
    | A clause's result annotation must equal the operation's | `resume` and `perform` agree | A tighter annotation is rejected |
    | Inferred type arguments keep no refinement, as before | Simple inference | `apply(f, x)` with a refined parameter needs a non-generic wrapper |
    | A comptime call in a length equals only the same call | Checking stays before folding | Write the number, or the same call on both sides |
    | Differing refinements are dropped when a join has no expected type | No disjunctive types | Annotate the binding to keep one |
  - Alternative considered: fix each hole in the old comparison. It had 20 call sites and no statement of what it should accept.
  - Tests: `lang/subtype.rs` compares the judgment with inclusion of value sets; `crates/qme-core/tests/subtyping.rs`; `examples/adversarial/55`–`71`.
- **Assumptions / Backtrack Triggers:**
  1. Arrays are covariant because passing a `unique` array consumes it. Trigger to revisit: a mutable borrow that returns the array, which would need invariance.
  2. Lengths should become real implicit parameters. Trigger: a program that needs `f(xs: Array<T, n>) -> Array<T, n>` to keep `n`.
  3. Not addressed: arithmetic on fixed-width integers keeps the operand type without a range proof (`U8` `255 + 1` is a `U8` holding 256). Upper bounds of these types are therefore never used as facts about a value.
  4. `async_channel_l3.qme` reports 44 SMT discharges, not 50. The other 6 proved indices against a length of `ch.buf` that nothing established. Dependent field types (`ADR-040`) would prove them.
  5. Not addressed: `Lazy<T>` has no effect row, so forcing a thunk someone else built can perform `IO` its type does not mention.
  6. S-Secret was enforced for components only. `ADR-043` covers whole values.
- **Backtrack / Migration Path:**
  - One module, its callers in `checker.rs`, and one additive spec section. No syntax, evaluation or codegen change; emitted Rust for every example is byte-identical.

---

## ADR-043: `secret` Is Part of the Type
- **Decision ID & Status:** `ADR-043` — **Accepted (Reversible)**
- **Context & Tradeoff:** Secrecy was taint on variables inside one function (`ADR-018`), separate from types. A `secret Int` could be passed to an `Int` parameter and branched on there, and reading a field, element or payload declared `secret` gave a public value (issue #33). Now a value is secret exactly when its type says so, and S-Secret (spec §5.4) applies to whole values: a secret goes only where `secret` is declared. Otherwise the checker reports `E-CT-SecretFlow`.
  - It is checked where `T-Sub` is, so it covers arguments, results, fields, closures, effect operations, handler clauses, `resume` and `extern fn`. Builtins that show an argument through output, a length or a loop count take it as public.
  - A call's result is as secret as the function declares, not as secret as its arguments, because the function's own check enforces that. `declassify_ct` is still the only way out.
  - The length of an array is public, so `secret Array<A>` and `Array<secret A>` are the same type.
  - Calling a name that is both a local variable and a function is an error (`E-Scope-Ambiguous`). It was checked against the function, but the local closure ran, so a secret could reach a closure with a public parameter.
  - **Trade-offs taken:**

    | Choice | Gain | Cost |
    |---|---|---|
    | Parameters are marked `secret`; functions are not polymorphic in secrecy | No new syntax, and the signature shows who handles secrets | A helper used on public data too has a `secret` result, which needs `declassify_ct` |
    | `T` may stand for a `secret` type | `id(key)` and generic containers work | matching a `T` against a literal counts as a branch on a secret, and `==` on a `T` is rejected (`ADR-044`) |
    | Locals need no annotation | `let x: Int = key;` is still accepted, and `x` is secret | The annotation does not show it |
    | A variable that becomes secret inside a loop must be declared `secret` | One pass over the body is enough | `let mut acc = 0` needs `let mut acc: secret Int = 0` |
  - Alternative considered: secrecy-polymorphic functions. They can be added later without rejecting anything accepted now.
  - Tests: `crates/qme-core/tests/secrecy.rs` crosses every route to a local with every use that leaks it; `examples/adversarial/72`–`74`.
- **Assumptions / Backtrack Triggers:**
  1. Trigger to revisit: helpers duplicated for public and secret data. Add secrecy polymorphism.
  2. Not addressed: `&&` and `||` skip their right side depending on a secret left side (issue #37).
  3. Not mechanized. `subtyping_sound` does not cover secrecy, and non-interference is tested, not proved.
- **Backtrack / Migration Path:**
  - Checker only. No syntax, evaluation or codegen change.

---

## ADR-044: Comparing Secrets Without Stopping Early
- **Decision ID & Status:** `ADR-044` — **Accepted (Reversible)**
- **Context & Tradeoff:** `str_eq`, and `==` on strings, tuples, arrays and structs, compile to Rust comparisons that stop at the first difference. Their running time shows how much of a guess matches a `secret` (issue #38). They now report `E-CT-VarTimeOp` if either side holds a secret. `==` on integers and `Bool` is one machine operation, and stays allowed.
  - The new builtin `ct_eq(a, b)` reads every element, combines the differences with `|`, and tests the result once. The result is `secret` if either side is.
  - In Rust the combined difference goes through `core::hint::black_box`. The optimizer must produce its exact value, so it cannot stop early. The Cranelift backend branches only on lengths. The evaluator makes no timing promise.
  - **Trade-offs taken:**

    | Choice | Gain | Cost |
    |---|---|---|
    | Lengths are public, for strings too | Same contract as Go's `subtle.ConstantTimeCompare` | A secret whose length matters must be padded or hashed first |
    | `==` on a type parameter `T` is rejected | `T` may stand for `secret String` | Generic code cannot compare two `T`s |
    | Both sides must have the same type (`Int` and `Nat` count as one) | No conversion can drop bits | `ct_eq(byte, 7)` is rejected; `byte == 7` is allowed |
    | No structs, enums or floats | No generated code per type; enums have no comparison without a branch | For a struct, compare tuples of its fields |
  - Tests: `crates/qme-harness/tests/ct_eq.rs` compares the backends on every single change to short arrays and strings; `crates/qme-core/tests/secrecy.rs`; `examples/adversarial/76`–`77`.
- **Assumptions / Backtrack Triggers:**
  1. `black_box` is documented as best effort. Like the rest of `secret`, this is a source-level guarantee, not one about machine code.
  2. Trigger to revisit: a measured timing difference, or a need for `ct_eq` on structs.
- **Backtrack / Migration Path:**
  - One builtin and two checks. Programs that compare secrets switch to `ct_eq`.

---

## ADR-045: Operations on Integers of Two Types Are Exact
- **Decision ID & Status:** `ADR-045` — **Accepted (Reversible)**
- **Context & Tradeoff:** The checker reasons about integers as mathematical values. Both native backends cast an `Int` down to the fixed width of the other operand, so `256 < b` was true for a `U8` `b` of 7, and a value could break a bound the solver had proved (issue #40). A mixed operation is now computed in a type that holds every value of both operands: `Int` if it does, otherwise 128 bits.
  - Comparisons are exact. Arithmetic still has the fixed-width type (S-Num), and traps only if the exact result does not fit it. `a - b` with a `Nat` of 300 and a `U8` of 200 is 100; it does not trap because 300 is not a `U8`.
  - A shift has the type of its left operand. The checker used to give `nat << byte` the type `U8`, which let 526 pass for a `U8`. Such a result now needs a proof that it fits.
  - A literal takes the type of the other operand only if it is a value of that type, so `byte == 7` still compiles to one narrow comparison.
  - **Trade-offs taken:**

    | Choice | Gain | Cost |
    |---|---|---|
    | Widen instead of trapping when an operand does not fit | Agrees with the evaluator and the solver | `Int` with `U64` or `Usize` needs 128-bit operations |
    | Keep the fixed-width result type | Only shifts change their type | The evaluator gives the exact result where compiled code traps, until issue #34 is settled |
  - Tests: `crates/qme-harness/tests/mixed_width.rs` compares all three backends with exact arithmetic around the limits of every width, in both orders and at both `--int-width`s.
- **Assumptions / Backtrack Triggers:**
  1. Trigger to revisit: issue #34. If a mixed sum becomes an `Int`, the final check goes away.
- **Backtrack / Migration Path:**
  - Code generation only. The Rust emitted for the 32 non-adversarial examples that build is unchanged.

---
