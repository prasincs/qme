---
description: Core-QME universal invariants, Pure-Rust workspace overrides, Three-Gate verification discipline, and M0-M3 roadmap.
---
# Core-QME Engineering & Verification Rules

## Architectural Authority & Pure-Rust Overrides
@docs/research_baseline.md is our immutable architectural baseline. **Pure-Rust Bootstrap Workspace overrides** apply across the entire repository (tracked in @docs/decisions.md):
- **Single Cargo workspace (`crates/qme-*`)** — strictly NO Python scripts, NO Node.js/TypeScript/React build chains, and NO C++ FFI where pure Rust exists.
- **`crates/qme-salsa`**: Content-addressed incremental query engine & definition-hashed `InfoTree` (`salsa`).
- **`crates/qme-core`**: Lexer, bidirectional elaborator, QTT 5-point semiring `{0, 1, Aff, Rel, omega}`, 3-axis OxCaml mode lattice (`unique`/`aliased`, `once`/`many`, `local`/`global`), monoidal effect rows, modal lexical handlers + Control-Flow Linearity (`F°_eff`), CBPV value-restriction, Grade-0 erasure, and Semantic Zoom laws.
- **`crates/qme-smt`**: Tier-1 refinement solver (`oxiz`) isolated behind an independent small Rust proof-checker kernel (unchecked `Unsat` is never trusted).
- **`crates/qme-viz`**: Pure-Rust headless graph engine + deterministic SVG/HTML snapshot exporter paired with dual native/WASM `egui`/`egui_graphs` UI shell.
- **`crates/qme-harness`**: Standalone Three-Gate runner (`gate1`/`gate2`/`gate3`), governance checker, runnable demo, `rmcp` MCP server, and `agent-client-protocol` ACP bridge (replaces baseline `bench/run_autoresearch_bench.py` and `./scripts/run_gate*.sh`).
- **`crates/qme-hooks`**: Compiled fail-closed Antigravity hook CLI invoked by `.agents/hooks.json` (replaces baseline `./scripts/hooks/*.{py,sh}`).
- Workspace configs live at `.agents/hooks.json` and `.agents/mcp_config.json`; `.agents/teamwork/` is gitignored scratch metadata.

## Non-Negotiable Soundness & Anti-Cheat Invariants
1. **Never weaken specifications:** Do not modify frozen files in `specs/` or `benchmarks/frozen/` without an approved `/plan` artifact. Never weaken `requires`/`ensures`, drop liveness badges, or replace real logic with stubs.
2. **Zero unproven holes:** `sorry`, `Admitted`, `admit`, `assume`, unauthorized `axiom`, and `unsafe` outside `crates/qme-core/src/runtime_tcb/` are forbidden. Permitted Lean axioms: `{propext, Quot.sound, Classical.choice}` only.
3. **CBPV Fire Triangle & Grade-0 isolation:** Dependent types and proofs (`Prop_0`) index strictly over pure terminating CBPV values—never effectful computations or `Obs_0`. Universe ordering `Exec <= Prop_0 < Obs_0` guarantees `Obs_0` erases to `()` before MIR and emits only hygienic `TextEdit` rewrites.
4. **Mode duality & colorless async:** Separate past `unique`/`aliased` from future `once`/`many` plus `local`/`global` (no `'a` lifetimes, no `async`/`await` coloring). Statically reject any `once` or `unique` handle live across a multishot resumption, and any `once` handle live across an abortive exit without verified lexical discharge (`defer`).
5. **Verified Semantic Zoom (`L0 <= L1 <= L2 <= L3`):** Every zoom edge carries an explicit liveness badge (`TI < TS < LIVE`, composed by meet), Event-B `witness` terms, Asymmetric Mode Collapse (`unique` collapses freely; `once` preserved unless lexically discharged), context-local handler exclusion, and WET closure.
6. **Gate 2 Doppio guardrails & verbatim diagnostics:** Reject non-empty `leanexport` stderr; run comparator/`--compare` against frozen `challenge.ndjson`; treat `doppio` exit `1` as hard reject and exits `2`/`3` as `con-ron`/`con-leche` fallback or `--work-gib` retry; verify pinned `doppio` SHA-256 and `TracerPid == 0`. Always forward compiler/fuzzer/prover stdout/stderr verbatim.

## Milestones (M0–M3)
- **M0:** 6-crate Pure-Rust workspace, Antigravity governance, fail-closed `qme-hooks`, runnable demo, and **unfrozen** draft `specs/` + `benchmarks/frozen/benchmark_targets.toml` (stop for human review & `/grill-me` before freezing `specs/`).
- **M1:** Lean 4 `v4.37.0` + `doppio`/`con-ron`, Stage B freeze (`metatheory_challenges.lean`, `challenge.ndjson`), `proofs/` metatheory, Gate 1 (`bolero`+`proptest`) & Gate 2 in `qme-harness`.
- **M2:** Full `qme-core`, `qme-salsa`, `qme-smt` (`oxiz` + kernel), `qme-viz` (native+WASM), and `qme-harness` MCP/ACP.
- **M3:** 4-layer cooperative colorless-async bounded channel (`L0..L3`, `LIVE` badge) + 3 Three-Gate autoresearch runs logged to `bench/results.jsonl` and `walkthrough.md`.

## Runnable M0 Test & Demo Commands
- `cargo test --workspace` — run all Pure-Rust workspace unit & integration tests
- `cargo run -p qme-harness -- demo` — live `qme-hooks` fail-closed demos + Core-QME invariant previews + HTML/SVG snapshot
- `cargo run -p qme-harness -- check-governance` — validate rules, skills, agents, hooks, MCP, decisions log, and pre-freeze `specs/`
- `cargo run -p qme-viz -- --demo-html target/m0_demo.html` — export standalone pure-Rust Grade-0 HTML/SVG visualization preview

## Canonical Reference Pointers
- Architectural baseline (immutable): @docs/research_baseline.md
- Decision & Tradeoff Log: @docs/decisions.md
- Core calculus grammar & judgments: @specs/core_qme_calculus.md
- Refinement & Semantic Zoom contract: @specs/semantic_zoom_contract.md
