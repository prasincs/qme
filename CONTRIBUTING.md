# Contributing to QME

Thank you for your interest in QME (built over the mechanized Core-QME kernel calculus). QME is an experimental, verification-first systems language repository with strict Pure-Rust, anti-cheat, and Three-Gate verification invariants. Please read these rules before opening a pull request.

---

## 1. Pure-Rust Workspace Rules

- **Single Cargo workspace (`edition = "2024"`, `rust-version = "1.95"`):** All compiler, incremental query engine, SMT kernel, visualizer, CLI/harness, web playground, and hook logic lives in `crates/qme-*`.
- **Zero polyglot build chains:** Do **not** add Python scripts, Node.js/TypeScript/React toolchains, or C++ FFI where pure Rust exists.
- **Strict `#![forbid(unsafe_code)]`:** Every workspace crate enforces `#![forbid(unsafe_code)]`. Any emitted or runtime `unsafe` is strictly isolated to `crates/qme-core/src/runtime_tcb/` (per [`specs/axiom_whitelist.toml`](specs/axiom_whitelist.toml) — currently [`crates/qme-core/src/runtime_tcb/wasm_alloc.rs`](crates/qme-core/src/runtime_tcb/wasm_alloc.rs) for optional `--no-std` Wasm32) and requires explicit `// SAFETY:` invariants on every `unsafe` block and `impl`.
- **SMT trust boundary (`crates/qme-smt`):** `ProofCert` and `ArithProofCert` must only be constructible inside `qme_smt::kernel`. Never trust an unchecked `oxiz` `Unsat` verdict — any unverified or malformed solver output must fail closed to `SmtVerdict::Unknown` (`E-SMT-Unproved`).
- **Zero warnings:** `cargo clippy --workspace --all-targets -- -D warnings` must pass cleanly.

---

## 2. Frozen Specification Discipline (`specs/SHA256SUMS`)

Core-QME freezes its core calculus specifications, axiom whitelist, benchmark thresholds, and Lean challenge signatures in [`specs/SHA256SUMS`](specs/SHA256SUMS) (7 files across `specs/` and `benchmarks/frozen/`):

- **Do NOT modify frozen files** in `specs/` or `benchmarks/frozen/`, or the immutable baseline [`docs/research_baseline.md`](docs/research_baseline.md), without an approved design plan and explicit re-freeze review.
- **Never weaken specifications:** Do not relax `requires`/`ensures` clauses, drop explicit `TI`/`TS`/`LIVE` liveness badges, pad benchmark inputs, or replace real logic with stubs.
- **Record architectural tradeoffs:** Any non-trivial design decision, assumption, or backtrack must be appended to [`docs/decisions.md`](docs/decisions.md) as a numbered `## ADR-NNN` entry containing all four fields checked by `check-governance`:
  - `Decision ID & Status`
  - `Context & Tradeoff`
  - `Assumptions / Backtrack Triggers`
  - `Backtrack / Migration Path`
- **Append-only benchmark provenance:** Never rewrite historical rows in [`bench/results.jsonl`](bench/results.jsonl). If a benchmark methodology improves, append new receipts with distinct commits and document the methodology delta transparently in [`walkthrough.md`](walkthrough.md).

---

## 3. Three-Gate Verification Checklist

Before submitting a PR, verify the relevant gates locally (CI in [`.github/workflows/ci.yml`](.github/workflows/ci.yml) runs all three):

```bash
# 0. Frozen spec integrity & workspace hygiene
sha256sum -c specs/SHA256SUMS
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace
cargo run -p qme-harness -- check-governance
cargo run -p qme-harness -- suite

# 1. Gate 1 — Pure-Rust soundness property fuzzing (bolero + proptest)
cargo run -p qme-harness -- gate1

# 2. Gate 2 — Lean 4 v4.37.0 + AxiomAudit + leanexport + con-ron --compare + pinned doppio
cargo run -p qme-harness -- gate2

# 3. Gate 3 — Systems runtime, cross-module Salsa, Semantic Zoom, & Wasm32 size / 0 B erasure
cargo run --release -p qme-harness -- gate3
cargo run --release -p qme-harness -- wasm-bench
```

### Setting Up Lean 4 + Pinned `doppio` for Gate 2

Gate 2 requires Lean `leanprover/lean4:v4.37.0` (via `elan`) and the SHA-256-pinned `leanprover/doppio` binary (`specs/axiom_whitelist.toml`):

```bash
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain leanprover/lean4:v4.37.0
mkdir -p "$HOME/.cache/core-qme/bin"
curl -sSfL "https://raw.githubusercontent.com/leanprover/doppio/519cff12133ef034313107a7b46c8822be52f905/checker/bin/doppio" \
  -o "$HOME/.cache/core-qme/bin/doppio"
chmod +x "$HOME/.cache/core-qme/bin/doppio"
echo "ad803a392c206e5ace44983dac0fac5e2b6b59371b280e47b41e69c58fa17bfa  $HOME/.cache/core-qme/bin/doppio" | sha256sum -c -
```

### Zero Unproven Holes in `proofs/`

All Lean 4 theorems must:
- Contain **zero** banned tokens (`sorry`, `sorryAx`, `Admitted`, `admit`, `assume`, unauthorized `axiom `, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `@[implemented_by`, `@[extern`, `unsafe `).
- Depend strictly on a subset of `{propext, Quot.sound, Classical.choice}` (audited via `#print axioms` in [`proofs/AxiomAudit.lean`](proofs/AxiomAudit.lean)).
- Export with `0` bytes of `leanexport` stderr, pass `con-ron --compare` against frozen `benchmarks/frozen/challenge.ndjson`, and pass pinned `doppio` with `verdict 0` (`TracerPid == 0`).

---

## 4. Continuous Adversarial Roasting Workflow

Core-QME uses a continuous adversarial roasting discipline to keep soundness and benchmark claims honest:

1. **Attack every new feature:** After implementing a language feature, backend pass, SMT rule, or benchmark, actively try to break it — construct ex-falso SMT proofs, linear handle drops/double-frees, mode-capture leaks across `many`/`Multishot`/`AbortiveOneShot` boundaries, `Obs_0`/`Prop_0` isolation escapes, Cranelift UAF/overflow/trap crashes, or DCE-cheated benchmarks.
2. **Lock every counterexample permanently:**
   - Static soundness breaks belong in [`examples/adversarial/`](examples/adversarial/) (`NN_<descriptive_name>.qme`, verified as must-fail by `qme-harness suite` and `qme test`).
   - Runtime, codegen, SMT, or Cranelift regressions belong in `crates/qme-core/tests/` or `crates/qme-harness/tests/`.
3. **Preserve diagnostics verbatim:** Never silence failing checks or summarize away compiler/fuzzer/prover output. Report exact stdout/stderr, binary sizes, and timing variance honestly.

---

## 5. License

By contributing to Core-QME, you agree that your contributions will be licensed under the [Apache-2.0 License](LICENSE).
