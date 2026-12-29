---
name: gate2-prove
description: >-
  Executes Core-QME Gate 2 Lean 4 proof building, leanexport .ndjson export, comparator statement verification, and binary-verified leanprover/doppio (with con-ron/con-leche fallback) checking via qme-harness. Use when checking metatheory or semantic zoom proofs in proofs/.
---
# Gate 2: Mechanized Lean 4 & Doppio Proof Verification

## Mandatory Guardrails
All four Gate 2 guardrails from `@specs/core_qme_calculus.md` and `specs/axiom_whitelist.toml` MUST hold:
1. **Reject non-empty `leanexport` stderr** and verify exported `solution.ndjson` against frozen `benchmarks/frozen/challenge.ndjson` via `lake comparator --paranoid` (or `con-ron --compare` / `con-leche --compare`).
2. **Exit-code routing:** `doppio` exit `0` = accepted; exit `1` = hard proof rejection; exit `2` (declined, e.g., numeric name >= 10^19) or exit `3` (table/memory bound) = route to `con-ron`/`con-leche` fallback or retry with tuned `--work-gib N` (never discard valid proofs).
3. **Platform routing:** Run `doppio` on x86-64 Linux; route automatically to `con-ron`/`con-leche` on non-x86-64 hosts (e.g., Apple Silicon macOS) and enforce `doppio` in Linux CI/sandbox gates.
4. **Binary & process integrity:** Verify `sha256(doppio)` matches `specs/axiom_whitelist.toml` (`ad803a392c206e5ace44983dac0fac5e2b6b59371b280e47b41e69c58fa17bfa`) and verify `/proc/self/status` reports `TracerPid: 0` before executing `doppio`.

## Workflow Steps
1. **Build Lean 4 proofs (M1+ when `proofs/` is populated):**
   ```bash
   lake build
   ```
2. **Audit axiom closure & banned tokens:**
   Confirm every top-level theorem prints ONLY a subset of `{propext, Quot.sound, Classical.choice}` under `#print axioms`, with zero `sorry`, `Admitted`, `admit`, `assume`, or custom `axiom`.
3. **Run Gate 2 via the Pure-Rust harness:**
   ```bash
   cargo run -p qme-harness -- gate2
   ```
   During M0 preflight, `gate2` verifies host architecture, `TracerPid == 0`, `specs/axiom_whitelist.toml` pinning, and Lean/Doppio toolchain readiness without faking pass verdicts.
4. **Record Verbatim Receipts:**
   Copy exact `lake`, `leanexport`, `doppio`/`con-ron`, and comparator outputs verbatim into `walkthrough.md`.
