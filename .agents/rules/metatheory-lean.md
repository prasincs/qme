---
trigger: glob
globs: "proofs/**/*.lean, benchmarks/frozen/**/*.lean"
description: Formal metatheory standards for Core-QME Lean 4 proofs, axiom closure, and Gate 2 Doppio export discipline.
---
# Core-QME Mechanized Metatheory Standards (Lean 4)

- **Toolchain & Binder Discipline:** Target `leanprover/lean4:v4.37.0` (matching `specs/axiom_whitelist.toml` and `leanprover/doppio` commit `519cff12133ef034313107a7b46c8822be52f905`). Prefer **locally nameless** or **de Bruijn** binder encodings for substitution, grade-scaling, and mode-splitting lemmas.
- **Zero Unproven Holes:** `sorry`, `Admitted`, `admit`, `assume`, `native_decide` (unless explicitly approved), and custom `axiom` declarations are strictly forbidden in `proofs/`.
- **Axiom Closure Mandate:** Explicitly audit every top-level theorem with `#print axioms`; ONLY `{propext, Quot.sound, Classical.choice}` (or empty constructive core) are permitted.
- **Shared Lemma Factorization:** Factor reusable substitution, QTT semiring, mode-splitting, and ITree/CCR refinement lemmas into `proofs/Lib/` rather than duplicating tactic scripts across files.
- **Never Patch Around Counterexamples:** If a proof goal fails or appears false, inspect the operational semantics, typing rules, or Rust implementation first—never weaken a theorem statement or add a hidden hypothesis to force a proof through.
- **Gate 2 Export Hygiene:** Export target theorems via `lake env leanexport` and verify via `cargo run -p qme-harness -- gate2`, which rejects non-empty `leanexport` stderr, runs comparator/`--compare` against `benchmarks/frozen/challenge.ndjson`, and checks `doppio` (or `con-ron`/`con-leche` on exit `2`/`3` or non-x86-64 hosts).
- **Verbatim Diagnostics:** Always preserve exact `lake`, `lean`, `leanexport`, `doppio`, and comparator stdout/stderr verbatim when reporting failures or delegating to subagents.
