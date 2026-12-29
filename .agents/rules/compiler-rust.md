---
trigger: glob
globs: "crates/**/*.rs, Cargo.toml"
description: Pure-Rust bootstrap workspace engineering, safety, anti-cheat, and TCB isolation rules for Core-QME crates.
---
# Core-QME Pure-Rust Workspace Rules

- **Pure-Rust Bootstrap Discipline:** Keep all compiler, fuzzer, SMT kernel, visualizer, harness, and hook logic inside the single Cargo workspace (`crates/qme-{salsa,core,smt,viz,harness,hooks}`). Do NOT introduce Python scripts, Node.js/TypeScript/React build chains, or C++ FFI where pure Rust exists.
- **`unsafe` Isolation:** `unsafe` blocks are forbidden everywhere in `crates/` EXCEPT inside `crates/qme-core/src/runtime_tcb/` (enforced by `qme-hooks` via `specs/axiom_whitelist.toml`). Any `unsafe` in `runtime_tcb/` requires a `// SAFETY:` invariant comment tied to a mechanized proof obligation.
- **SMT Trust Boundary (`crates/qme-smt`):** `ProofCert` MUST keep private fields constructible ONLY inside `qme_smt::kernel::verify_certificate`. Never trust an unverified `oxiz` `Unsat` verdict; downgrade any unverified/malformed solver output to `SmtVerdict::Unknown(SmtTelemetry)`.
- **Fail-Closed Hook Discipline (`crates/qme-hooks`):** Hook handlers speak strict camelCase protojson over stdin/stdout, trap all panics and IO/parse errors, and ALWAYS exit `0`—returning explicit `{"decision":"deny","reason":"..."}` on any `PreToolUse` failure.
- **Dependency Hygiene:** When wiring `rmcp` (M2), use `default-features = false` (mitigating `RUSTSEC-2026-0543` per `@docs/decisions.md` `ADR-010`). Keep `qme-viz` headless SVG/HTML export free of native GUI/OpenGL headers (`ADR-008`).
- **Verification Before Handoff:** Run `cargo test --workspace` and `cargo clippy --workspace --all-targets` after modifications and preserve exact compiler/test diagnostics verbatim.
