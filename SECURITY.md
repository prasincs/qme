# Security Policy

## Pre-Alpha Status Disclaimer

QME (`v0.1.0`, built over the Core-QME kernel calculus) is an **experimental pre-alpha research language and compiler**. Do **not** use QME in production, safety-critical, or security-sensitive cryptographic deployments without independent auditing and inspection of generated machine code.

---

## Explicit Trusted Computing Base (TCB) Boundary

QME is transparent about what is machine-checked versus what remains inside the Trusted Computing Base:

### Machine-Checked / Independently Verified
- **Calculus & Semantic Zoom Metatheory (`proofs/`):** `71` zero-sorry Lean 4 `v4.37.0` theorems depending strictly on `{propext, Quot.sound, Classical.choice}`, cross-checked via `con-ron --compare` against frozen `benchmarks/frozen/challenge.ndjson` (`35/35` challenge axioms) and SHA-256-pinned `leanprover/doppio` (`ad803a392c206e5ace44983dac0fac5e2b6b59371b280e47b41e69c58fa17bfa`, `TracerPid == 0`).
- **Untrusted Tier-1 SMT Solver (`oxiz 0.3.4`):** `oxiz` is explicitly **outside** the TCB. Every `Unsat` verdict must carry a certificate independently verified by `crates/qme-smt/src/kernel.rs` (RUP-LRAT + checked-`i128` Farkas/Chvátal-Gomory); any unverified or malformed output fails closed to `SmtVerdict::Unknown` (`E-SMT-Unproved`).
- **Memory-Safe Compiler Workspace:** All 7 workspace crates enforce `#![forbid(unsafe_code)]`. Supply-chain dependency hygiene mitigates `RUSTSEC-2026-0543` by building `rmcp` with `default-features = false` (`ADR-010`).

### Inside the TCB (Trusted, Not Mechanically Verified End-to-End)
1. **Model-to-Code Gap:** The Rust implementation of the lexer, parser, type/mode/QTT/effect/CT checker, `comptime` folder, Grade-0 eraser, and Rust code emitter (`crates/qme-core/`) is not mechanically extracted from Lean 4. It is tested empirically by Gate 1 fuzzing (`bolero` + `proptest`), the `76/76` example/adversarial suite, and differential oracles.
2. **Proof-Checker Kernel:** `crates/qme-smt/src/kernel.rs` (small Rust certificate verifier).
3. **Direct Cranelift Backend & Runtime Shim:** `crates/qme-harness/src/codegen_cranelift.rs` and its C runtime shim (which enforces bounds, allocation-overflow, and signed division-overflow traps with clean `exit(101)`).
4. **Optional `#![no_std]` Wasm32 Allocator Shim (`--no-std`):** `crates/qme-core/src/runtime_tcb/wasm_alloc.rs` emits an isolated ~170-line single-threaded `GlobalAlloc` + `unreachable()` panic handler (`mod __qme_runtime_tcb`, compile-time guarded against `+atomics`) while keeping all emitted user `.qme` modules strictly `#[forbid(unsafe_code)]`.
5. **Downstream Toolchains & Platform:** `rustc`/LLVM, `cranelift-codegen`, system `cc` linker, Wasm runtimes, pinned `leanprover/doppio` + `con-ron`, operating system kernel, and CPU hardware.

---

## Source-Level `secret` Constant-Time vs. Backend Caveat

QME's `secret` type qualifier enforces **source-level constant-time non-interference** in `crates/qme-core/src/lang/checker.rs`:
- Statically rejects secret-dependent control flow (`E-CT-SecretBranch`),
- Statically rejects secret-indexed memory reads/writes (`E-CT-SecretIndex`),
- Statically rejects variable-time integer `/` or `%` and IEEE-754 `Float` operations on `secret` values (`E-CT-VarTimeOp`),
- Requires explicit `declassify_ct(...)` calls at intentional declassification boundaries.

**Critical Caveat:** Source-level checking does **not** guarantee constant-time execution in compiled machine code:
- Downstream optimizing compilers (**LLVM** via `--backend rust` and **Cranelift** via `--backend cranelift`) are **not** formally constant-time preserving. Value-range analysis, branch-folding, `select` lowering, or register-allocation passes can re-introduce secret-dependent branches or timing-variant instructions.
- Hardware microarchitectural side channels (cache-line timing, speculative execution, silent stores, data-dependent prefetchers, power/EM leakage) are outside QME's type system.
- Any cryptographic code compiled with QME must still be verified at the assembly/binary level (e.g., via `objdump`, Dudect, or hardware-specific constant-time verification tools).

---

## Supported Versions

| Version | Supported |
|---|---|
| `main` (`0.1.x` pre-alpha) | Best-effort security & soundness fixes |
| Older snapshots / branches | No |

---

## Reporting a Vulnerability or Soundness Exploit

We treat both traditional security bugs (memory corruption, UB in generated code, hook bypasses, dependency advisories) and **type/SMT/linearity/CT soundness counterexamples** as high-priority defects.

1. **Private Reporting (Preferred):** Use GitHub's **Private Vulnerability Reporting** (Security Advisories) on `prasincs/qme` for issues that could affect downstream users, CI runners, or hook/sandbox boundaries.
2. **Public Soundness Issues:** Pure language-soundness counterexamples (e.g., an ex-falso SMT proof, a linear-handle drop bypass, or a `secret` leak accepted by `qme check`) may also be reported via a GitHub Issue with a minimal `.qme` reproducer.
3. **What to Include:**
   - Minimal `.qme` reproducer (or test case) and exact command invoked (`qme check`, `qme run --backend cranelift|rust|eval`, `qme-harness gate2`, etc.),
   - Expected diagnostic/behavior vs. observed output (verbatim stdout/stderr),
   - Commit SHA (`git rev-parse --short HEAD`) and target platform (`uname -m`, Rust version).

### Disclosure & Regression Policy
- Confirmed vulnerabilities will be acknowledged and triaged on a best-effort basis appropriate for an active pre-alpha research project.
- Every confirmed compiler soundness exploit is permanently added to [`examples/adversarial/`](examples/adversarial/) or the workspace regression test suite upon remediation.
