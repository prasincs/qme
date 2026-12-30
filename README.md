# Core-QME

**A pure-Rust experimental systems programming language combining QTT linearity, lifetime-free OxCaml modes, zero-overhead lexical algebraic effects, proof-carrying LIA SMT, `0 B` Grade-0 erasure, and Verified Semantic Zoom.**

> **Status:** **Pre-Alpha (`v0.1.0`) — Milestone M4 (Wave 4.5) Complete.** Not production-ready. All benchmarks and verification receipts below are measured on real compiled artifacts under `#![forbid(unsafe_code)]` with zero Python/Node/TS build scripts.
>
> **Interactive Browser Playground (Pure-Rust Wasm):** [`crates/qme-web`](crates/qme-web/) · GitHub Pages: `https://prasincs.github.io/core-qme/` *(Pure-Rust Leptos 0.8 + Trunk + WebMCP — runs `qme-core`, `qme-smt`, `qme-viz`, and real `.qme`-compiled `.wasm` binaries client-side with zero JS frameworks).*

---

## Core Design

Core-QME explores how far a systems language can push static resource safety, zero-overhead abstraction, and machine-checked verification without Rust `'a` lifetime annotations or `async`/`await` function coloring:

- **QTT 5-Point Linearity (`{0, 1, Aff, Rel, omega}`):** Exact interval semantics over $\mathbb{N}$ (`1 + omega = Rel`); Grade-`0` bindings are strictly non-promotable to runtime execution.
- **OxCaml 3-Axis Lifetime-Free Modes:** Independently tracks past aliasing (`unique`/`aliased`), future multiplicity (`once`/`many`), and region escape (`local`/`global`). Enables Perceus in-place mutation on `unique` handles without `'a` lifetime parameters.
- **User-Defined Lexical Algebraic Effects (`1.28 ns/resume`):** Modal effects (`LinearOneShot`, `AbortiveOneShot`, `Multishot`) checked under Control-Flow Linearity (`F°_eff`) — statically rejecting `once` or `unique` handles live across multishot resumptions, and enforcing per-binding abort-only LIFO `defer` cleanup.
- **Source-Level Constant-Time Checking (`secret`):** Statically rejects secret-dependent branches (`E-CT-SecretBranch`), secret-indexed memory loads (`E-CT-SecretIndex`), floating-point ops, and variable-time `/` or `%` (`E-CT-VarTimeOp`), requiring explicit `declassify_ct(...)` audit boundaries.
- **Proof-Carrying Tier-1 SMT (`qme-smt`):** Pure-Rust `oxiz 0.3.4` isolated behind a small, fail-closed Rust Farkas/LRAT proof-checker kernel. Unverified `Unsat` verdicts are never trusted and fail closed to `E-SMT-Unproved`.
- **Grade-0 Observational Isolation (`obs`):** Universe ordering `Exec <= Prop_0 < Obs_0` guarantees `obs { #probe(...); }` blocks cannot influence execution or proofs and erase with provably **`0 B`** native `.text`, Cranelift `.o`, and `wasm32` overhead.
- **Verified Semantic Zoom (`L0 <= L1 <= L2 <= L3`):** Multi-layer refinement edges carry explicit liveness badges (`TI < TS < LIVE`, composed by meet), Event-B gluing witnesses, Asymmetric Mode Collapse (`unique` collapses freely; `once` requires verified lexical discharge), and context-local handler exclusion.

---

## 30-Second Quickstart

**Prerequisites:** Rust `1.95+` (edition `2024`), a C linker (`cc`) for direct Cranelift ELF binaries, optional `wasm32-unknown-unknown` target (`rustup target add wasm32-unknown-unknown`), and optional Lean 4 `v4.37.0` + pinned `doppio` for Gate 2.

```bash
git clone https://github.com/prasincs/core-qme.git
cd core-qme

# 1. Check & run with the direct Cranelift x86-64 ELF backend (~31-57 ms compile+link)
cargo run --release --bin qme -- run examples/sieve_of_eratosthenes.qme --backend cranelift --opt-level speed --entry demo_sieve_20

# 2. Build a standalone native binary (Cranelift fast dev or Grade-0-erased Rust -O3 peak)
cargo run --release --bin qme -- build examples/sieve_of_eratosthenes.qme --backend cranelift --opt-level speed -o target/sieve
cargo run --release --bin qme -- build examples/blood_json_parser.qme --backend rust -o target/json_parser

# 3. Typecheck, mode-check, SMT-verify, and inspect diagnostics on a `.qme` program
cargo run --release --bin qme -- check examples/async_channel_l3.qme

# 4. Run the full 73-program example + adversarial soundness suite (36 runnable + 37 must-fail)
cargo run --release --bin qme -- test
```

Full Three-Gate verification via `qme-harness`:

```bash
cargo test --workspace                                # 292 unit, integration, and doc tests across 7 crates
cargo run -p qme-harness -- check-governance          # 8/8 governance & frozen SHA-256 checks
cargo run -p qme-harness -- gate1                     # Gate 1: bolero + proptest soundness fuzzing
cargo run -p qme-harness -- gate2                     # Gate 2: Lean 4 v4.37.0 + con-ron + doppio
cargo run --release -p qme-harness -- gate3           # Gate 3: Salsa, runtime, & Semantic Zoom
cargo run --release -p qme-harness -- wasm-bench      # wasm32 size & 0 B Grade-0 erasure check
```

---

## Core-QME in Action

Algebraic effects (`LinearOneShot` + `AbortiveOneShot`), linear `1 once unique` handles with abort-only lexical `defer`, kernel-verified `proof { assert ...; }` SMT obligations, and `0 B`-erased `obs` probes:

```qme
effect Yield : LinearOneShot   { op emit(x: Int) -> Int }
effect Abort : AbortiveOneShot { op fail(code: Int) -> () }

extern fn tx_abort(tx: 1 once unique TxHandle) -> ();
extern fn tx_commit(tx: 1 once unique TxHandle, amount: Int) -> Bool;

fn step_budget(n: Nat, y: Cap<Yield>) -> Int ! Yield {
  let mut acc: Int = 0;
  for i in 1..=n {
    acc = acc + perform y.emit(i);
  }
  return acc;
}

fn commit_checked(
  tx: 1 once unique TxHandle,
  amount: Int,
  budget: Int,
  a: Cap<Abort>,
) -> Bool ! Abort {
  // User-defined stateful lexical handler (`LinearOneShot`, 1.28 ns/resume compiled)
  let mut calls: Int = 0;
  let score: Int = provide y : Cap<Yield> with {
    op emit(x: Int) -> Int {
      calls = calls + 1;
      x * x
    }
  } in {
    // Abort-only lexical `defer`: runs ONLY if `a.fail(...)` aborts; 0 overhead on normal exit
    defer tx => tx_abort(tx) {
      if amount > 0 && amount <= budget {
        // Discharged statically by qme-smt (`oxiz` + fail-closed Farkas/LRAT proof kernel)
        proof {
          assert amount > 0 && budget >= amount;
        }
        // Grade-0 `Obs_0` probe: strictly isolated from Exec/Prop_0, erased to 0 B before codegen
        obs { #probe(amount, budget); }
        step_budget(3, y)
      } else {
        let _ = perform a.fail(400);
        0
      }
    }
  };
  let ok: Bool = tx_commit(tx, amount + score - score);
  return ok;
}
```

Explore real programs in [`examples/`](examples/) (`async_channel_l3.qme`, `fe25519_mul.qme`, `aes256_consttime.qme`, `blood_json_parser.qme`, `blood_bgrep.qme`, `user_handlers_demo.qme`) and 37 static soundness exploit rejections in [`examples/adversarial/`](examples/adversarial/).

---

## Verified Benchmark Scorecard (M4 Wave 4.5)

All measurements are taken in `--release` on real compiled `.qme` programs against faithful safe Rust baselines (see [`walkthrough.md`](walkthrough.md) and [`bench/results.jsonl`](bench/results.jsonl) for full receipts and provenance).

| Category | Benchmark / Workload | Measured Result | Target / Baseline |
|---|---|---:|---|
| **Compute (`-O3` ABBA)** | `clbg_nbody`, `clbg_fannkuch`, `clbg_spectral_norm`, `fe25519_mul`, `sieve_inplace(100k)×150` | **`0.93×–1.02×`** vs. Rust | `<= 1.05×` Rust (`0.933×` nbody, `0.934×` fannkuch, `0.970×` spectral, `0.978×` fe25519, `0.968×–1.015×` sieve) |
| **Real File-I/O Apps (`-O3`)** | `blood_json_parser.qme` / `blood_bgrep.qme` | **`0.95×–1.07×`** vs. Rust | `0.951×–1.073×` JSON parser, `0.943×–0.999×` bgrep (`0 B` Grade-0 diff) |
| **Compiled Effect Handlers** | User-defined stateful `Yield` (`effect_handler_bench.qme`, 10M resumes) | **`1.28–1.29 ns/resume`** | `<= 15 ns` (`1.28 ns` cap-passed, `1.29–1.31 ns` direct; `0.998×` vs. Rust, 50/50 x86-64 insns) |
| **Cranelift Direct ELF** | `--backend cranelift` compile+link (`x86_64`, zero `rustc` middleman) | **`30.8–56.5 ms`** · **`13.2 KB`** bin | **`4.2×–10.8×` faster** than `rustc`; `13.2 KB` binary vs. `4.53 MB` Rust debug; `0 B` Grade-0 `.o` diff; `0` leaks |
| **Incremental Salsa (`1M` LOC)** | 500 modules × 2,000 LOC (`100,000` fns), 2-tier signature/body cutoff | **`17.4 ms`** · **`0` downstream** | `<= 250 ms`, `0` spurious reloads (`18.65–21.18 ms` on Gate 3 51-module / 49-edge graph) |
| **WebAssembly (`wasm32`)** | `combined_6_workloads` (`-Oz -C lto=fat -C panic=abort`) | **`1.008×` gzip** · **`0 B` Grade-0** | `16,646 B` vs. `16,513 B` Rust; `async_channel_l3` live L0+L1+L2 `27,500 B == 27,500 B` (identical SHA-256) |
| **Semantic Zoom (`L0/L3`)** | `examples/async_channel_l3.qme` (`382` L0 LOC / `13` L3 LOC) | **`29.38×`** · **`LIVE`** | `>= 10.0×` compression, `100%` badge coverage (`TS -> LIVE`), `51` `qme-smt` discharges |

---

## 5-Layer Formal Verification Architecture

```mermaid
flowchart TD
  L1["Layer 1: Frozen Specs & Fail-Closed Hooks<br/>specs/SHA256SUMS (7/7) · qme-hooks · #![forbid(unsafe_code)]"]
  L2["Layer 2: Static Frontend & Proof-Carrying Tier-1 SMT<br/>qme-core (QTT, 3-axis Modes, F°_eff, secret CT, Fire Triangle)<br/>qme-smt (oxiz 0.3.4 behind fail-closed Farkas/LRAT Rust kernel)"]
  L3["Layer 3: Gate 1 Soundness Fuzzing & Adversarial Corpus<br/>bolero + proptest (7 frozen properties, 0 counterexamples)<br/>76/76 .qme suite (37 runnable + 39 must-fail) · dalek & eval/-O3/Cranelift parity"]
  L4["Layer 4: Gate 2 Mechanized Lean 4 + Independent Kernel<br/>71 audited zero-sorry theorems (Lean v4.37.0, 3 standard axioms)<br/>leanexport (0 B stderr) · con-ron --compare (35/35 frozen) · pinned doppio (verdict 0)"]
  L5["Layer 5: Gate 3 Systems, Incremental, Wasm & Semantic Zoom<br/>qme-harness gate3 & wasm-bench against frozen benchmark_targets.toml<br/>0 B Grade-0 erasure SHA-256 checks · append-only bench/results.jsonl"]

  L1 --> L2 --> L3 --> L4 --> L5
```

---

## Honest Limits & TCB Boundary

Core-QME enforces strict anti-cheat boundaries, but **it is pre-alpha research software with explicit, unhidden limits**:

1. **Model-to-Code Gap:** The `71` audited Lean 4 theorems (verified by `con-ron --compare` against frozen `challenge.ndjson` and SHA-256-pinned `leanprover/doppio`) mechanize Core-QME's core calculus (`QTT`, `Modes`, `Effects`, `CBPV`, `Zoom`, `Metatheory`) and the 4-layer `L0..L3` bounded channel state machines (`ChannelL0L3`, `FairLiveness`, `QttSplitting`). They do **not** mechanically verify the Rust implementation of `crates/qme-core` or the Rust/Cranelift code generators. Implementation soundness is tested empirically by Gate 1 fuzzing, `76/76` corpus/adversarial tests, and differential oracles.
2. **Tier-1 SMT Scope (LIA-Only):** `qme-smt` verifies Linear Integer Arithmetic (`QF_LIA`) and boolean constraints via independent Farkas/LRAT certificate checking. Nonlinear integer arithmetic, IEEE-754 `Float`, and `String` predicates intentionally fail closed (`E-SMT-Unproved` / `E-Spec-StringLogic`) rather than trusting unchecked solver output.
3. **Constant-Time (`secret`) Backend Caveat:** `secret` enforces *source-level* non-interference only. Downstream optimizers in LLVM (`rustc -O3`) and Cranelift are **not** formally constant-time preserving and may re-introduce branches or timing channels; hardware microarchitectural side channels are outside the type system. See [`SECURITY.md`](SECURITY.md).
4. **Backend & Standard Library Scope:** Direct Cranelift (`--backend cranelift`) currently compiles numeric, array, and tuple workloads (structs, enums, strings, and user-defined effect handlers compile through `--backend rust`). DWARF debug info, `HashMap`, networking, multi-file codegen linking, and multi-threaded OS threads/atomics are not yet implemented (`ADR-001`, `ADR-003`, `ADR-026`).
5. **Explicit Trusted Computing Base (TCB):** `crates/qme-smt/src/kernel.rs` (small Rust Farkas/LRAT verifier — `oxiz` itself is *outside* the TCB), `crates/qme-core` & `codegen_cranelift.rs`, `rustc`/LLVM or `cranelift-codegen` + system `cc` linker, pinned `leanprover/doppio` binary (`sha256=ad803a392c206e5ace44983dac0fac5e2b6b59371b280e47b41e69c58fa17bfa`) + `con-ron`, and OS/hardware. All workspace crates enforce `#![forbid(unsafe_code)]`.

---

## Workspace Layout

| Crate / Path | Role |
|---|---|
| [`crates/qme-core`](crates/qme-core/) | Lexer, parser, QTT/Mode/Effect/CT/SMT/Zoom checker, `comptime` folder, Grade-0 eraser, evaluator, & Rust codegen (`#![forbid(unsafe_code)]`) |
| [`crates/qme-salsa`](crates/qme-salsa/) | Content-addressed incremental query engine (`salsa 0.29`) with 2-tier cross-module signature/body early cutoff |
| [`crates/qme-smt`](crates/qme-smt/) | Pure-Rust `oxiz 0.3.4` adapter isolated behind an independent fail-closed Farkas/LRAT proof-checker kernel |
| [`crates/qme-viz`](crates/qme-viz/) | Zero-JS pure-Rust Grade-0 (`Obs_0`) headless SVG/HTML snapshot & Wasm projection engine |
| [`crates/qme-harness`](crates/qme-harness/) | `qme` / `qme-harness` CLI, Cranelift x86-64 ELF backend, Three-Gate runners (`gate1`/`gate2`/`gate3`/`wasm-bench`), `rmcp` MCP server, & ACP bridge |
| [`crates/qme-hooks`](crates/qme-hooks/) | Compiled fail-closed workspace governance & frozen-spec guard CLI |
| [`proofs/`](proofs/) | Lean 4 `v4.37.0` metatheory & Semantic Zoom proofs (`71` audited theorems, `0` sorry) |
| [`specs/`](specs/) | Frozen Stage A/B specifications & `SHA256SUMS` integrity manifest |
| [`examples/`](examples/) | `36` runnable systems/crypto/async examples + `37` must-fail adversarial exploit tests |

## Further Reading

- **Milestone Verification Walkthrough & Receipts:** [`walkthrough.md`](walkthrough.md)
- **Architecture Decision & Tradeoff Log (`ADR-001`–`ADR-027`):** [`docs/decisions.md`](docs/decisions.md)
- **Core Calculus Grammar & Judgments (Frozen):** [`specs/core_qme_calculus.md`](specs/core_qme_calculus.md)
- **Verified Semantic Zoom Contract (Frozen):** [`specs/semantic_zoom_contract.md`](specs/semantic_zoom_contract.md)
- **Contributing & Adversarial Roasting Guide:** [`CONTRIBUTING.md`](CONTRIBUTING.md)
- **Security Policy & TCB Boundary:** [`SECURITY.md`](SECURITY.md)
- **License:** [Apache-2.0](LICENSE)
