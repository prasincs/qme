# QME — Quantitative · Modal · Effectful

**QME** (*Quantitative, Modal, Effectful*) is a pure-Rust experimental systems programming language unifying **Q**uantitative Type Theory (QTT) linearity, lifetime-free OxCaml **M**odes, and zero-overhead lexical algebraic **E**ffects — paired with proof-carrying LIA SMT, `0 B` Grade-0 erasure, and Verified Semantic Zoom over its mechanized **Core-QME** kernel calculus.

- **Q — Quantitative:** 5-point QTT semiring `{0, 1, Aff, Rel, omega}` tracking exact runtime usage and erasing Grade-`0` proofs & probes to `0 B`.
- **M — Modal:** Lifetime-free 3-axis OxCaml modes (`unique`/`aliased`, `once`/`many`, `local`/`global`) enabling Perceus-style in-place reuse and zero-copy stack locality with no `'a` lifetime annotations and no GC.
- **E — Effectful:** Zero-overhead lexical algebraic effects (`LinearOneShot`, `AbortiveOneShot`, `Multishot`) checked under Control-Flow Linearity ($F^\circ_{\text{eff}}$) — delivering colorless async and verified LIFO `defer` cleanup with no `async`/`await` coloring.

> **Status:** **Pre-Alpha (`v0.1.0`) — Milestone M4 + `v0.1` Public Alpha Complete (`ADR-028`).** Not production-ready. All benchmarks and verification receipts below are measured on real compiled artifacts across 7 pure-Rust crates under `#![forbid(unsafe_code)]` with zero Python/Node/TS build scripts.
>
> **Interactive Browser Playground & Semantic Zoom Explorer (Pure-Rust Wasm):** [`crates/qme-web`](crates/qme-web/) · GitHub Pages: `https://prasincs.github.io/qme/` *(Pure-Rust Leptos 0.8 + Trunk + WebMCP — runs `qme-core`, `qme-smt`, `qme-viz`, live Semantic Zoom slider, and real `.qme`-compiled `.wasm` binaries client-side with zero JS frameworks).*

![QME Architecture Overview](docs/assets/qme_architecture.svg)

---

## System & Compiler Pipeline

QME elaborates `.qme` source programs into its frozen kernel calculus (**Core-QME**, [`specs/core_qme_calculus.md`](specs/core_qme_calculus.md)) through an incremental Salsa database and proof-carrying Tier-1 SMT checker, then **erases Grade-0 `Obs_0` probes to `()` before codegen** — splitting cleanly into zero-overhead native/Wasm runtimes and phase-isolated visualization/IDE projections:

```mermaid
flowchart LR
  SRC["Source (.qme)<br/>Exec + Prop_0 + Obs_0"]:::src

  subgraph FE["Incremental Frontend & Proof-Carrying SMT"]
    direction TB
    SALSA["qme-salsa (salsa 0.29)<br/>1M LOC in 16.2–18.5 ms · 0 downstream<br/>2-tier SHA-256 signature/body cutoff"]:::core
    CORE["qme-core (Core-QME Kernel)<br/>QTT × OxCaml Modes × Effects (F°_eff)<br/>secret CT · CBPV Fire Triangle · Zoom"]:::core
    SMT["qme-smt (Tier-1 QF_LIA)<br/>oxiz 0.3.4 (outside TCB) → Farkas/LRAT<br/>fail-closed Rust proof kernel"]:::smt
    SALSA --> CORE
    CORE <-->|"VCs / certs"| SMT
  end

  ERASE{{"Grade-0 Erasure<br/>obs → () · comptime fold<br/>0 B runtime overhead"}}:::erase

  subgraph RT["Runtime Backends (Exec Only · 0 B obs)"]
    direction TB
    RUST["--backend rust (-O3)<br/>0.91–1.02× compute vs Rust<br/>1.24–1.29 ns/resume effects"]:::runtime
    CLIFT["--backend cranelift (x86-64 ELF)<br/>25–49 ms compile+link<br/>13.2 KB binary · 0 leaks"]:::runtime
    WASM["--target wasm32 (--no-std, ADR-028)<br/>20,567 B raw / 8,171 B gz (cdylib)<br/>1.93× smaller than Rust std · 0.978× no_std"]:::runtime
  end

  subgraph OBS["Grade-0 Obs_0 Projections (Erased Before Codegen)"]
    direction TB
    VIZ["qme-viz (Zero-JS Rust)<br/>Deterministic SVG/HTML snapshots"]:::obs
    LSP["qme lsp (JSON-RPC 2.0)<br/>Salsa diagnostics · hover · tokens"]:::obs
    WEB["qme-web (Leptos 0.8 + WebMCP)<br/>Client-side Wasm playground & Zoom"]:::obs
  end

  SRC --> SALSA
  CORE -->|"Checked Core-QME IR"| ERASE
  ERASE --> RUST
  ERASE --> CLIFT
  ERASE --> WASM
  CORE -.->|"InfoTree (Obs_0)"| VIZ
  SALSA -.->|"Incremental queries"| LSP
  CORE -.->|"Browser Wasm"| WEB

  classDef src fill:#1e293b,stroke:#94a3b8,stroke-width:2px,color:#f8fafc
  classDef core fill:#1e1b4b,stroke:#818cf8,stroke-width:2px,color:#eef2ff
  classDef smt fill:#451a03,stroke:#fbbf24,stroke-width:2px,color:#fffbeb
  classDef erase fill:#312e81,stroke:#c084fc,stroke-width:2.5px,color:#faf5ff
  classDef runtime fill:#064e3b,stroke:#34d399,stroke-width:2px,color:#ecfdf5
  classDef obs fill:#083344,stroke:#22d3ee,stroke-width:2px,color:#ecfeff

  style FE fill:transparent,stroke:#818cf8,stroke-width:1.5px,stroke-dasharray: 5 4
  style RT fill:transparent,stroke:#34d399,stroke-width:1.5px,stroke-dasharray: 5 4
  style OBS fill:transparent,stroke:#22d3ee,stroke-width:1.5px,stroke-dasharray: 5 4
```

---

## Core-QME Calculus: Four Orthogonal Safety Axes

QME pushes static resource safety, zero-overhead abstraction, and machine-checked verification without Rust `'a` lifetime annotations or `async`/`await` function coloring by unifying four orthogonal type-theoretic axes inside **Core-QME**:

```mermaid
flowchart TB
  subgraph AXES["Four Orthogonal Core-QME Static Safety Axes"]
    direction LR
    QTT["1. QTT 5-Point Semiring<br/>{0, 1, Aff, Rel, ω} (Atkey/McBride)<br/>1 + ω = Rel · 0 ≰ q (q ≥ 1)"]:::core
    MODES["2. OxCaml 3-Axis Modes<br/>Past: unique ⊑ aliased (Perceus FBIP)<br/>Future: many ⊑ once (Entente Cordiale)<br/>Region: global ⊑ local"]:::core
    EFF["3. Modal Effects & F°_eff<br/>LinearOneShot (1.24–1.29 ns/resume)<br/>AbortiveOneShot (LIFO defer)<br/>Multishot (pure branching)"]:::smt
    CBPV["4. CBPV Fire Triangle<br/>Exec ⊑ Prop_0 ⊏ Obs_0 (Levy/Pédrot)<br/>Pure Val indices ≠ Effectful Comp<br/>+ source-level secret CT"]:::obs
  end

  subgraph LAWS["Cross-Axis Soundness Laws (Mechanized in Lean 4)"]
    direction LR
    G1["Zero-Leak In-Place Memory<br/>1 once unique → Perceus reuse<br/>No 'a lifetimes · No GC"]:::runtime
    G2["Safe Colorless-Async Effects<br/>No once/unique across Multishot<br/>AbortiveOneShot forces LIFO defer"]:::runtime
    G3["0 B Proof & Obs_0 Isolation<br/>Prop_0 indexes pure Val only<br/>Obs_0 erased to () before codegen"]:::erase
  end

  QTT -->|"Grade 1 & 0"| G1
  MODES -->|"unique + local"| G1
  MODES -->|"once / unique"| G2
  EFF -->|"F°_eff check"| G2
  QTT -->|"Grade-0 erasure"| G3
  CBPV -->|"Exec ⊑ Prop_0 ⊏ Obs_0"| G3
  EFF -.->|"Pure TS (ζ = ∅)"| G3

  classDef core fill:#1e1b4b,stroke:#818cf8,stroke-width:2px,color:#eef2ff
  classDef smt fill:#451a03,stroke:#fbbf24,stroke-width:2px,color:#fffbeb
  classDef obs fill:#083344,stroke:#22d3ee,stroke-width:2px,color:#ecfeff
  classDef runtime fill:#064e3b,stroke:#34d399,stroke-width:2px,color:#ecfdf5
  classDef erase fill:#312e81,stroke:#c084fc,stroke-width:2px,color:#faf5ff

  style AXES fill:transparent,stroke:#818cf8,stroke-width:1.5px,stroke-dasharray: 5 4
  style LAWS fill:transparent,stroke:#34d399,stroke-width:1.5px,stroke-dasharray: 5 4
```

- **QTT 5-Point Linearity (`{0, 1, Aff, Rel, omega}`):** Exact interval semantics over $\mathbb{N}$ (`1 + omega = Rel`); Grade-`0` bindings are strictly non-promotable to runtime execution.
- **OxCaml 3-Axis Lifetime-Free Modes:** Independently tracks past aliasing (`unique`/`aliased`), future multiplicity (`once`/`many`), and region escape (`local`/`global`), enabling static Perceus-style in-place mutation on `unique` handles without `'a` lifetime parameters or runtime reference counts.
- **User-Defined Lexical Algebraic Effects (`1.24–1.29 ns/resume`):** Modal effects (`LinearOneShot`, `AbortiveOneShot`, `Multishot`) checked under Control-Flow Linearity ($F^\circ_{\text{eff}}$) — statically rejecting `once`/`unique` handles live across multishot resumptions and enforcing abort-only LIFO `defer` cleanup.
- **Rust-Compatible Functional & Lazy Surface (`ADR-027`):** Pipe operator (`|>`), single-expression bodies (`fn f(x: Int) -> Int = expr;`), FBIP functional struct updates (`Point { ..p, x: 10 }`), zero-alloc `local` closures (`|x| expr`), explicit CBPV `lazy { ... }` / `force(...)`, and fused zero-allocation lazy streams (`0.995×` vs. hand-written Rust loop).
- **Source-Level Constant-Time Checking (`secret`):** Statically rejects secret-dependent branches (`E-CT-SecretBranch`), secret-indexed memory loads (`E-CT-SecretIndex`), floating-point ops, and variable-time `/` or `%` (`E-CT-VarTimeOp`), requiring explicit `declassify_ct(...)` audit boundaries.
- **Proof-Carrying Tier-1 SMT (`qme-smt`):** Pure-Rust `oxiz 0.3.4` isolated behind a small, fail-closed Rust Farkas/LRAT proof-checker kernel. Unverified `Unsat` verdicts fail closed to `E-SMT-Unproved`.
- **Grade-0 Observational Isolation (`obs`):** Universe ordering $\text{Exec} \sqsubseteq \text{Prop}_0 \sqsubset \text{Obs}_0$ guarantees `obs { #probe(...); }` blocks cannot influence execution or proofs and erase with provably **`0 B`** native `.text`, Cranelift `.o`, and `wasm32` overhead.

---

## 30-Second Quickstart

**Prerequisites:** Rust `1.95+` (edition `2024`), a C linker (`cc`) for direct Cranelift ELF binaries, optional `wasm32-unknown-unknown` target (`rustup target add wasm32-unknown-unknown`), and optional Lean 4 `v4.37.0` + pinned `doppio` for Gate 2.

```bash
git clone https://github.com/prasincs/qme.git
cd qme

# 1. Check & run with the direct Cranelift x86-64 ELF backend (~25-49 ms compile+link)
cargo run --release --bin qme -- run examples/sieve_of_eratosthenes.qme --backend cranelift --opt-level speed --entry demo_sieve_20

# 2. Build a standalone binary (Cranelift fast dev, Rust -O3 peak, or optional #![no_std] Wasm32)
cargo run --release --bin qme -- build examples/sieve_of_eratosthenes.qme --backend cranelift --opt-level speed -o target/sieve
cargo run --release --bin qme -- build examples/blood_json_parser.qme --backend rust -o target/json_parser
cargo run --release --bin qme -- build examples/sieve_of_eratosthenes.qme --target wasm32 --no-std -o target/sieve.wasm

# 3. Typecheck, mode-check, SMT-verify, and inspect Rust-style caret diagnostics
cargo run --release --bin qme -- check examples/async_channel_l3.qme

# 4. Run the full 76-program example + adversarial soundness suite (37 runnable + 39 must-fail)
cargo run --release --bin qme -- test
```

Full Three-Gate verification via `qme-harness`:

```bash
cargo test --workspace                                # 295 unit, integration, and doc tests across 7 crates
cargo run -p qme-harness -- check-governance          # 8/8 governance & frozen SHA-256 checks
cargo run -p qme-harness -- gate1                     # Gate 1: bolero + proptest soundness fuzzing
cargo run -p qme-harness -- gate2                     # Gate 2: Lean 4 v4.37.0 + con-ron + doppio
cargo run --release -p qme-harness -- gate3           # Gate 3: Salsa, runtime, & Semantic Zoom
cargo run --release -p qme-harness -- wasm-bench      # wasm32 std & --no-std cdylib size + 0 B Grade-0 check
```

---

## QME in Action

### 1. Functional, Lazy, & Zero-Allocation FBIP Pipelines

Expression-bodied functions (`fn = expr`), left-associative pipes (`|>`), zero-alloc `local` closures (`|x|`), in-place Perceus FBIP struct updates (`Struct { ..base, ... }`), CBPV `1 once Lazy<T>` / `many Lazy<T>` thunks, fused zero-allocation lazy streams (`0.995×` vs. hand-written Rust `for` loop), and `0 B`-erased `obs` probes:

```qme
struct ChannelState { cap: Int, len: Int, tx_closed: Bool }

fn square(x: Int) -> Int = x * x;
fn is_even(x: Int) -> Bool = x % 2 == 0;

// Fused zero-allocation lazy stream (1 billion range evaluated lazily, 0 heap allocs)
fn top_even_squares() -> Int =
  range(0, 1000000000) |> filter(is_even) |> map(square) |> take(10) |> sum;

// Linear `1 once Lazy<T>` thunk + Perceus in-place `unique` FBIP struct update
fn update_channel(cap: Int, init_len: Int) -> (Int, Int, Bool) {
  let ch: unique ChannelState = ChannelState { cap: cap, len: init_len, tx_closed: false };
  let next_ch: unique ChannelState = ChannelState { ..ch, len: init_len + 1, tx_closed: true };
  let deferred_sum: 1 once Lazy<Int> = lazy { top_even_squares() + next_ch.len };
  obs { #probe(next_ch.cap, next_ch.len); }   // Grade-0 Obs_0: 0 B in native & .wasm
  (next_ch.cap, deferred_sum |> force, next_ch.tx_closed)
}
```

### 2. Colorless-Async Modal Effects, Linear `defer`, Proof-Carrying SMT, & Semantic Zoom

User-defined stateful lexical handlers (`LinearOneShot` at `1.24–1.29 ns/resume`), linear `1 once unique` handles guaranteed to discharge across abortive `AbortiveOneShot` exits via lexical `defer`, kernel-verified `proof { assert ...; }` SMT obligations, and explicit `zoom` contracts:

```qme
effect Yield : LinearOneShot   { op emit(x: Int) -> Int }
effect Abort : AbortiveOneShot { op fail(code: Int) -> () }

extern fn tx_abort(tx: 1 once unique TxHandle) -> ();
extern fn tx_commit(tx: 1 once unique TxHandle, amount: Int) -> Bool;

fn step_budget(n: Nat, y: Cap<Yield>) -> Int ! Yield {
  let mut acc: Int = 0;
  for i in 1..=n { acc = acc + perform y.emit(i); }
  acc
}

fn commit_checked(
  tx: 1 once unique TxHandle,
  amount: Int,
  budget: Int,
  a: Cap<Abort>,
) -> Bool ! Abort {
  let mut calls: Int = 0;
  let score: Int = provide y : Cap<Yield> with {
    op emit(x: Int) -> Int { calls = calls + 1; square(x) }
  } in {
    // Runs ONLY if `a.fail(...)` aborts; 0 overhead on normal path
    defer tx => tx_abort(tx) {
      if amount > 0 && amount <= budget {
        proof { assert amount > 0 && budget >= amount; }  // oxiz + Farkas/LRAT kernel
        obs { #probe(amount, budget, calls); }            // 0 B binary diff
        step_budget(3, y)
      } else {
        let _ = perform a.fail(400);
        0
      }
    }
  };
  tx_commit(tx, amount + score - score)
}
```

Explore all 37 runnable programs in [`examples/`](examples/) (`async_channel_l3.qme`, `functional_lazy_demo.qme`, `user_handlers_demo.qme`, `fe25519_mul.qme`, `aes256_consttime.qme`, `blood_json_parser.qme`, `blood_bgrep.qme`, `generic_collections.qme`, `async_lock.qme`, `tx_retry_defer.qme`) and 39 static soundness exploit rejections in [`examples/adversarial/`](examples/adversarial/).

---

## Verified Benchmark Scorecard

All measurements are taken in `--release` on real compiled `.qme` programs against faithful safe Rust baselines (see [`walkthrough.md`](walkthrough.md), [`bench/results.jsonl`](bench/results.jsonl), and [`docs/decisions.md`](docs/decisions.md) for full receipts and provenance).

| Category | Benchmark / Workload | Measured Result | Target / Baseline |
|---|---|---:|---|
| **Compute (`-O3` ABBA)** | `clbg_nbody`, `clbg_spectral_norm`, `clbg_binary_trees`, `fe25519_mul`, `sieve`, `pdqsort` | **`0.91×–1.03×`** vs. Rust | `0.909×` spectral, `0.973×` fe25519, `0.991×` binary-trees, `1.007×` nbody/sieve, `1.029×` pdqsort (`clbg_fannkuch`: `1.121×` checked bounds) |
| **Real File-I/O Apps (`-O3`)** | `blood_json_parser.qme` / `blood_bgrep.qme` | **`0.954×` / `0.998×`** vs. Rust | `25.08 ms` vs `26.28 ms` JSON parser, `13.76 ms` vs `13.79 ms` bgrep (`0 B` Grade-0 diff) |
| **Wave 5 Fused Lazy Streams** | `range(5M) \|> filter \|> map \|> fold` (`-O3`) | **`0.995×`** vs. Rust loop | `0.788 ms` vs `0.791 ms` hand-written Rust `for` loop (`0 B` Grade-0 diff) |
| **Compiled Effect Handlers** | User-defined stateful `Yield` (`effect_handler_bench.qme`, 10M resumes) | **`1.24–1.27 ns/resume`** | `<= 15 ns` (`1.241 ns` direct = `0.974×` Rust, `1.269 ns` cap-passed = `1.011×` Rust, 50/50 x86-64 insns) |
| **Cranelift Direct ELF** | `--backend cranelift` compile+link (`x86_64`, zero `rustc` middleman) | **`25.2–49.2 ms`** · **`13.2 KB`** bin | **`4.3×–9.9×` faster** than `rustc`; `13.2 KB` binary vs. `4.53 MB` Rust debug; `0 B` Grade-0 `.o` diff; `0` leaks |
| **Incremental Salsa (`1M` LOC)** | 500 modules × 2,000 LOC (`100,000` fns), 2-tier signature/body cutoff | **`16.2–18.5 ms`** · **`0` downstream** | Persistent in-memory `QmeSalsaDb` (`<= 250 ms`, `0` spurious reloads; warm no-op `0.169 ms`) |
| **WebAssembly `std` (`wasm32`)** | `combined_6_workloads` (`--crate-type=bin -Oz -C lto=fat -C panic=abort`) | **`1.008×` gzip** · **`0 B` Grade-0** | `16,646 B` gz vs. `16,513 B` Rust `std`; `async_channel_l3` live L0+L1+L2 `27,500 B == 27,500 B` (identical SHA-256) |
| **WebAssembly `#![no_std]` (`ADR-028`)** | `combined_6_workloads --no-std` (`--crate-type=cdylib` vs. identical-flag Rust `cdylib`) | **`20,567 B` raw · `8,171 B` gz** | **`1.93×` smaller** than Rust `std` `cdylib` (`15,759 B` gz), **`0.978×`** Rust `no_std` `cdylib` (`8,355 B` gz); `0 B` Grade-0 diff (`fe25519_mul` `7,210 B == 7,210 B`) |
| **Semantic Zoom (`L0/L3`)** | `examples/async_channel_l3.qme` (`382` L0 LOC / `13` L3 LOC) | **`29.38×`** · **`LIVE`** | `>= 10.0×` compression, `100%` badge coverage (`TS -> LIVE`), `51` `qme-smt` discharges |

---

## Verified Semantic Zoom Lattice ($L_0 \sqsubseteq_{\text{TS}} L_1 \sqsubseteq_{\text{LIVE}} L_2 \sqsubseteq_{\text{LIVE}} L_3$)

Multi-layer refinement chains in [`examples/async_channel_l3.qme`](examples/async_channel_l3.qme) connect a concrete `382`-LOC ring buffer up to a `13`-LOC pure functional specification (`29.38×` compression) with Event-B gluing invariants & witnesses, Asymmetric Mode Collapse, Blaze context-local handler exclusion, CCR 2.0 Wrapper Elimination (WET), and anti-laundering liveness badges ($\text{TI} < \text{TS} < \text{LIVE}$, composed by meet):

```mermaid
flowchart TB
  subgraph TOWER["Verified Semantic Zoom Refinement Chain — examples/async_channel_l3.qme"]
    direction LR
    L0["L0: RingSchedL0 (382 LOC)<br/>unique Array · Perceus reuse<br/>tail_eq · close_rx FIFO drain"]:::src
    L1["L1: OwnedSeqL1<br/>Owned algebraic Seq<br/>Event-B witness: ring_slice(buf, h, n)"]:::smt
    L2["L2: ModalFiberL2<br/>Yield (LinearOneShot)<br/>Cancel (AbortiveOneShot) + defer"]:::core
    L3["L3: SpecL3 (13 LOC)<br/>0 ≤ len ≤ cap · strict FIFO<br/>zero-leak close_rx → Seq"]:::proved

    L0 -->|"TS · seq_bounded<br/>unique → pure"| L1
    L1 -->|"LIVE · fair sched<br/>ts_lifts_under_live"| L2
    L2 -->|"LIVE · lexical_defer<br/>Blaze ctx-local Yield"| L3
  end

  subgraph CERT["Certified Verification Receipts & Anti-Laundering Invariants"]
    direction LR
    M1["29.38× Compression<br/>382 L0 / 13 L3 LOC (≥ 10×)<br/>4 distinct Lean 4 models · WET"]:::proved
    M2["51 Tier-1 SMT Discharges<br/>Farkas/LRAT proof kernel<br/>bounds · Nat · ring math"]:::smt
    M3["25 Erased obs Probes<br/>0 B native & wasm32 diff<br/>27,500 B == 27,500 B SHA-256"]:::obs
    M4["Badge Lattice: TI ≺ TS ≺ LIVE<br/>Meet κ₁ ⊓ κ₂ · 100% coverage<br/>TI warning never laundered"]:::warn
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

---

## 5-Layer Formal Verification & Explicit TCB Boundary

QME explicitly separates **machine-checked proofs**, **empirical fuzzing/benchmarks**, and the **Trusted Computing Base (TCB)**:

```mermaid
flowchart TB
  subgraph MC["Machine-Checked & Cryptographically Pinned"]
    direction LR
    L1["Layer 1: Frozen Specs & Hooks<br/>specs/SHA256SUMS (7/7 OK)<br/>qme-hooks · #![forbid(unsafe_code)]"]:::proved
    L2["Layer 2: Proof-Carrying SMT<br/>oxiz 0.3.4 (outside TCB) →<br/>Farkas/LRAT fail-closed kernel"]:::proved
    L4["Layer 4: Gate 2 Lean 4 + Doppio<br/>71 zero-sorry Core-QME/Zoom thms<br/>con-ron 35/35 · Doppio.sound verdict 0"]:::proved
    L1 --> L2 --> L4
  end

  subgraph EMP["Empirically Fuzzed & Measured (Gates 1 & 3)"]
    direction LR
    L3["Layer 3: Gate 1 Soundness Fuzzing<br/>bolero + proptest (7 frozen props, 0 ce)<br/>76/76 .qme suite (37 run + 39 must-fail)<br/>dalek & eval/-O3/Cranelift parity"]:::fuzzed
    L5["Layer 5: Gate 3 & Wasm Receipts<br/>Salsa 1M LOC · -O3 & no_std Wasm<br/>0 B Grade-0 SHA-256 · Semantic Zoom<br/>append-only bench/results.jsonl"]:::fuzzed
    L3 --> L5
  end

  subgraph TCB["Explicit Trusted Computing Base (TCB Boundary — Not Mechanically Extracted)"]
    direction LR
    T1["Model-to-Code Gap<br/>qme-core checker & Rust codegen<br/>(tested by Gate 1 & 76-prog suite)"]:::tcb
    T2["Small Audited Kernels & Shims<br/>qme-smt/src/kernel.rs<br/>codegen_cranelift.rs + C shim<br/>runtime_tcb/wasm_alloc.rs (--no-std)"]:::tcb
    T3["Downstream Toolchains & HW<br/>rustc/LLVM · cranelift · cc linker<br/>pinned doppio + con-ron · OS/CPU<br/>(secret CT is source-level only)"]:::tcb
  end

  L2 -.->|"Empirically stress-tested by"| L3
  L4 -.->|"Mechanizes Core-QME & L0..L3 models"| T1
  L3 -.->|"Fuzzes implementation"| T1
  L5 -.->|"Validates lowered binaries"| T2
  T1 --> T2 --> T3

  classDef proved fill:#064e3b,stroke:#34d399,stroke-width:2px,color:#ecfdf5
  classDef fuzzed fill:#451a03,stroke:#fbbf24,stroke-width:2px,color:#fffbeb
  classDef tcb fill:#4c0519,stroke:#fb7185,stroke-width:2px,stroke-dasharray: 4 2,color:#fff1f2

  style MC fill:transparent,stroke:#34d399,stroke-width:1.5px,stroke-dasharray: 5 4
  style EMP fill:transparent,stroke:#fbbf24,stroke-width:1.5px,stroke-dasharray: 5 4
  style TCB fill:transparent,stroke:#fb7185,stroke-width:2px,stroke-dasharray: 6 3
```

---

## Academic Foundations, Mathematical Laws & References

Every static check and mechanized theorem in **Core-QME** ([`specs/core_qme_calculus.md`](specs/core_qme_calculus.md), [`specs/semantic_zoom_contract.md`](specs/semantic_zoom_contract.md), [`proofs/`](proofs/)) derives directly from peer-reviewed PL and formal-verification literature (full synthesis in [`docs/research_baseline.md`](docs/research_baseline.md)):

### 1. Quantitative Type Theory (QTT) & Grade-0 Erasure
Binders carry usage grades from the 5-point partially ordered semiring $(Q, +, \cdot, 0, 1, \le)$ with exact interval semantics over $\mathbb{N}$:

$$
\llbracket 0 \rrbracket = \{0\},\quad
\llbracket 1 \rrbracket = \{1\},\quad
\llbracket \text{Aff} \rrbracket = \{0, 1\},\quad
\llbracket \text{Rel} \rrbracket = \mathbb{N}_{\ge 1},\quad
\llbracket \omega \rrbracket = \mathbb{N}
$$

satisfying $1 + \omega = \text{Rel}$, $\text{Aff} \cdot \text{Rel} = \omega$, sub-usaging $d \le s \iff \llbracket d \rrbracket \subseteq \llbracket s \rrbracket$, and **Grade-0 Non-Promotability** ($d \not\le 0$ for every runtime demand $d \in \{1, \text{Aff}, \text{Rel}, \omega\}$).
- **References:** McBride (2016) *I Got Plenty o' Nuttin'* (Festschrift for Philip Wadler); Atkey (LICS 2018) *Syntax and Semantics of Quantitative Type Theory*; Brady (ECOOP 2021) *Idris 2: Quantitative Type Theory in Practice*; Choudhury, Eades, Eisenberg & Weirich (POPL 2021) *A Graded Dependent Type System with a Usage-Aware Semantics*; Abel & Eriksson (2020) *A Graded Modal Dependent Type Theory with a Universe and Erasure, Formalized*.

### 2. Past/Future Mode Duality, Skew-Semiring Capture, & Perceus FBIP
Modes inhabit the pointwise 3-axis product lattice separating *past* aliasing exclusivity from *future* multiplicity and *lexical* region escape:

$$
m = (u, l, r) \in \{\text{unique} \sqsubseteq \text{aliased}\} \times \{\text{many} \sqsubseteq \text{once}\} \times \{\text{global} \sqsubseteq \text{local}\},
\qquad
\frac{\Gamma \vdash V : A @ m_1 \quad m_1 \sqsubseteq m_2}{\Gamma \vdash V : A @ m_2}\;\text{(T-SubMode)}
$$

A `many` closure captures only bindings with $(u_y = \text{aliased} \land l_y = \text{many} \land q_y = \omega)$, and `region r { M }` enforces $r_{\text{out}} = \text{global}$, authorizing static Perceus-style in-place reuse on `unique` handles without `'a` lifetime annotations or runtime RC counters.
- **References:** Marshall, Vollmer & Orchard (ESOP 2022) *Linearity and Uniqueness: An Entente Cordiale*; Jane Street OxCaml 3-axis mode lattice; Lorenzen (2026) *Modes as Skew-Semirings*; Reinking, Xie, de Moura & Leijen (PLDI 2021) *Perceus: Garbage Free Reference Counting with Reuse*; Lorenzen, Leijen & Swierstra (ICFP 2023) *FP²: Fully in-Place Functional Programming*.

### 3. Modal Lexical Effect Handlers, Monoidal Rows, & Control-Flow Linearity ($F^\circ_{\text{eff}}$)
Extensible effect rows satisfy monoidal splitting $\zeta_1 \odot \zeta_2 \sim \zeta_3$, with lexically scoped capabilities `provide cap : Cap<E> = H in M` / `perform cap.op(V)` and first-class modal obligations `[E]`. Every operation declares $c \in \{\text{LinearOneShot}, \text{AbortiveOneShot}, \text{Multishot}\}$ over live continuation bindings $\Delta_{\text{live}}$:
- **`Multishot`:** $\forall (y :^q A @ (u,l,r)) \in \Delta_{\text{live}}.\ q = 0 \lor (u = \text{aliased} \land l = \text{many} \land q = \omega)$ (statically bans live `once`, `unique`, or non-$\omega$ bindings across multi-shot resumption).
- **`AbortiveOneShot`:** Every live `once` / grade-`1` / `Rel` binding requires an individual per-binding abort-only LIFO `defer` whose cleanup body is pure ($\zeta = \emptyset$) or `LinearOneShot`.
- **References:** Tang, Hillerström, Lindley & Morris (POPL 2024) *Modal Effect Types*; Brachthäuser, Schuster & Ostermann (OOPSLA 2020 / OOPSLA 2022) *Effekt: Capability-Passing Style* & *Effects, Capabilities, and Boxes*; Tang, Hillerström, McKinna, Lindley & Morris (POPL 2024) *Soundly Handling Linearity* ($F^\circ_{\text{eff}}$); Morris & McKinna (POPL 2019) *Abstracting Extensible Data Types*; Xie & Leijen (ICFP 2021) *Generalized Evidence Passing for Effect Handlers*.

### 4. CBPV Fire Triangle & Grade-0 Observational Isolation ($\text{Obs}_0$)
Core-QME stratifies pure values (`Val`) from effectful computations (`Comp`) across a three-level universe lattice:

$$
\mathcal{U} ::= \text{Exec} \mid \text{Prop}_0 \mid \text{Obs}_0,
\qquad
\text{Exec} \sqsubseteq \text{Prop}_0 \sqsubset \text{Obs}_0,
\qquad
\text{Obs}_0 \not\to \text{Exec}_{\ge 1},\quad \text{Obs}_0 \not\to \text{Prop}_0
$$

Dependent indices and definitional equality ($0\Gamma \vdash V_1 \equiv V_2 : A$) range strictly over pure terminating `Val` terms ($\zeta = \emptyset$, zero `Obs_0`), preventing Pédrot & Tabareau's Fire Triangle inconsistency ($\vdash \star : \text{false} = \text{true} \to \bot$). The erasure pass satisfies $M \Downarrow V \iff \lfloor M \rfloor_{\text{erase}} \Downarrow \lfloor V \rfloor_{\text{erase}}$ (`0 B` overhead), while interactive probes run deterministically (`Tasks.Deterministic`) and emit only hygienic `TextEdit` rewrites.
- **References:** Levy (1999 / 2004) *Call-By-Push-Value*; Pédrot & Tabareau (POPL 2020) *The Fire Triangle: How to Mix Substitution, Dependent Elimination, and Effects*; Nawrocki, Ayers & Ebner (ITP 2023) *An Extensible User Interface for Lean 4* (*ProofWidgets4*); Omar, Moon, Blinn, Cyrus, Chugh & Hammer (PLDI 2021) *Filling Typed Holes with Live GUIs* (*Hazel Livelits*); Hazel Lab (OOPSLA 2026) *Live Probes & Rich Probes*.

### 5. Verified Semantic Zoom ($M_0 \sqsubseteq_{\mathcal{T}, \kappa} M_1 \sqsubseteq \dots \sqsubseteq M_k$)
Each zoom edge establishes a machine-checked refinement judgment $\vdash M_{\text{low}} \sqsubseteq_{\mathcal{T}, \kappa}^{I, W} M_{\text{high}}$ carrying an Event-B gluing invariant $I$, explicit pure witness terms $W$, edge-local relational effect theory $\mathcal{T}$ (context-local handler exclusion), **Asymmetric Mode Collapse** (`unique` collapses freely to pure specs; `once` stays invariant unless lexically discharged), and an explicit liveness badge from the ordered lattice:

$$
\text{TI} < \text{TS} < \text{LIVE},
\qquad
\kappa_{\text{comp}} = \kappa_1 \sqcap \kappa_2 = \min(\kappa_1, \kappa_2),
\qquad
\llbracket M_1 \oplus \dots \oplus M_n \rrbracket \sqsubseteq_{\text{beh}, \kappa} \llbracket A_1 \oplus \dots \oplus A_n \rrbracket\;\text{(WET)}
$$

blocking divergence laundering (`Z-No-Launder`) while allowing bounded zero-effect sequential prefixes (`TS`) to lift validly under `LIVE` (`ts_lifts_under_live`).
- **References:** Gu, Shao et al. (OSDI 2016) *CertiKOS* (CAL/CCAL, $L_1 \vdash_R M : L_2$); Song, Cho, Kim, Kang & Hur (POPL 2023 / 2025) *Conditional Contextual Refinement* (*CCR* / *CCR 2.0*, $\langle S \vdash_\alpha M \rangle$ & Wrapper Elimination Theorem WET); Sammler et al. (POPL 2023 / 2026) *DimSum*; Xia, Zakowski, He, Hur, Malecha, Pierce & Zdancewic (POPL 2020) *Interaction Trees* (`eutt`); Abrial (2010) *Modeling in Event-B*; *Blaze* (POPL 2026) relational separation logic for algebraic effect handlers ($e_l \precsim e_r \langle \mathcal{T} \rangle \{R\}$ + context-local handler exclusion); Gäher et al. (POPL 2022) *Simuliris*; *Lion* (SOSP 2026) ghost event logs & async acceptance/fulfillment liveness.

### 6. Machine-Checked Kernel & Proof-Carrying Tier-1 SMT
Core-QME's `71` zero-sorry theorems are checked in Lean 4 `v4.37.0` strictly within $\{\text{propext}, \text{Quot.sound}, \text{Classical.choice}\}$, exported via `leanexport`, statement-verified via `con-ron --compare` against frozen `challenge.ndjson`, and independently accepted by SHA-256-pinned `leanprover/doppio` (`Doppio.sound`). Tier-1 `QF_LIA` refinement VCs keep `oxiz 0.3.4` outside the TCB behind checked-`i128` Farkas/Chvátal-Gomory and RUP/LRAT certificate verification.
- **References:** de Moura & Ullrich (CADE 2021) *The Lean 4 Theorem Prover and Programming Language*; Park, Kong & Brooker (AWS, Dec 2026) *`leanprover/doppio`* (`Doppio.sound` binary-verified x86-64 Lean checker) & `con-ron` comparator; Farkas (1902) *Theorie der einfachen Ungleichungen* (LIA unsat certificates); Cruz-Filipe, Heule, Hunt, Kaufmann & Schneider-Kamp (CADE 2017) *Efficient Certified RAT Verification* (LRAT).

---

## Honest Limits & TCB Boundary

QME enforces strict anti-cheat boundaries, but **it is pre-alpha research software with explicit, unhidden limits**:

1. **Model-to-Code Gap:** The `71` audited Lean 4 theorems (verified by `con-ron --compare` against frozen `challenge.ndjson` and SHA-256-pinned `leanprover/doppio`) mechanize the **Core-QME** kernel calculus (`QTT`, `Modes`, `Effects`, `CBPV`, `Zoom`, `Metatheory`) and the 4-layer `L0..L3` bounded channel state machines (`ChannelL0L3`, `FairLiveness`, `QttSplitting`). They do **not** mechanically verify the Rust implementation of `crates/qme-core` or the Rust/Cranelift code generators. Implementation soundness is tested empirically by Gate 1 fuzzing, `76/76` corpus/adversarial tests, and differential oracles.
2. **Tier-1 SMT Scope (LIA-Only):** `qme-smt` verifies Linear Integer Arithmetic (`QF_LIA`) and boolean constraints via independent Farkas/LRAT certificate checking. Nonlinear integer arithmetic, IEEE-754 `Float`, and `String` predicates intentionally fail closed (`E-SMT-Unproved` / `E-Spec-StringLogic`) rather than trusting unchecked solver output.
3. **Constant-Time (`secret`) Backend Caveat:** `secret` enforces *source-level* non-interference only. Downstream optimizers in LLVM (`rustc -O3`) and Cranelift are **not** formally constant-time preserving and may re-introduce branches or timing channels; hardware microarchitectural side channels are outside the type system. See [`SECURITY.md`](SECURITY.md).
4. **Backend & Standard Library Scope:** Direct Cranelift (`--backend cranelift`) currently compiles numeric, array, and tuple workloads (structs, enums, strings, and user-defined effect handlers compile through `--backend rust`). DWARF debug info, `HashMap`, networking, multi-file codegen linking, and multi-threaded OS threads/atomics are not yet implemented (`ADR-001`, `ADR-003`, `ADR-026`).
5. **Explicit Trusted Computing Base (TCB):** `crates/qme-smt/src/kernel.rs` (small Rust Farkas/LRAT verifier — `oxiz` itself is *outside* the TCB), `crates/qme-core` & `codegen_cranelift.rs`, `crates/qme-core/src/runtime_tcb/wasm_alloc.rs` (optional single-threaded `#![no_std]` Wasm32 segregated free-list allocator shim emitted under `--no-std` with `// SAFETY:` invariants and `+atomics` compile-time guard, `ADR-028`), `rustc`/LLVM or `cranelift-codegen` + system `cc` linker, pinned `leanprover/doppio` binary (`sha256=ad803a392c206e5ace44983dac0fac5e2b6b59371b280e47b41e69c58fa17bfa`) + `con-ron`, and OS/hardware. All 7 workspace crates enforce `#![forbid(unsafe_code)]`.

---

## Workspace Layout

| Crate / Path | Role |
|---|---|
| [`crates/qme-core`](crates/qme-core/) | Lexer, parser, Core-QME QTT/Mode/Effect/CT/SMT/Zoom checker, `comptime` folder, Grade-0 eraser, evaluator, & Rust/`--no-std` codegen (`#![forbid(unsafe_code)]`) |
| [`crates/qme-salsa`](crates/qme-salsa/) | Content-addressed incremental query engine (`salsa 0.29`) with 2-tier cross-module signature/body early cutoff |
| [`crates/qme-smt`](crates/qme-smt/) | Pure-Rust `oxiz 0.3.4` adapter isolated behind an independent fail-closed Farkas/LRAT proof-checker kernel |
| [`crates/qme-viz`](crates/qme-viz/) | Zero-JS pure-Rust Grade-0 (`Obs_0`) headless SVG/HTML snapshot & Wasm projection engine |
| [`crates/qme-harness`](crates/qme-harness/) | `qme` / `qme-harness` CLI, LSP, Cranelift x86-64 ELF backend, Three-Gate runners (`gate1`/`gate2`/`gate3`/`wasm-bench`), `rmcp` MCP server, & ACP bridge |
| [`crates/qme-hooks`](crates/qme-hooks/) | Compiled fail-closed workspace governance & frozen-spec guard CLI |
| [`crates/qme-web`](crates/qme-web/) | Pure-Rust Leptos 0.8 + Trunk + WebMCP client-side Wasm playground & interactive Semantic Zoom Explorer |
| [`proofs/`](proofs/) | Lean 4 `v4.37.0` Core-QME metatheory & Semantic Zoom proofs (`71` audited theorems, `0` sorry) |
| [`specs/`](specs/) | Frozen Stage A/B specifications & `SHA256SUMS` integrity manifest |
| [`examples/`](examples/) | `37` runnable systems/crypto/async examples + `39` must-fail adversarial exploit tests |

## Further Reading

- **Milestone Verification Walkthrough & Receipts:** [`walkthrough.md`](walkthrough.md)
- **Architecture Decision & Tradeoff Log (`ADR-001`–`ADR-028`):** [`docs/decisions.md`](docs/decisions.md)
- **Core-QME Kernel Calculus Grammar & Judgments (Frozen):** [`specs/core_qme_calculus.md`](specs/core_qme_calculus.md)
- **Verified Semantic Zoom Contract (Frozen):** [`specs/semantic_zoom_contract.md`](specs/semantic_zoom_contract.md)
- **Research Baseline & Literature Synthesis (Immutable):** [`docs/research_baseline.md`](docs/research_baseline.md)
- **Contributing & Adversarial Roasting Guide:** [`CONTRIBUTING.md`](CONTRIBUTING.md)
- **Security Policy & TCB Boundary:** [`SECURITY.md`](SECURITY.md)
- **License:** [Apache-2.0](LICENSE)
