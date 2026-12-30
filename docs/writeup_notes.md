# Core-QME Technical Writeup & Blog Notes

Structured engineering log of concrete design insights, empirical surprises, adversarial roast lessons, and cross-ecosystem comparisons gathered during M0–M5 — curated as source material for launch posts, deep-dive blog articles, and papers.

---

## 1. Story Arc: Building a Formally-Grounded Systems Language with Continuous Adversarial Roasting

Most language prototypes look great in a README until someone writes an adversarial 10-line repro. Core-QME used an automated **Build → Independently Verify → Mercilessly Roast → Fix** loop across **6 full roast rounds**:

- **Roast #1 (Post-M2):** Caught missing base type checking, unverified callees, unattached `qme-smt`, honor-system `zoom` checkboxes (`via lexical_defer`), and no `"hello world"` strings. → Closed in M2.5 (`ADR-021`).
- **Roast #2 (Post-M3):** Caught Gate 3's hardcoded Rust 1-shot closure benchmark (`3.28 ns`), 10% OS page-fault jitter on a 7 ms single-shot sieve, `L0` LOC padded with unit tests (`570` → honest `382`), amputating L1/L2 before compiling `async_channel_l3.qme`, the `let x: Nat = -1;` ex-falso SMT contradiction, fail-open `SmtVerdict::Unknown`, and `FairLiveness.lean`'s `modL0 == modL1 == modL2` `refines_refl` shortcut. → Closed in M4 Waves 2–3 (`ADR-024`, `ADR-025`).
- **Roast #3 (Post-Wave 2):** Caught `U32` unsigned subtraction ex-falso, `% 0` modulo ex-falso, `match`-shadowing negative-to-`Nat` smuggling, shadowed `let` loop widening, early-`return` linear leaks inside `defer`, double-consume across local `provide Cancel`, and the HN kill-shot: `provide` had no user-written handler bodies (`QmeDefaultHandler_Yield` was compiler-fabricated and `multishot_branch_search` failed on targets `5`/`8`). → Closed in Wave 2.5 + Wave 3 (`ADR-024`, `ADR-025`).
- **Roast #4 (Post-Wave 3):** Live-executed breaks in handler `SmtFactEnv` ordering (`assert 1 == 2` passed), handler clause `Mode::many` capture & double-`resume` in `LinearOneShot`, `read_file`/`write_file` bypassing `! IO` / `Prop_0` / `Obs_0`, `if`-without-`else` `max`-vs-`min` linearity leaks, `blood_json_parser` (`1.72×`) & `blood_bgrep` (`1.28×`) string-indexing overhead, and 5 Cranelift backend bugs (tail `if`, unsigned `U64`, abort-only `defer`, OOB SIGSEGV, array heap leak + `opt_level="none"`). → Closed in Wave 4 (`ADR-026`).
- **Roast #5 (Post-Wave 4):** Caught 6 subtle live bypasses: Cranelift block-nested loop array UAF (`pre_loop_mark` live-slot preservation fixed peak from `40 MB` to `< 512 KB`), `qme_rt_array_alloc` multiplication overflow & `i64::MIN / -1` `SIGFPE`, post-`body` handler SMT leak & `Expr::Match` mutation invalidation, transitive `print_*` wrapper Fire Triangle/`Obs_0`/Multishot bypass, and `FieldAssign`/`IndexAssign` accidentally discharging `1 once` linear handles. → Closed in Wave 4.5 (`ADR-026`).
- **Roast #6 (Post-Wave 5):** Caught 10 real Wave-5 issues across the new functional/lazy syntax, LSP, CLI, and Wasm playground: `SmtFactEnv` stale-fact ex-falso through `lazy`/`|x|`/streams, block-wrapped `Expr::Lazy` capture bypass + `1 once Lazy` false positive, `Locality::Local` escape via `Lazy`, pre-bound effectful `Lazy<T>` smuggling into `Prop_0`/`Obs_0`/`Multishot`, bare fn ref checks in stream combinators, FBIP `base` side-effect drop + escaping `move ||`, UTF-8 multi-byte comment `col` panic in `qme-web` syntax highlighter, malformed LSP JSON-RPC handling, CLI EOF caret bounds + flag ordering, and `overview.rs` metric drift. → Closed in Wave 5.5 (`ADR-027`).

**Takeaway for writeups:** *Shipping an adversarial roaster that compiles and executes real counterexamples after every wave finds deep soundness bugs (ex-falso SMT leaks, UAFs, transitive purity bypasses) that normal unit tests and even 500-case property fuzzers miss.*

---

## 2. Headline Empirical Findings & Surprising Numbers

| Finding | Concrete Measured Data | Why It Matters for a Writeup |
|---|---|---|
| **Provable `0 B` Grade-0 (`obs`) Overhead** | Bit-identical ELF `.text`, Cranelift `.o`, AND `wasm32` (`27,500 B == 27,500 B` across live L0+L1+L2 `async_channel_l3`, `25` erased probes, identical SHA-256) | Visualizations and telemetry probes (`Obs_0`) have **literally zero runtime or binary-size tax**, verified cryptographically on x86-64 ELF and WebAssembly. |
| **Cranelift ELF Debug Binary: `13.2 KB` vs Rust `4.53 MB` (`342×` smaller)** | `sieve` Cranelift binary = `13,248 B` (`10.5 KB` stripped, `.text = 4,245 B`) in `30.8 ms` (`4.2×–10.8×` faster compile+link than `rustc`) vs Rust `-O0 -g` = `4,534,064 B` (`.text = 327,641 B`) | Honest breakdown: linking dynamic `libc` + tiny array shim avoids Rust's ~320 KB static `libstd` + ~4.1 MB DWARF/symbol footprint (with explicit caveat that Cranelift doesn't emit DWARF yet). |
| **Real User-Defined Compiled Effects at `1.28 ns/resume`** | `examples/effect_handler_bench.qme` (`10M` resumes, stateful `provide ... with { op ... }`): `1.28 ns` direct / `1.29 ns` cap-passed (`0.998×` Rust, `50/50` x86-64 insns) | Monomorphized direct-style evidence passing compiles user-written `LinearOneShot` handlers to zero-allocation native speed — while honestly noting this is synchronous evidence passing, not OS reactor stack suspension yet. |
| **Blood-Class Apps: `1.72×` → `0.95×` Rust via 3 Peepholes** | `blood_json_parser.qme`: `1.719× → 0.951×`; `blood_bgrep.qme`: `1.283× → 0.943×` against untouched safe Rust baselines | Great compiler-optimization case study: in-place `vec_pop` peephole, direct slice `str_byte_at` (dropping `Option<&u8>`), and non-negative loop-header bounds guards closed a 72% perf gap. |
| **1,000,000 LOC Cross-Module Incremental Checking in `17.5 ms`** | `qme-salsa` (`salsa 0.29`, 500 mods × 2,000 LOC, `100k` fns, `// use` graph): leaf/mid body edit = `17.4 / 17.5 ms` (`0` downstream), mid sig break = `19.0 ms` (`2` mods caught), warm no-op = `0.16 ms` | Content-addressed 2-tier `ModuleInterface` SHA-256 early cutoff scales flatly to 1M LOC (honestly noting in-process Salsa DB vs. cold CLI process spawn). |
| **Radix-Polymorphic & Boxless Systems Data Structures** | `fe25519_mul` (`0.978×`, differential-fuzzed vs `curve25519-dalek`), bitsliced `aes256_consttime` (`256/256` S-box, 0 branches), 8-ary flat B-Tree (`2.31×` vs `Vec::binary_search`), FBIP `unique` RB-Tree (`3.12×` vs `Box`) | Keeping mathematical specs separate from target layout/radix while enforcing `unique` in-place reuse and `secret` CT statically. |

---

## 3. Cross-Ecosystem Critique: Colorless Async (Rust vs. Swift 6 vs. C# vs. F# vs. Core-QME)

Key material for a dedicated **"Is Colorless Async Actually Colorless?"** post (tracked in GitHub Issue `#11`):

1. **Rust (`tokio` / `embassy` / `Pin<Future>`):**
   - *Critique of Core-QME:* Threading `c: Cap<Cancel> -> Bool ! Cancel` + `perform y.yield()` is still syntactic coloring until implicit capability passing & polymorphic effect rows (`! ρ`) land; current `1.28 ns` lowering is synchronous evidence passing (not `epoll`/`io_uring` suspension); nested `defer tx { defer rx { ... } }` + duplicate normal `close_*` is noisier than RAII `Drop`.
   - *Where Core-QME wins:* Rust's `tokio::select!` silently drops futures with sync-only `Drop` and permits `std::mem::forget` leaks (notorious for `io_uring` DMA UAFs). Core-QME's `1 once` + abort-only `defer` catches leaked/double-closed endpoints at compile time.
2. **Swift 6 (`TaskGroup`, `actor`, `~Copyable`, segmented async frames):**
   - *Critique:* `~Copyable` + `deinit` gives move-only cleanup without nested `defer` pyramids; Swift has real segmented stack-allocated async frames, `withTaskGroup`, and region-based `sending` across cores.
3. **C# (`ValueTask`, `CancellationToken`, `await using`, `IAsyncDisposable`):**
   - *Critique:* Manual `c: Cap<Cancel>` repeats C#'s 2012 `CancellationToken` drilling; C#'s flat `await using var tx = ...;` handles async disposal on both normal exit and cancellation without nesting; `ValueTask<T>` gives sync fast paths + real IOCP suspension.
4. **F# (`async { }`, `use!`, automatic cancellation propagation):**
   - *Critique:* F# has propagated cooperative cancellation tokens implicitly since 2007 with flat `use!` bindings and cold composable `Async<'T>` combinators (`Async.Parallel`, `Async.Choice`).
5. **Core-QME's Synthesis (Tracked in Issue `#11`):**
   - Flat `using tx => close_tx(tx);` (normal+abort RAII) & `defer tx => close_tx(tx);` (abort-only),
   - Implicit lexical capability passing + polymorphic effect rows (`! ρ`),
   - Real `epoll`/`io_uring` suspension backend keeping `1.3 ns` on sync fast paths + structured `spawn_group`.

---

## 4. Functional + Lazy Syntax Without Breaking Rust Compatibility

Key material for a **"Strict-by-Default + Explicit CBPV Laziness"** post (Wave 5, Issue `#4`):
- Core-QME's formal calculus is already **Call-By-Push-Value (CBPV)** (`U C` thunks vs `F V` values) + OxCaml `once`/`many`/`local`/`global` modes.
- Pervasive Haskell-style call-by-need breaks linear drop predictability, constant-time `secret` timing, and cache layout.
- Instead, pairing **strict-by-default** with `|>`, `fn = expr`, FBIP `{ ..ch, tx_closed: true }`, Rust-syntax `local` closures `|x| expr`, explicit CBPV `lazy { ... }` / `force(...)` (`once Lazy<T>` zero-box vs `many Lazy<T>` memoized), and fused zero-allocation lazy streams (`range |> filter |> map |> take |> fold`) yields functional ergonomics at `1.00×` Rust loop speed.

---

## 5. Formal Verification Honesty (5-Layer Stack & Explicit TCB)

Key material for a **"What Our 71 Lean 4 Theorems Actually Prove (and What They Don't)"** post (see the 5-layer diagram & TCB boundary in [`README.md`](../README.md) and [`SECURITY.md`](../SECURITY.md)):
- **Layer 1:** 71 zero-sorry Lean 4 theorems (`35` frozen Stage-B `CoreQME` + `36` additive `SemanticZoom` incl. 4 distinct `L0..L3` state machines & `tail_eq`) verified via `lake build` → `AxiomAudit` (`{propext, Quot.sound, Classical.choice}`) → `leanexport` (0 stderr) → `con-ron --compare` → SHA-256-pinned `doppio` (`verdict 0`, `TracerPid == 0`).
- **Layer 2:** Proof-carrying `oxiz 0.3.4` LIA SMT behind an independent fail-closed Rust proof kernel (RUP/LRAT + checked `i128` Farkas/CG, private `ProofCert` fields).
- **Explicit Limits (never hidden):** Model-to-code gap (no verified extraction from Lean to `checker.rs`), LIA-only SMT, source-level `secret` CT vs. LLVM/hardware timing channels, optional `--no-std` Wasm allocator shim (`runtime_tcb/wasm_alloc.rs`), and `rustc`/LLVM/Cranelift/OS/CPU TCB.
- **Roast #7 (Pre-Public Launch Audit):** Caught 3 real P0 bugs right before going public: a `393,216×` subnormal precision bug in `no_std` `sqrt_f64` (replaced with exact 0-ULP IEEE-754 integer-mantissa sqrt), a non-contiguous `memory_grow` OOM + missing `+atomics` guard in `QmeWasmAlloc`, and a `--crate-type=cdylib` vs `--crate-type=bin` benchmark flag mismatch in `wasm_bench.rs` and `build_showcase_wasm.rs` (fixed to 100% apples-to-apples `cdylib` vs `cdylib`, measuring honest **`1.93×` smaller than Rust `std`** and **`0.978×` Rust `no_std`**).

---

## 6. Pure-Rust Web Playground & WebMCP Visual Verification (`akshar` Architecture)

Key material for a **"Zero-JS Language Playground & WebMCP Browser Verification"** post (Issue `#3`):
- Exact `prasincs/akshar` pure-Rust web wrapper (`Leptos 0.8` CSR + `Trunk` + `[profile.wasm-release]` + GitHub Pages + Netlify PR previews) running real `.qme` → `.wasm` showcase modules AND the full `qme-core` + `qme-smt` + `qme-viz` workbench locally in the browser.
- Built-in **WebMCP (`navigator.modelContext` + `window.__qmeWebMcp`)** in pure Rust (`wasm-bindgen`, `#![forbid(unsafe_code)]`) enabling deterministic AI-agent browser verification and recorded usage videos for every web feature.

---

## 7. Post-Public Head-to-Head vs. `anomalyco/blood-benchmarks@510e46f` & Abstraction Case Studies (Issue `#12`, `ADR-029`)

Measured on `Intel(R) Xeon(R) CPU @ 2.30GHz` (`rustc 1.100.0`, `gcc 13.3.0`, 3 paired ABBA rounds after warmup) — see full writeup in [`docs/case_studies_abstractions.md`](case_studies_abstractions.md):
- **`nbody` (`N = 5,000,000`):** QME `429.65 ms` vs. verbatim `blood-benchmarks` C `-O3 -march=native` `521.20 ms` (**`0.824×`**, `1.21×` faster, `EXACT` 9-decimal parity `-0.169083134`).
- **`fannkuch-redux` (`N = 10`):** QME `339.68 ms` vs. C `-O3` `355.65 ms` (**`0.955×`**, `1.05×` faster, `EXACT` `Pfannkuchen(10) = 38`).
- **`spectral-norm` (`N = 2,500`):** Improved from v0.1 `471.75 ms` (`1.171×` C) → **`419.72 ms` (`1.034×` C)** vs. C `406.00 ms` (`EXACT` `1.274224153`) via `Array<Float, n>` safe entry reslicing (`&u[..__qme_len_n]`), `unique` `&mut [f64]` pass-through lowering, direct `usize` loop indexing, and `Nat` `/ 2` → `>> 1` strength reduction (disassembly confirms 0 bounds checks and 4× unrolling; remaining 3.4% is GCC FMA contraction vs. strict IEEE-754).
- **`binary-trees-arena` (`N = 16`):** Improved from v0.1 `145.89 ms` (`2.724×` C) → **`92.00 ms`** (`1.837×` C, **`0.633×` safe Rust**) with zero `.qme` edits via automatic Perceus local-slab hoisting + `unique` `&mut [T]` pass-through lowering → **`73.65 ms` (`1.417×` C)** vs. `c_arena.c` `51.98 ms` (`1.98×` speedup, `EXACT` `14985902`) after matching `c_arena.c`'s 8-byte `Node { u32 left, u32 right }` layout via POD `Copy` struct derivation + `Nat` depth refinement (note: `c_arena.c` actually does 1 `malloc`+`free` per tree with uninitialized 8-byte nodes and no bounds checks; QME's remaining ~21 ms is safe Rust bounds checks across ~15M recursive node visits).
- **Full v0.1 Launch Receipts:** `Gate 3 PASS [KEEP]` (`bench/results.jsonl`), `1M LOC` Salsa `18.83–20.92 ms` (`0.170 ms` warm no-op, `0` downstream), Cranelift `27.76–49.79 ms` (`4.45×–10.73×` faster than `rustc`), `#![no_std]` Wasm `20,567 B` raw / `8,171 B` gz (`1.93×` smaller than Rust `std` `cdylib`).


