//! Overview, Benchmark Scorecard, & 5-Layer Formal Verification Landing View.

#![forbid(unsafe_code)]

use crate::highlight::highlight_qme_html;
use crate::{InlineCodeText, app_route};
use leptos::prelude::*;
use leptos_router::components::A;

const HERO_SNIPPET: &str = r#"// QME (Core-QME Kernel): QTT Grades + OxCaml Modes + Modal Effects + Lazy + 0-Byte Obs
effect Yield : LinearOneShot {
  op step(acc: Int) -> Int
}

fn bounded_sieve_step(buf: 1 unique Array<Bool, n>, n: Nat) -> unique Array<Bool, n> {
  obs { #probe(n, buf); }          // Grade-0 Obs_0: erases to 0 B in native & .wasm
  proof { assert n >= 0; }         // Discharged by oxiz + fail-closed Farkas/LRAT kernel
  let fused: Int = range(0, 100) |> filter(|x| x % 2 == 0) |> map(|x| x * x) |> sum;
  return buf;
}

zoom ChannelL0ToL1 : channel_l0_send <=[TS] ChannelL1Spec {
  sequential_bounded: true;
  witness seq_view := ring_slice(buf, head, count);
  collapse mode ch: unique -> pure;
}"#;

#[component]
pub fn OverviewPage() -> impl IntoView {
    let highlighted_hero = highlight_qme_html(HERO_SNIPPET);

    view! {
        <main id="main-content" class="container">
            <section class="hero">
                <span class="hero-eyebrow">"100% Pure-Rust Toolchain · #![forbid(unsafe_code)] · Local Wasm"</span>
                <h1>"QME: Quantitative, Modal, Effectful Systems Programming"</h1>
                <p class="hero-sub">
                    <InlineCodeText text="Powered by the mechanized Core-QME kernel: Quantitative 5-point QTT linearity `{0, 1, Aff, Rel, omega}`, lifetime-free Modal OxCaml 3-axis ownership (`unique/aliased`, `once/many`, `local/global`), compiled colorless-async lexical Effects, functional/lazy pipelines (`|>`, `|x|`, `lazy`/`force`), proof-carrying `oxiz` SMT, and Verified Semantic Zoom (`L0 <= L1 <= L2 <= L3`) with provably " />
                    <strong>"0-byte"</strong>
                    " Grade-0 observational erasure."
                </p>

                <div class="hero-actions">
                    <A href=app_route("/zoom") attr:class="btn btn-primary">
                        "Try Interactive Semantic Zoom Slider →"
                    </A>
                    <A href=app_route("/playground") attr:class="btn btn-emerald">
                        "Open .qme Playground"
                    </A>
                    <A href=app_route("/wasm-runner") attr:class="btn btn-cyan">
                        "Run Real .qme → .wasm Modules"
                    </A>
                    <a
                        href="https://github.com/prasincs/qme"
                        target="_blank"
                        rel="noopener noreferrer"
                        class="btn"
                    >
                        "Source on GitHub ↗"
                    </a>
                </div>

                <div class="grid-4">
                    <div class="kpi-card">
                        <div class="kpi-value">"0.93× – 1.02×"</div>
                        <div class="kpi-label">"Native -O3 compute vs. safe Rust (Blood I/O 0.94×–1.07×)"</div>
                    </div>
                    <div class="kpi-card">
                        <div class="kpi-value">"1.93× Smaller"</div>
                        <div class="kpi-label">"Optional #![no_std] Wasm cdylib vs. Rust std (8,171 B gz)"</div>
                    </div>
                    <div class="kpi-card">
                        <div class="kpi-value">"0 B / 0 B"</div>
                        <div class="kpi-label">"Grade-0 Obs_0 binary diff (native ELF, std & no_std .wasm)"</div>
                    </div>
                    <div class="kpi-card">
                        <div class="kpi-value">"71 / 71 Thms"</div>
                        <div class="kpi-label">"Lean 4 v4.37.0 + con-ron + pinned doppio kernel (0 sorry)"</div>
                    </div>
                </div>
            </section>

            <div class="grid-2">
                <section class="card">
                    <div class="row" style="justify-content: space-between; margin-bottom: 0.7rem;">
                        <h2 style="margin: 0; font-size: 1.08rem;">"30-Second Local Quickstart"</h2>
                        <span class="badge badge-pass">"7 Pure-Rust Crates"</span>
                    </div>
                    <pre class="code-block"><code>"git clone https://github.com/prasincs/qme
cd qme

# Run full Pure-Rust test suite (7 crates) & 76/76 .qme corpus
cargo test --workspace
cargo run -p qme-harness --bin qme -- test

# Check with caret diagnostics, build no_std Wasm, or launch LSP
cargo run -p qme-harness --bin qme -- check examples/async_channel_l3.qme
cargo run -p qme-harness --bin qme -- build examples/sieve_of_eratosthenes.qme --target wasm32 --no-std
cargo run -p qme-harness --bin qme -- lsp"</code></pre>
                    <p style="margin: 0.75rem 0 0; font-size: 0.84rem; color: var(--ink-dim);">
                        <InlineCodeText text="Zero Python, zero Node.js/TypeScript/React build chains, and `#![forbid(unsafe_code)]` across all 7 workspace crates (`qme-{core,salsa,smt,viz,harness,hooks,web}`)." />
                    </p>
                </section>

                <section class="card">
                    <div class="row" style="justify-content: space-between; margin-bottom: 0.7rem;">
                        <h2 style="margin: 0; font-size: 1.08rem;">"At a Glance (Highlighted by qme-core Lexer)"</h2>
                        <span class="badge badge-live">"LIVE · TS"</span>
                    </div>
                    <pre class="code-block"><code inner_html=highlighted_hero></code></pre>
                </section>
            </div>

            <div class="section-head">
                <h2>"Verified Benchmark Scorecard (M4 Wave 4.5 + Wave 5 Public Alpha)"</h2>
                <p>
                    <InlineCodeText text="Measured via `qme-harness gate3`, `wasm-bench` (apples-to-apples cdylib), and `cross_module_compile_scale` against faithful safe Rust baselines" />
                </p>
            </div>

            <div class="table-wrap">
                <table class="bench-table">
                    <thead>
                        <tr>
                            <th>"Category"</th>
                            <th>"Workload / Target"</th>
                            <th>"QME"</th>
                            <th>"Rust Baseline"</th>
                            <th>"Ratio / Status"</th>
                        </tr>
                    </thead>
                    <tbody>
                        <tr>
                            <td><strong>"Compute (-O3 ABBA)"</strong></td>
                            <td class="mono">"nbody, fannkuch, spectral, fe25519, sieve(100k)×150"</td>
                            <td class="mono">"0.933× – 1.015×"</td>
                            <td class="mono">"1.000× safe Rust"</td>
                            <td><span class="badge badge-pass">"0.93×–1.02× (<= 1.05×)"</span></td>
                        </tr>
                        <tr>
                            <td><strong>"Real I/O Apps (-O3)"</strong></td>
                            <td class="mono">"blood_json_parser.qme / blood_bgrep.qme"</td>
                            <td class="mono">"0.951×–1.073× / 0.943×–0.999×"</td>
                            <td class="mono">"Safe Rust std"</td>
                            <td><span class="badge badge-pass">"0 B Grade-0 diff"</span></td>
                        </tr>
                        <tr>
                            <td><strong>"Compiled Effects"</strong></td>
                            <td class="mono">"effect_handler_bench.qme (10M LinearOneShot resumes)"</td>
                            <td class="mono">"1.28 – 1.29 ns/resume"</td>
                            <td class="mono">"1.29 ns (Rust)"</td>
                            <td><span class="badge badge-pass">"0.998× (<= 15 ns)"</span></td>
                        </tr>
                        <tr>
                            <td><strong>"Cranelift Direct ELF"</strong></td>
                            <td class="mono">"Direct x86-64 ELF (cranelift-object 0.135, 0 rustc)"</td>
                            <td class="mono">"30.8 – 56.5 ms · 13.2 KB ELF"</td>
                            <td class="mono">"4.53 MB Rust debug"</td>
                            <td><span class="badge badge-live">"4.2×–10.8× faster"</span></td>
                        </tr>
                        <tr>
                            <td><strong>"Incremental Salsa"</strong></td>
                            <td class="mono">"500 modules × 2,000 LOC = 1,000,000 LOC (100k fns)"</td>
                            <td class="mono">"17.4 ms body / 19.0 ms sig"</td>
                            <td class="mono">"0 downstream / 0 spurious"</td>
                            <td><span class="badge badge-pass">"0.162 ms warm no-op"</span></td>
                        </tr>
                        <tr>
                            <td><strong>"wasm32 (std bin)"</strong></td>
                            <td class="mono">"6-workload combined .wasm (-C opt-level=z lto=fat)"</td>
                            <td class="mono">"16,646 B gzip-9"</td>
                            <td class="mono">"16,513 B gzip-9"</td>
                            <td><span class="badge badge-pass">"1.008× vs Rust std"</span></td>
                        </tr>
                        <tr>
                            <td><strong>"wasm32 (#![no_std])"</strong></td>
                            <td class="mono">"6-workload combined cdylib (same flags & exports)"</td>
                            <td class="mono">"8,171 B gz (20,567 B raw)"</td>
                            <td class="mono">"15,759 B std / 8,355 B no_std"</td>
                            <td><span class="badge badge-live">"1.93× smaller (up to 7.67×)"</span></td>
                        </tr>
                        <tr>
                            <td><strong>"Grade-0 Wasm Erasure"</strong></td>
                            <td class="mono">"async_channel_l3 (std) & fe25519_mul (#![no_std])"</td>
                            <td class="mono">"27,500 B & 7,210 B exact"</td>
                            <td class="mono">"SHA-256 identical"</td>
                            <td><span class="badge badge-live">"0 B exact diff"</span></td>
                        </tr>
                        <tr>
                            <td><strong>"Semantic Zoom"</strong></td>
                            <td class="mono">"async_channel_l3.qme (L0 382 LOC / L3 13 LOC)"</td>
                            <td class="mono">"29.38× · 51 SMT VCs"</td>
                            <td class="mono">"Target >= 10.0×"</td>
                            <td><span class="badge badge-live">"TS → LIVE (WET)"</span></td>
                        </tr>
                    </tbody>
                </table>
            </div>

            <div class="section-head">
                <h2>"5-Layer Formal Verification & TCB Architecture"</h2>
                <p>"Defense-in-depth from property fuzzing through independent kernel verification — with explicit honest limits"</p>
            </div>

            <div class="card">
                <div class="layer-row">
                    <div class="layer-num">"L1"</div>
                    <div>
                        <strong>"Gate 1: Pure-Rust Property Fuzzing ("</strong><code class="inline-code">"bolero + proptest"</code><strong>")"</strong>
                        <div style="font-size: 0.84rem; color: var(--ink-dim);">
                            <InlineCodeText text="Falsifies Progress, Preservation, QTT-0 non-promotability, OxCaml mode integrity, Control-Flow Linearity, CBPV Fire Triangle, and Grade-0 erasure across the 76/76 `.qme` showcase & adversarial suite." />
                        </div>
                    </div>
                    <span class="badge badge-pass">"0 counterexamples"</span>
                </div>

                <div class="layer-row">
                    <div class="layer-num">"L2"</div>
                    <div>
                        <strong>"Proof-Carrying Tier-1 SMT ("</strong><code class="inline-code">"qme-smt / oxiz 0.3.4"</code><strong>")"</strong>
                        <div style="font-size: 0.84rem; color: var(--ink-dim);">
                            <InlineCodeText text="Untrusted solver verdicts are NEVER trusted: `ProofCert` has private fields constructible ONLY inside our independent small Rust Farkas/LRAT proof-checker kernel. Unknown or malformed outputs fail closed (`E-SMT-Unproved`)." />
                        </div>
                    </div>
                    <span class="badge badge-ts">"Fail-Closed Kernel"</span>
                </div>

                <div class="layer-row">
                    <div class="layer-num">"L3"</div>
                    <div>
                        <strong>"Static Mode, Linearity, Effect, Lazy & CT Frontend ("</strong><code class="inline-code">"qme-core"</code><strong>")"</strong>
                        <div style="font-size: 0.84rem; color: var(--ink-dim);">
                            <InlineCodeText text="Enforces `unique/once/local` duality, abortive `defer` discharge, multishot capture purity, linear `once Lazy<T>` thunks, `secret` branch/index/div taint blocking, and `Exec <= Prop_0 < Obs_0` universe isolation." />
                        </div>
                    </div>
                    <span class="badge badge-pass">"#![forbid(unsafe_code)]"</span>
                </div>

                <div class="layer-row">
                    <div class="layer-num">"L4"</div>
                    <div>
                        <strong>"Gate 2: Mechanized Lean 4 "</strong><code class="inline-code">"v4.37.0"</code><strong>" + "</strong><code class="inline-code">"con-ron"</code><strong>" + Pinned "</strong><code class="inline-code">"doppio"</code>
                        <div style="font-size: 0.84rem; color: var(--ink-dim);">
                            <InlineCodeText text="71 continuously audited Core-QME metatheory & Semantic Zoom L0–L3 theorems (`0 sorry`, axioms strictly within `{propext, Quot.sound, Classical.choice}`), comparator-verified against frozen `challenge.ndjson` (35/35 axioms) and checked by SHA-256-pinned `doppio` (`TracerPid == 0`)." />
                        </div>
                    </div>
                    <span class="badge badge-live">"verdict 0"</span>
                </div>

                <div class="layer-row" style="margin-bottom: 0;">
                    <div class="layer-num">"L5"</div>
                    <div>
                        <strong>"Frozen Spec Integrity & Fail-Closed Lifecycle Hooks ("</strong><code class="inline-code">"qme-hooks"</code><strong>")"</strong>
                        <div style="font-size: 0.84rem; color: var(--ink-dim);">
                            <InlineCodeText text="SHA-256 manifest (`specs/SHA256SUMS`, 7/7 OK) protects frozen grammar, zoom laws, axiom whitelist, and benchmark targets from silent specification weakening." />
                        </div>
                    </div>
                    <span class="badge badge-violet">"7/7 SHA256 OK"</span>
                </div>
            </div>

            <div class="card" style="margin-top: 1.15rem; border-color: rgba(245, 158, 11, 0.35);">
                <div class="row" style="justify-content: space-between; margin-bottom: 0.45rem;">
                    <h3 style="margin: 0; font-size: 0.98rem; color: #fcd34d;">"Honest TCB Boundary & Current Limits"</h3>
                    <span class="badge badge-ts">"v0.1 Alpha · Transparent Scope"</span>
                </div>
                <p style="margin: 0; font-size: 0.86rem; color: var(--ink-dim);">
                    <InlineCodeText text="QME's TCB includes `rustc`/LLVM (or `cranelift-object` + system `cc` linker), the small Rust SMT certificate verifier (`qme-smt::kernel`), the Lean 4 `leanexport` + `con-ron`/`doppio` chain, the browser WebAssembly VM, and—exclusively when opting into `--target wasm32 --no-std`—the standalone single-threaded `QmeWasmAlloc` allocator template (`crates/qme-core/src/runtime_tcb/wasm_alloc.rs`, guarded at compile time against `+atomics`; all 7 workspace crates themselves retain `#![forbid(unsafe_code)]`). Constant-time `secret` enforcement operates at source/AST level (downstream LLVM/Cranelift/CPU microarchitectural leaks remain out-of-TCB). Cranelift currently lowers numeric/array/tuple compute (structs/enums/strings/effects use `--backend rust`); DWARF debuginfo, `HashMap`, networking, and OS threads are post-v0.1 roadmap items." />
                </p>
            </div>
        </main>
    }
}
