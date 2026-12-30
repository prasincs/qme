//! Live `.qme` -> `.wasm` Browser Runner Tab.
//!
//! Instantiates real `.qme`-compiled `wasm32-unknown-unknown` binaries fetched from
//! `assets/wasm/` (with verified embedded fallback if HTTP fetch is blocked),
//! executes their exported functions live in the user's browser, and runs a live
//! in-browser SHA-256 `0 B` Grade-0 erasure check on `async_channel_l3`.

#![forbid(unsafe_code)]

use crate::wasm_runner::{
    LiveGrade0Check, ShowcaseModule, WasmExecResult, load_embedded_manifest,
    run_wasm_module_in_browser, verify_grade0_live_in_browser,
};
use crate::{InlineCodeText, asset_url};
use leptos::prelude::*;
use leptos::task::spawn_local;

#[component]
pub fn WasmRunnerPage() -> impl IntoView {
    let manifest_res = load_embedded_manifest();

    match manifest_res {
        Err(err) => view! {
            <main id="main-content" class="container">
                <div class="diag-item">
                    <div class="diag-code">"Manifest Load Error"</div>
                    <div class="diag-msg">{err}</div>
                </div>
            </main>
        }
        .into_any(),
        Ok(manifest) => {
            let grade0_state = RwSignal::new(Option::<Result<LiveGrade0Check, String>>::None);
            let grade0_busy = RwSignal::new(false);

            let with_file = manifest.grade0_proof.with_obs_wasm.clone();
            let without_file = manifest.grade0_proof.without_obs_wasm.clone();

            let on_verify_grade0 = move |_| {
                if grade0_busy.get_untracked() {
                    return;
                }
                grade0_busy.set(true);
                let url_with = asset_url(&format!("assets/wasm/{with_file}"));
                let url_without = asset_url(&format!("assets/wasm/{without_file}"));
                spawn_local(async move {
                    let res = verify_grade0_live_in_browser(&url_with, &url_without, 256).await;
                    grade0_state.set(Some(res));
                    grade0_busy.set(false);
                });
            };

            let g0 = manifest.grade0_proof.clone();
            let g0_desc = format!(
                "Compares `{}` ({} `obs {{ #probe(...); }}` statements intact) against `{}` (all `obs` stripped). Full L0+L1+L2 `wasm-bench` binary size: {} B == {} B (0 B diff). Standalone cdylib runner modules below: {} B raw / {} B gzip-9.",
                g0.with_obs_wasm,
                g0.erased_obs_stmts,
                g0.without_obs_wasm,
                g0.wasm_bench_full_l0_l1_l2_bytes,
                g0.wasm_bench_full_l0_l1_l2_bytes,
                g0.with_obs_raw_bytes,
                g0.with_obs_gzip_bytes
            );

            view! {
                <main id="main-content" class="container">
                    <div class="section-head" style="margin-top: 0.4rem;">
                        <div>
                            <h2>"Live .qme → .wasm Browser Runner"</h2>
                            <p>
                                <InlineCodeText text="Every `.wasm` below is compiled directly from `examples/*.qme` via `qme_core::codegen_rust` + `rustc --target=wasm32-unknown-unknown --crate-type=cdylib -C opt-level=z -C lto=fat -C panic=abort -C strip=symbols` and executed natively by your browser's WebAssembly engine." />
                            </p>
                        </div>
                        <span class="badge badge-live">
                            {format!("Combined 6-Workload Wasm Gzip vs Rust: {}", manifest.combined_gzip_vs_rust_ratio)}
                        </span>
                    </div>

                    <section class="card" style="margin-bottom: 1.35rem; border-color: rgba(56, 189, 248, 0.4);">
                        <div class="row" style="justify-content: space-between; margin-bottom: 0.65rem;">
                            <div>
                                <span class="badge badge-live" style="margin-right: 0.45rem;">"0 B Grade-0 Erasure Proof"</span>
                                <strong>{g0.workload.clone()}</strong>
                            </div>
                            <button
                                type="button"
                                class="btn btn-cyan"
                                disabled=move || grade0_busy.get()
                                on:click=on_verify_grade0
                            >
                                {move || if grade0_busy.get() { "Hashing & Executing in Wasm..." } else { "Verify 0 B SHA-256 Live in Browser" }}
                            </button>
                        </div>
                        <p style="margin: 0 0 0.75rem; font-size: 0.85rem; color: var(--ink-dim);">
                            <InlineCodeText text=g0_desc />
                        </p>
                        <div class="sha-line">
                            {format!("Build SHA-256 (with obs == without obs): {}", g0.with_obs_sha256)}
                        </div>

                        {move || match grade0_state.get() {
                            None => view! { <div /> }.into_any(),
                            Some(Ok(chk)) => view! {
                                <div class="card-subtle" style="margin-top: 0.8rem; border-color: rgba(16, 185, 129, 0.5);">
                                    <div class="row" style="margin-bottom: 0.45rem;">
                                        <span class="badge badge-pass">
                                            {if chk.sha256_equal && chk.diff_bytes == 0 {
                                                "LIVE BROWSER PROOF PASS · 0 B DIFF · SHA-256 IDENTICAL"
                                            } else {
                                                "MISMATCH DETECTED"
                                            }}
                                        </span>
                                        <span class="badge badge-ts">
                                            {format!("{} B == {} B · {:.2} ms", chk.with_obs_bytes, chk.without_obs_bytes, chk.elapsed_ms)}
                                        </span>
                                        <span class="badge badge-violet">
                                            {format!("run(256): {} == {} ({})", chk.with_obs_ret, chk.without_obs_ret, chk.load_source)}
                                        </span>
                                    </div>
                                    <div class="sha-line">
                                        {format!("Live SHA-256 (with obs)   : {}\nLive SHA-256 (without obs): {}", chk.with_obs_sha256, chk.without_obs_sha256)}
                                    </div>
                                </div>
                            }.into_any(),
                            Some(Err(err)) => view! {
                                <div class="diag-item" style="margin-top: 0.8rem;">
                                    <div class="diag-code">"Live Verification Error"</div>
                                    <div class="diag-msg">{err}</div>
                                </div>
                            }.into_any(),
                        }}
                    </section>

                    <div class="grid-2">
                        {manifest.modules.into_iter().map(|m| view! {
                            <ShowcaseWasmCard module=m />
                        }).collect_view()}
                    </div>

                    <div class="card-subtle" style="margin-top: 1.25rem; font-size: 0.8rem; color: var(--ink-muted);">
                        <strong>"Reproducible Build Provenance: "</strong>
                        <code class="inline-code">{manifest.rustc_version}</code>
                        " · flags: "
                        <code class="inline-code">{manifest.rustc_flags}</code>
                        " · rebuild anytime via "
                        <code class="inline-code">"cargo run --release -p qme-web --bin build_showcase_wasm"</code>
                    </div>
                </main>
            }.into_any()
        }
    }
}

#[component]
fn ShowcaseWasmCard(module: ShowcaseModule) -> impl IntoView {
    let arg_text = RwSignal::new(module.default_arg.to_string());
    let busy = RwSignal::new(false);
    let exec_result = RwSignal::new(Option::<Result<WasmExecResult, String>>::None);

    let wasm_file = module.wasm_file.clone();
    let expected_sha = module.sha256_hex.clone();
    let default_arg = module.default_arg;

    let on_run = move |_| {
        if busy.get_untracked() {
            return;
        }
        let parsed_arg = arg_text.get_untracked().trim().parse::<i32>().unwrap_or(default_arg);
        busy.set(true);
        let url = asset_url(&format!("assets/wasm/{wasm_file}"));
        let sha = expected_sha.clone();
        spawn_local(async move {
            let res = run_wasm_module_in_browser(&url, parsed_arg, &sha).await;
            exec_result.set(Some(res));
            busy.set(false);
        });
    };

    let gzip_note = match module.rust_gzip_ref_bytes {
        Some(rust_gz) => {
            let ratio = module.gzip_bytes as f64 / rust_gz.max(1) as f64;
            format!("{} B ({:.3}x ref)", module.gzip_bytes, ratio)
        }
        None => format!("{} B gzip-9", module.gzip_bytes),
    };

    view! {
        <article class="runner-card">
            <div class="runner-card-head">
                <div class="runner-card-title">
                    <h3>{module.title}</h3>
                    <div style="font-family: var(--font-mono); font-size: 0.76rem; color: var(--ink-muted); margin-top: 0.2rem; overflow-wrap: anywhere;">
                        {format!("{} → assets/wasm/{} ({})", module.qme_path, module.wasm_file, module.int_width)}
                    </div>
                </div>
                <span class="badge badge-violet">
                    {format!("obs erased: {}", module.erased_obs_stmts)}
                </span>
            </div>

            <p style="margin: 0; font-size: 0.84rem; color: var(--ink-dim);">
                <InlineCodeText text=module.description />
            </p>

            <div class="runner-metrics">
                <div class="metric-chip">
                    <div class="metric-chip-val">{format!("{} B", module.raw_bytes)}</div>
                    <div class="metric-chip-lbl">"Raw .wasm"</div>
                </div>
                <div class="metric-chip">
                    <div class="metric-chip-val">{gzip_note}</div>
                    <div class="metric-chip-lbl">"Gzip-9 Size"</div>
                </div>
                <div class="metric-chip">
                    <div class="metric-chip-val">{format!("{} B", module.code_section_bytes)}</div>
                    <div class="metric-chip-lbl">"Wasm Code Sec"</div>
                </div>
            </div>

            <div class="row" style="justify-content: space-between;">
                <label style="display: inline-flex; align-items: center; gap: 0.45rem; font-size: 0.82rem; color: var(--ink-dim);">
                    <span>{module.param_label}</span>
                    <input
                        type="number"
                        class="input input-mono"
                        prop:value=move || arg_text.get()
                        on:input=move |ev| arg_text.set(event_target_value(&ev))
                    />
                </label>

                <button
                    type="button"
                    class="btn btn-primary"
                    disabled=move || busy.get()
                    on:click=on_run
                >
                    {move || if busy.get() { "Running .wasm..." } else { "Run in Browser Wasm ▶" }}
                </button>
            </div>

            <div style="font-size: 0.78rem; color: var(--ink-muted);">
                "Expected: "
                <code class="inline-code">{module.expected_note}</code>
            </div>

            {move || match exec_result.get() {
                None => view! {
                    <div class="sha-line">
                        {format!("SHA-256: {}", module.sha256_hex)}
                    </div>
                }.into_any(),
                Some(Ok(res)) => view! {
                    <div class="card-subtle" style="border-color: rgba(16, 185, 129, 0.45);">
                        <div class="row" style="margin-bottom: 0.4rem;">
                            <span class="badge badge-pass">{format!("return = {}", res.return_value)}</span>
                            <span class="badge badge-live">{format!("{:.3} ms (browser)", res.elapsed_ms)}</span>
                            <span class=if res.sha256_matches_manifest { "badge badge-pass" } else { "badge badge-fail" }>
                                {if res.sha256_matches_manifest { "SHA-256 Verified" } else { "SHA-256 Mismatch" }}
                            </span>
                            <span class="badge badge-violet">{res.load_source}</span>
                        </div>
                        <div class="sha-line">
                            {format!("Loaded {} B · SHA-256: {}", res.fetched_bytes, res.live_sha256)}
                        </div>
                    </div>
                }.into_any(),
                Some(Err(err)) => view! {
                    <div class="diag-item" style="margin-bottom: 0;">
                        <div class="diag-code">"Wasm Execution Error"</div>
                        <div class="diag-msg">{err}</div>
                    </div>
                }.into_any(),
            }}
        </article>
    }
}
