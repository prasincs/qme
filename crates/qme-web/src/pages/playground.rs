//! Interactive `.qme` Playground Tab (Full `qme-core` + `qme-smt` + `qme-viz` in Local Wasm).

#![forbid(unsafe_code)]

use crate::engine::{PlaygroundAnalysis, emit_rust_erased, run_source};
use crate::examples::{CURATED_EXAMPLES, ExampleKind, find_example};
use crate::highlight::highlight_qme_html;
use crate::{InlineCodeText, PlaygroundState};
use leptos::prelude::*;
use qme_core::codegen_rust::IntWidth;
use wasm_bindgen::JsCast;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum OutputTab {
    Diagnostics,
    ModeGraph,
    EffectTree,
    ZoomLattice,
    RunOutput,
    EmittedRust,
}

#[component]
pub fn PlaygroundPage() -> impl IntoView {
    let state = use_context::<PlaygroundState>().unwrap_or_else(PlaygroundState::new_default);
    let selected_id = state.selected_id;
    let source = state.source;
    let int_width_128 = state.int_width_128;
    let collapse_trivial = state.collapse_trivial;
    let analysis = state.analysis;
    let eval_result = state.eval_result;
    let rust_result = state.rust_result;
    let active_tab = RwSignal::new(OutputTab::Diagnostics);

    let backdrop_ref = NodeRef::<leptos::html::Pre>::new();

    let highlighted_html = Memo::new(move |_| highlight_qme_html(&source.get()));

    let do_check = move || {
        state.recheck();
    };

    let on_select_example = move |new_id: String| {
        let ex = find_example(&new_id);
        state.load_example(ex);
        active_tab.set(OutputTab::Diagnostics);
    };

    let on_run = move |_| {
        let ex = find_example(&selected_id.get_untracked());
        let src = source.get_untracked();
        state.recheck();
        let res = run_source(&src, ex.default_entry, ex.default_int_arg);
        eval_result.set(Some(res));
        active_tab.set(OutputTab::RunOutput);
    };

    let on_visualize = move |_| {
        do_check();
        let has_zoom = analysis.get_untracked().zoom_lattice_svg.is_some();
        active_tab.set(if has_zoom {
            OutputTab::ZoomLattice
        } else {
            OutputTab::ModeGraph
        });
    };

    let on_emit_rust = move |_| {
        do_check();
        let src = source.get_untracked();
        let width = if int_width_128.get_untracked() {
            IntWidth::I128
        } else {
            IntWidth::I64
        };
        rust_result.set(Some(emit_rust_erased(&src, width)));
        active_tab.set(OutputTab::EmittedRust);
    };

    let sync_scroll = move |ev: web_sys::Event| {
        if let Some(target) = ev.target()
            && let Ok(ta) = target.dyn_into::<web_sys::HtmlTextAreaElement>()
            && let Some(pre) = backdrop_ref.get()
        {
            pre.set_scroll_top(ta.scroll_top());
            pre.set_scroll_left(ta.scroll_left());
        }
    };

    view! {
        <main id="main-content" class="container-wide">
            <div class="playground-toolbar">
                <div class="row" style="flex: 1 1 22rem;">
                    <label for="example-picker" style="font-size: 0.84rem; font-weight: 600; color: var(--ink-dim);">
                        "Example:"
                    </label>
                    <select
                        id="example-picker"
                        class="select"
                        style="min-width: 20rem; max-width: 100%;"
                        prop:value=move || selected_id.get()
                        on:change=move |ev| {
                            let val = event_target_value(&ev);
                            on_select_example(val);
                        }
                    >
                        <optgroup label="Must-Pass Verified Showcases">
                            {CURATED_EXAMPLES
                                .iter()
                                .filter(|e| e.kind == ExampleKind::Showcase)
                                .map(|ex| view! { <option value=ex.id>{ex.label}</option> })
                                .collect_view()}
                        </optgroup>
                        <optgroup label="Adversarial Must-Fail Soundness Suite">
                            {CURATED_EXAMPLES
                                .iter()
                                .filter(|e| e.kind == ExampleKind::Adversarial)
                                .map(|ex| view! { <option value=ex.id>{ex.label}</option> })
                                .collect_view()}
                        </optgroup>
                    </select>
                </div>

                <div class="row">
                    <button
                        type="button"
                        class="btn btn-primary"
                        on:click=move |_| {
                            do_check();
                            active_tab.set(OutputTab::Diagnostics);
                        }
                    >
                        "Check (SMT + Modes)"
                    </button>
                    <button type="button" class="btn btn-emerald" on:click=on_run>
                        "Run (Eval)"
                    </button>
                    <button type="button" class="btn btn-cyan" on:click=on_visualize>
                        "Visualize (Obs_0 SVG)"
                    </button>
                    <button type="button" class="btn" on:click=on_emit_rust>
                        "Emit Rust (Grade-0 Erased)"
                    </button>
                </div>
            </div>

            {move || {
                let ex = find_example(&selected_id.get());
                view! {
                    <div class="card-subtle" style="margin-bottom: 1rem; display: flex; justify-content: space-between; align-items: center; gap: 0.75rem; flex-wrap: wrap;">
                        <div style="font-size: 0.85rem; color: var(--ink-dim);">
                            <strong style="color: var(--ink);">{ex.path}</strong>
                            " — "
                            <InlineCodeText text=ex.summary />
                        </div>
                        <div class="row">
                            <label style="display: inline-flex; align-items: center; gap: 0.35rem; font-size: 0.78rem; color: var(--ink-dim); cursor: pointer;">
                                <input
                                    type="checkbox"
                                    prop:checked=move || collapse_trivial.get()
                                    on:change=move |ev| {
                                        collapse_trivial.set(event_target_checked(&ev));
                                        do_check();
                                    }
                                />
                                "Collapse trivial shared bindings"
                            </label>
                            <label style="display: inline-flex; align-items: center; gap: 0.35rem; font-size: 0.78rem; color: var(--ink-dim); cursor: pointer;">
                                <input
                                    type="checkbox"
                                    prop:checked=move || int_width_128.get()
                                    on:change=move |ev| int_width_128.set(event_target_checked(&ev))
                                />
                                "Emit i128"
                            </label>
                        </div>
                    </div>
                }
            }}

            <div class="playground-grid">
                <section class="editor-shell" aria-label="Core-QME source editor">
                    <div class="pane-header">
                        <div class="row">
                            <strong>".qme Source Editor"</strong>
                            <span class="badge badge-violet">"Pure-Rust Lexer Highlight"</span>
                        </div>
                        <span class="mono" style="font-family: var(--font-mono); font-size: 0.75rem;">
                            {move || format!("{} lines · SHA256 {}..", source.get().lines().count(), &analysis.get().source_sha256[..12])}
                        </span>
                    </div>

                    <div class="code-editor-stack">
                        <pre
                            node_ref=backdrop_ref
                            class="code-editor-backdrop"
                            aria-hidden="true"
                        ><code inner_html=move || highlighted_html.get()></code></pre>
                        <textarea
                            class="code-editor-textarea"
                            aria-label="Core-QME source code"
                            spellcheck="false"
                            autocomplete="off"
                            autocapitalize="off"
                            prop:value=move || source.get()
                            on:input=move |ev| source.set(event_target_value(&ev))
                            on:scroll=sync_scroll
                        />
                    </div>
                </section>

                <section class="output-shell" aria-label="Verification diagnostics and visualizations">
                    <div class="pane-header">
                        {move || {
                            let a = analysis.get();
                            view! {
                                <div class="row">
                                    {if a.ok {
                                        view! { <span class="badge badge-pass">"VERIFIED PASS (0 errors)"</span> }.into_any()
                                    } else {
                                        view! {
                                            <span class="badge badge-fail">
                                                {format!("REJECTED ({} diagnostic(s))", a.diagnostics.len())}
                                            </span>
                                        }.into_any()
                                    }}
                                    <span class="badge badge-ts">
                                        {format!("SMT Discharged: {}", a.smt_discharged)}
                                    </span>
                                    {a.zoom_badges.into_iter().map(|z| {
                                        let cls = if z.badge == "LIVE" {
                                            "badge badge-live"
                                        } else if z.badge == "TS" {
                                            "badge badge-ts"
                                        } else {
                                            "badge badge-violet"
                                        };
                                        view! { <span class=cls>{format!("{}: {}", z.label, z.badge)}</span> }
                                    }).collect_view()}
                                </div>
                            }
                        }}
                    </div>

                    <div class="tab-strip" role="tablist">
                        <button
                            type="button"
                            class=move || if active_tab.get() == OutputTab::Diagnostics { "tab-btn active" } else { "tab-btn" }
                            on:click=move |_| active_tab.set(OutputTab::Diagnostics)
                        >
                            "Diagnostics & Summary"
                        </button>
                        <button
                            type="button"
                            class=move || if active_tab.get() == OutputTab::ModeGraph { "tab-btn active" } else { "tab-btn" }
                            on:click=move |_| active_tab.set(OutputTab::ModeGraph)
                        >
                            "Mode Graph SVG"
                        </button>
                        <button
                            type="button"
                            class=move || if active_tab.get() == OutputTab::EffectTree { "tab-btn active" } else { "tab-btn" }
                            on:click=move |_| active_tab.set(OutputTab::EffectTree)
                        >
                            "Effect Tree SVG"
                        </button>
                        <button
                            type="button"
                            class=move || if active_tab.get() == OutputTab::ZoomLattice { "tab-btn active" } else { "tab-btn" }
                            on:click=move |_| active_tab.set(OutputTab::ZoomLattice)
                        >
                            "Zoom Lattice SVG"
                        </button>
                        <button
                            type="button"
                            class=move || if active_tab.get() == OutputTab::RunOutput { "tab-btn active" } else { "tab-btn" }
                            on:click=move |_| active_tab.set(OutputTab::RunOutput)
                        >
                            "Eval Output"
                        </button>
                        <button
                            type="button"
                            class=move || if active_tab.get() == OutputTab::EmittedRust { "tab-btn active" } else { "tab-btn" }
                            on:click=move |_| active_tab.set(OutputTab::EmittedRust)
                        >
                            "Erased Rust"
                        </button>
                    </div>

                    <div class="output-body">
                        {move || match active_tab.get() {
                            OutputTab::Diagnostics => render_diagnostics_panel(analysis.get()).into_any(),
                            OutputTab::ModeGraph => {
                                let a = analysis.get();
                                view! {
                                    <div>
                                        <p style="margin: 0 0 0.7rem; font-size: 0.82rem; color: var(--ink-dim);">
                                            {format!(
                                                "Grade-0 Obs_0 Ownership Mode Graph (resource-critical nodes: {}, collapsed shared bindings: {})",
                                                a.resource_critical_count, a.collapsed_shared_count
                                            )}
                                        </p>
                                        <div class="svg-stage" inner_html=a.mode_graph_svg></div>
                                    </div>
                                }.into_any()
                            }
                            OutputTab::EffectTree => {
                                let a = analysis.get();
                                view! {
                                    <div>
                                        <p style="margin: 0 0 0.7rem; font-size: 0.82rem; color: var(--ink-dim);">
                                            {format!("Lexical Effect Scope Tree ({} declared effect(s))", a.effect_count)}
                                        </p>
                                        <div class="svg-stage" inner_html=a.effect_tree_svg></div>
                                    </div>
                                }.into_any()
                            }
                            OutputTab::ZoomLattice => {
                                let a = analysis.get();
                                match a.zoom_lattice_svg {
                                    Some(svg) => view! {
                                        <div>
                                            <p style="margin: 0 0 0.7rem; font-size: 0.82rem; color: var(--ink-dim);">
                                                "Verified Semantic Zoom Lattice (L0 <= L1 <= L2 <= L3 with explicit TI / TS / LIVE badges)"
                                            </p>
                                            <div class="svg-stage" inner_html=svg></div>
                                        </div>
                                    }.into_any(),
                                    None => view! {
                                        <div class="card-subtle">
                                            <p style="margin: 0; font-size: 0.86rem; color: var(--ink-dim);">
                                                <InlineCodeText text="This module has no explicit `zoom` / `zoom_chain` declarations. Try selecting " />
                                                <strong>"4-Layer Bounded Channel (L0..L3, LIVE)"</strong>
                                                ", "
                                                <strong>"Curve25519 Radix-Polymorphic Mul"</strong>
                                                ", or "
                                                <strong>"AES-256 Bitsliced Constant-Time"</strong>
                                                " to inspect a verified Semantic Zoom lattice!"
                                            </p>
                                        </div>
                                    }.into_any(),
                                }
                            }
                            OutputTab::RunOutput => match eval_result.get() {
                                None => view! {
                                    <div class="card-subtle">
                                        <p style="margin: 0; font-size: 0.86rem; color: var(--ink-dim);">
                                            "Click "
                                            <strong>"Run (Eval)"</strong>
                                            <InlineCodeText text=" to execute this `.qme` module locally in WebAssembly through Core-QME's fail-closed checker & evaluator." />
                                        </p>
                                    </div>
                                }.into_any(),
                                Some(Ok(out)) => view! {
                                    <div class="card-subtle" style="border-color: rgba(16, 185, 129, 0.45);">
                                        <div class="row" style="margin-bottom: 0.65rem;">
                                            <span class="badge badge-pass">"EVAL OK"</span>
                                            <span class="badge badge-ts">{format!("SMT VCs: {}", out.smt_discharged)}</span>
                                        </div>
                                        <div style="font-size: 0.82rem; color: var(--ink-dim); margin-bottom: 0.35rem;">
                                            "Entry Point: "
                                            <code class="inline-code">{out.entry_fn}</code>
                                        </div>
                                        <pre class="code-block"><code>{out.value}</code></pre>
                                    </div>
                                }.into_any(),
                                Some(Err(err)) => view! {
                                    <div class="diag-item">
                                        <div class="diag-code">"Execution Blocked (Fail-Closed)"</div>
                                        <pre class="code-block" style="margin-top: 0.5rem; white-space: pre-wrap;"><code>{err}</code></pre>
                                    </div>
                                }.into_any(),
                            },
                            OutputTab::EmittedRust => match rust_result.get() {
                                None => view! {
                                    <div class="card-subtle">
                                        <p style="margin: 0; font-size: 0.86rem; color: var(--ink-dim);">
                                            "Click "
                                            <strong>"Emit Rust (Grade-0 Erased)"</strong>
                                            <InlineCodeText text=" to lower this `.qme` program to safe `#![forbid(unsafe_code)]` Rust with all `obs`, `proof`, `spec`, and `zoom` items erased to 0 bytes." />
                                        </p>
                                    </div>
                                }.into_any(),
                                Some(Ok(emitted)) => view! {
                                    <div>
                                        <div class="row" style="margin-bottom: 0.65rem;">
                                            <span class="badge badge-pass">"#![forbid(unsafe_code)]"</span>
                                            <span class="badge badge-live">{format!("Erased Obs_0 stmts: {}", emitted.erased_obs_stmts)}</span>
                                            <span class="badge badge-violet">{format!("Comptime folded: {}", emitted.folded_comptime_calls)}</span>
                                        </div>
                                        <div class="sha-line" style="margin-bottom: 0.65rem;">
                                            {format!("Emitted Rust SHA-256: {}", emitted.sha256_hex)}
                                        </div>
                                        <pre class="code-block"><code>{emitted.rust_source}</code></pre>
                                    </div>
                                }.into_any(),
                                Some(Err(err)) => view! {
                                    <div class="diag-item">
                                        <div class="diag-code">"Codegen Blocked (Fail-Closed)"</div>
                                        <pre class="code-block" style="margin-top: 0.5rem; white-space: pre-wrap;"><code>{err}</code></pre>
                                    </div>
                                }.into_any(),
                            },
                        }}
                    </div>
                </section>
            </div>
        </main>
    }
}

fn render_diagnostics_panel(a: PlaygroundAnalysis) -> impl IntoView {
    view! {
        <div>
            <div class="runner-metrics" style="margin-bottom: 0.9rem;">
                <div class="metric-chip">
                    <div class="metric-chip-val">{a.function_count}</div>
                    <div class="metric-chip-lbl">"Checked Functions"</div>
                </div>
                <div class="metric-chip">
                    <div class="metric-chip-val">{a.smt_discharged}</div>
                    <div class="metric-chip-lbl">"SMT ProofCerts"</div>
                </div>
                <div class="metric-chip">
                    <div class="metric-chip-val">{a.effect_count}</div>
                    <div class="metric-chip-lbl">"Declared Effects"</div>
                </div>
            </div>

            {if !a.expected_errors.is_empty() {
                view! {
                    <div class="card-subtle" style="margin-bottom: 0.85rem; border-color: rgba(245, 158, 11, 0.4);">
                        <div style="font-size: 0.78rem; color: #fcd34d; font-weight: 700; margin-bottom: 0.3rem;">
                            <InlineCodeText text="Adversarial `// expect-error:` Directives in Source:" />
                        </div>
                        <div class="row">
                            {a.expected_errors.into_iter().map(|code| view! {
                                <span class="badge badge-ts">{code}</span>
                            }).collect_view()}
                        </div>
                    </div>
                }.into_any()
            } else {
                view! { <div /> }.into_any()
            }}

            {if a.diagnostics.is_empty() {
                view! {
                    <div class="card-subtle" style="border-color: rgba(16, 185, 129, 0.45);">
                        <strong style="color: #6ee7b7;">"All static invariants verified locally in WebAssembly."</strong>
                        <p style="margin: 0.35rem 0 0; font-size: 0.84rem; color: var(--ink-dim);">
                            <InlineCodeText text="QTT 5-point linearity, OxCaml 3-axis modes, Control-Flow Linearity, CBPV Fire Triangle, constant-time `secret` flow, and proof-carrying `oxiz` LIA refinements passed with 0 diagnostics." />
                        </p>
                    </div>
                }.into_any()
            } else {
                view! {
                    <div>
                        {a.diagnostics.into_iter().map(|d| view! {
                            <div class="diag-item">
                                <div class="row" style="justify-content: space-between;">
                                    <span class="diag-code">{d.code}</span>
                                    <span class="diag-loc">{format!("line {}, col {}", d.line, d.col)}</span>
                                </div>
                                <div class="diag-msg">{d.message}</div>
                            </div>
                        }).collect_view()}
                    </div>
                }.into_any()
            }}

            <div class="sha-line" style="margin-top: 0.85rem;">
                {format!("Content-addressed InfoTree SHA-256: {}", a.source_sha256)}
            </div>
        </div>
    }
}
