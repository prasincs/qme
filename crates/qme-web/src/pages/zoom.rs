//! Interactive Verified Semantic Zoom Slider (`/zoom`).
//!
//! Lets users slide smoothly across all four verified refinement layers (`L0 <=[TS] L1 <=[LIVE] L2 <=[LIVE] L3`)
//! of the real `examples/async_channel_l3.qme` 4-layer colorless-async bounded FIFO channel,
//! inspecting the live-verified `.qme` code slice, Event-B gluing invariant & witness,
//! Asymmetric Mode Collapse, Context-Local Effect Collapse, and live `qme-viz` Semantic Zoom Lattice SVG.

#![forbid(unsafe_code)]

use crate::engine::analyze_source;
use crate::examples::find_example;
use crate::highlight::highlight_qme_html;
use crate::{InlineCodeText, PlaygroundState, app_route};
use leptos::prelude::*;
use leptos_router::NavigateOptions;
use leptos_router::hooks::use_navigate;

/// Static metadata describing each of the 4 verified refinement layers of `examples/async_channel_l3.qme`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ZoomLayerSpec {
    pub index: u8,
    pub code: &'static str,
    pub short_title: &'static str,
    pub full_title: &'static str,
    pub badge_label: &'static str,
    pub badge_class: &'static str,
    pub loc_label: &'static str,
    pub compression_label: &'static str,
    pub modes_summary: &'static str,
    pub effects_summary: &'static str,
    pub edge_name: &'static str,
    pub gluing_invariant: &'static str,
    pub witness_term: &'static str,
    pub collapse_rules: &'static str,
    pub summary: &'static str,
    pub start_marker: &'static str,
    pub end_marker: &'static str,
    pub contract_start_marker: &'static str,
    pub contract_end_marker: &'static str,
}

pub const ZOOM_LAYERS: [ZoomLayerSpec; 4] = [
    ZoomLayerSpec {
        index: 0,
        code: "L0",
        short_title: "Concrete Ring Buffer",
        full_title: "L0 · Concrete Perceus Ring-Buffer Channel",
        badge_label: "L0 Concrete",
        badge_class: "badge badge-violet",
        loc_label: "382 code LOC",
        compression_label: "1.00× baseline",
        modes_summary: "`unique ChannelL0`, `unique Array<Int, cap>` (in-place Perceus reuse)",
        effects_summary: "Pure deterministic state transitions (`! ∅`)",
        edge_name: "Base Implementation (`channel_l0_*`)",
        gluing_invariant: "`cap > 0 && count <= cap && head < cap && tail < cap && tail == (head + count) % cap`",
        witness_term: "Concrete circular buffer `buf[0..cap)` with wrap-around cursors `head`, `tail`, `count`",
        collapse_rules: "None yet — full machine-level ownership & bounds proofs discharged by `qme-smt` (`oxiz` + Farkas kernel).",
        summary: "Zero-allocation Perceus `unique` ring buffer with modular wrap-around indexing, non-losing closed rejection `SendResult::Closed(v)`, exact FIFO drain on `close_rx`, and 25 Grade-0 `obs { #probe(...); }` instrumentation hooks (0 B binary overhead).",
        start_marker: "// === LAYER L0 START ===",
        end_marker: "// === LAYER L0 END ===",
        contract_start_marker: "zoom ChannelL0ToL1",
        contract_end_marker: "zoom ChannelL1ToL2",
    },
    ZoomLayerSpec {
        index: 1,
        code: "L1",
        short_title: "Owned Sequence Step",
        full_title: "L1 · Owned Sequence Abstraction (L0 <=[TS] L1)",
        badge_label: "<=[TS] Trace Safety",
        badge_class: "badge badge-ts",
        loc_label: "15 code LOC",
        compression_label: "25.5× vs L0",
        modes_summary: "`unique` channel collapsed to pure sequence view (`ch: unique -> pure`)",
        effects_summary: "Declares `Yield : LinearOneShot` & `Cancel : AbortiveOneShot`",
        edge_name: "Edge `ChannelL0ToL1 : channel_l0_send <=[TS] channel_l1_owned_step`",
        gluing_invariant: "`cap > 0 && count <= cap && head < cap && tail < cap` (`sequential_bounded: true`)",
        witness_term: "`slot_idx := (tail + 1) % cap` · `ring_seq := to_seq(buf, head, count, cap)`",
        collapse_rules: "Asymmetric Mode Collapse: `ch: unique -> pure` collapses freely once ring-buffer aliasing is discharged (`TS` lifts under `LIVE` via `ts_lifts_under_live`).",
        summary: "Hides circular-buffer wrap-around arithmetic behind an Event-B gluing witness `ring_seq := to_seq(buf, head, count, cap)`. `unique` heap ownership collapses freely without losing safety or determinism.",
        start_marker: "// === LAYERS L1 & L2:",
        end_marker: "fn channel_l2_async_session(",
        contract_start_marker: "zoom ChannelL0ToL1",
        contract_end_marker: "zoom ChannelL1ToL2",
    },
    ZoomLayerSpec {
        index: 2,
        code: "L2",
        short_title: "Colorless-Async Session",
        full_title: "L2 · Colorless-Async Modal Session (L1 <=[LIVE] L2)",
        badge_label: "<=[LIVE] Fair Liveness",
        badge_class: "badge badge-live",
        loc_label: "31 code LOC",
        compression_label: "12.3× vs L0",
        modes_summary: "`1 once unique Sender` & `1 once unique Receiver` guarded by LIFO `defer`",
        effects_summary: "Context-local `provide y : Cap<Yield>`, ambient `! Cancel`",
        edge_name: "Edge `ChannelL1ToL2 : channel_l1_owned_step <=[LIVE] channel_l2_async_session`",
        gluing_invariant: "`ch.cap > 0 && ch.count <= ch.cap && ready == park_until_ready(ch.send_waiters)`",
        witness_term: "`buf_seq := to_seq(ch.buf, ch.head, ch.count, ch.cap)`",
        collapse_rules: "`ch: unique -> pure`; `once` handles (`tx`, `rx`) remain strictly enforced across every `perform c.abort(1)` exit path via nested lexical `defer`.",
        summary: "Introduces cooperative colorless async (`Yield : LinearOneShot`) and structured cancellation (`Cancel : AbortiveOneShot`) with zero `async`/`await` coloring. Control-Flow Linearity (`F°_eff`) statically guarantees `close_tx_handle`/`close_rx_handle` run on every normal and abortive path.",
        start_marker: "fn channel_l2_async_session(",
        end_marker: "// === LAYER L3 START ===",
        contract_start_marker: "zoom ChannelL1ToL2",
        contract_end_marker: "zoom ChannelL2ToL3",
    },
    ZoomLayerSpec {
        index: 3,
        code: "L3",
        short_title: "Pure Functional Spec",
        full_title: "L3 · Pure Functional Specification (L0 <=[LIVE] L3)",
        badge_label: "<=[LIVE] 29.38× Zoom",
        badge_class: "badge badge-live",
        loc_label: "13 code LOC",
        compression_label: "29.38× compression",
        modes_summary: "`tx/rx: once unique -> pure via lexical_defer` · `ch: unique -> pure`",
        effects_summary: "`Yield` collapsed (`context_local`); `Cancel` preserved (ambient)",
        edge_name: "Edge `ChannelL2ToL3` + Composite `AsyncChannelFullChain <=[LIVE]`",
        gluing_invariant: "`cap > 0 && buf.len() <= cap && fair_log_fulfilled && (completed => capacity_bound)`",
        witness_term: "`ghost_log := lion_fair_channel_trace(completed, closed)`",
        collapse_rules: "Asymmetric Mode Collapse + Context-Local Handler Exclusion: `once` collapses ONLY via verified `lexical_defer`; `Yield` collapses because `provide y` is context-local; ambient `Cancel` is preserved!",
        summary: "Collapses 382 lines of concrete ring-buffer mechanics, Perceus reuse, and cooperative fibers into a 13-line pure FIFO sequence specification (`AsyncChannelL3`) — a verified 29.38× semantic compression with composite `LIVE` liveness proven in Lean 4 + `doppio`.",
        start_marker: "// === LAYER L3 START ===",
        end_marker: "// === LAYER L3 END ===",
        contract_start_marker: "zoom ChannelL2ToL3",
        contract_end_marker: "// === TESTS & DEMO HARNESS",
    },
];

/// Parses a layer argument (`0..=3` or `"L0"`..`"L3"`) for WebMCP or UI callers.
pub fn parse_zoom_layer(raw: &str) -> Result<u8, String> {
    match raw.trim().to_ascii_uppercase().as_str() {
        "0" | "L0" => Ok(0),
        "1" | "L1" => Ok(1),
        "2" | "L2" => Ok(2),
        "3" | "L3" => Ok(3),
        other => Err(format!(
            "invalid zoom layer `{other}`; expected `0`..`3` or `L0`..`L3`"
        )),
    }
}

/// Extracts an exact contiguous line slice from `examples/async_channel_l3.qme`.
pub fn extract_layer_snippet(source: &str, start_marker: &str, end_marker: &str) -> String {
    let lines: Vec<&str> = source.lines().collect();
    let start_idx = lines
        .iter()
        .position(|l| l.contains(start_marker))
        .unwrap_or(0);
    let end_idx = lines[start_idx + 1..]
        .iter()
        .position(|l| l.contains(end_marker))
        .map(|offset| start_idx + 1 + offset)
        .unwrap_or(lines.len());
    let include_end = end_idx < lines.len()
        && (lines[end_idx].contains("=== LAYER L0 END ===")
            || lines[end_idx].contains("=== LAYER L3 END ==="));
    let stop = if include_end { end_idx + 1 } else { end_idx };
    lines[start_idx..stop].join("\n").trim().to_string()
}

#[component]
pub fn ZoomExplorerPage() -> impl IntoView {
    let state = use_context::<PlaygroundState>().unwrap_or_else(PlaygroundState::new_default);
    let zoom_layer = state.zoom_layer;
    let navigate = use_navigate();

    let channel_ex = find_example("async_channel_l3");
    let live_analysis = analyze_source(channel_ex.path, channel_ex.source, true);
    let smt_count = live_analysis.smt_discharged;
    let zoom_ok = live_analysis.ok;
    let lattice_svg = live_analysis.zoom_lattice_svg.clone();

    let on_open_playground = move |_| {
        let ex = find_example("async_channel_l3");
        state.load_example(ex);
        let target = app_route("/playground");
        navigate(
            &target,
            NavigateOptions {
                resolve: false,
                ..Default::default()
            },
        );
    };

    view! {
        <main id="main-content" class="container-wide">
            <section class="hero" style="padding: 1.75rem 1.8rem; margin-bottom: 1.25rem;">
                <div class="row" style="justify-content: space-between; align-items: flex-start;">
                    <div>
                        <span class="hero-eyebrow">"Verified Semantic Zoom · L0 <=[TS] L1 <=[LIVE] L2 <=[LIVE] L3"</span>
                        <h1 style="font-size: clamp(1.55rem, 2.8vw, 2.2rem); margin: 0.65rem 0 0.45rem;">
                            "Interactive Semantic Zoom Slider"
                        </h1>
                        <p class="hero-sub" style="margin: 0; font-size: 0.96rem;">
                            <InlineCodeText text="Slide continuously between concrete Perceus ring-buffer code (`L0`, 382 LOC) and its pure functional FIFO specification (`L3`, 13 LOC — `29.38×` compression) on live-verified `examples/async_channel_l3.qme`. Every layer transition is backed by Event-B gluing witnesses, Asymmetric Mode Collapse, and Lean 4 + `doppio` theorems." />
                        </p>
                    </div>
                    <div class="row" style="flex-shrink: 0;">
                        <span class=if zoom_ok { "badge badge-pass" } else { "badge badge-fail" }>
                            {if zoom_ok { "LIVE VERIFIED (0 errors)" } else { "CHECK FAILED" }}
                        </span>
                        <span class="badge badge-ts">
                            {format!("{} SMT ProofCerts", smt_count)}
                        </span>
                        <button type="button" class="btn btn-primary btn-sm" on:click=on_open_playground>
                            "Open Full File in Playground →"
                        </button>
                    </div>
                </div>
            </section>

            <section class="card zoom-slider-card" aria-label="Semantic Zoom layer slider">
                <div class="zoom-slider-head">
                    <div>
                        <strong style="font-size: 1rem;">"Abstraction Depth Slider"</strong>
                        <span style="margin-left: 0.65rem; font-size: 0.84rem; color: var(--ink-dim);">
                            {move || {
                                let spec = ZOOM_LAYERS[zoom_layer.get().min(3) as usize];
                                format!("{} — {} ({})", spec.full_title, spec.loc_label, spec.compression_label)
                            }}
                        </span>
                    </div>
                    <span class=move || ZOOM_LAYERS[zoom_layer.get().min(3) as usize].badge_class>
                        {move || ZOOM_LAYERS[zoom_layer.get().min(3) as usize].badge_label}
                    </span>
                </div>

                <div class="zoom-range-wrap">
                    <span class="zoom-end-label">"L0 Concrete (382 LOC)"</span>
                    <input
                        id="zoom-layer-slider"
                        type="range"
                        min="0"
                        max="3"
                        step="1"
                        class="zoom-range"
                        aria-label="Semantic Zoom refinement layer (L0 to L3)"
                        prop:value=move || zoom_layer.get().to_string()
                        on:input=move |ev| {
                            if let Ok(v) = event_target_value(&ev).parse::<u8>() {
                                zoom_layer.set(v.min(3));
                            }
                        }
                    />
                    <span class="zoom-end-label">"L3 Pure Spec (13 LOC · 29.38×)"</span>
                </div>

                <div class="zoom-steps-grid" role="tablist" aria-label="Semantic Zoom layers">
                    {ZOOM_LAYERS.iter().map(|spec| {
                        let idx = spec.index;
                        view! {
                            <button
                                type="button"
                                role="tab"
                                class=move || if zoom_layer.get() == idx { "zoom-step-card active" } else { "zoom-step-card" }
                                aria-selected=move || if zoom_layer.get() == idx { "true" } else { "false" }
                                data-zoom-layer=spec.code
                                on:click=move |_| zoom_layer.set(idx)
                            >
                                <div class="row" style="justify-content: space-between; width: 100%;">
                                    <span class="zoom-step-code">{spec.code}</span>
                                    <span class=spec.badge_class>{spec.compression_label}</span>
                                </div>
                                <div class="zoom-step-title">{spec.short_title}</div>
                                <div class="zoom-step-meta">{spec.loc_label}</div>
                            </button>
                        }
                    }).collect_view()}
                </div>
            </section>

            {move || {
                let idx = zoom_layer.get().min(3) as usize;
                let spec = ZOOM_LAYERS[idx];
                let layer_code = extract_layer_snippet(channel_ex.source, spec.start_marker, spec.end_marker);
                let contract_code = extract_layer_snippet(
                    channel_ex.source,
                    spec.contract_start_marker,
                    spec.contract_end_marker,
                );
                let layer_html = highlight_qme_html(&layer_code);
                let contract_html = highlight_qme_html(&contract_code);
                let line_count = layer_code.lines().count();

                view! {
                    <div class="zoom-split-grid">
                        <section class="card" style="display: flex; flex-direction: column; gap: 0.75rem;">
                            <div class="row" style="justify-content: space-between;">
                                <div>
                                    <h2 style="margin: 0; font-size: 1.08rem;">{spec.full_title}</h2>
                                    <div style="font-size: 0.8rem; color: var(--ink-muted); font-family: var(--font-mono);">
                                        {format!("examples/async_channel_l3.qme · {} slice ({} lines displayed)", spec.code, line_count)}
                                    </div>
                                </div>
                                <span class=spec.badge_class>{spec.badge_label}</span>
                            </div>

                            <p style="margin: 0; font-size: 0.86rem; color: var(--ink-dim);">
                                <InlineCodeText text=spec.summary />
                            </p>

                            <pre class="code-block zoom-code-pane"><code inner_html=layer_html></code></pre>
                        </section>

                        <section class="card" style="display: flex; flex-direction: column; gap: 0.85rem;">
                            <div class="row" style="justify-content: space-between;">
                                <h2 style="margin: 0; font-size: 1.08rem;">"Formal Refinement Contract"</h2>
                                <span class="badge badge-pass">"WET + Lean 4 Verified"</span>
                            </div>

                            <div class="card-subtle">
                                <div class="zoom-field-label">"Active Edge / Layer"</div>
                                <div class="zoom-field-val"><InlineCodeText text=spec.edge_name /></div>
                            </div>

                            <div class="card-subtle">
                                <div class="zoom-field-label">"Event-B Gluing Invariant I(s_c, s_a)"</div>
                                <div class="zoom-field-val"><InlineCodeText text=spec.gluing_invariant /></div>
                            </div>

                            <div class="card-subtle">
                                <div class="zoom-field-label">"Gluing Witness Term"</div>
                                <div class="zoom-field-val"><InlineCodeText text=spec.witness_term /></div>
                            </div>

                            <div class="grid-2" style="gap: 0.65rem;">
                                <div class="card-subtle">
                                    <div class="zoom-field-label">"OxCaml Modes & QTT Grades"</div>
                                    <div class="zoom-field-val"><InlineCodeText text=spec.modes_summary /></div>
                                </div>
                                <div class="card-subtle">
                                    <div class="zoom-field-label">"Modal Effect Row"</div>
                                    <div class="zoom-field-val"><InlineCodeText text=spec.effects_summary /></div>
                                </div>
                            </div>

                            <div class="card-subtle" style="border-color: rgba(56, 189, 248, 0.35);">
                                <div class="zoom-field-label">"Asymmetric Mode & Effect Collapse Law"</div>
                                <div class="zoom-field-val"><InlineCodeText text=spec.collapse_rules /></div>
                            </div>

                            <div>
                                <div class="zoom-field-label" style="margin-bottom: 0.35rem;">
                                    "Checked `zoom` Declaration in `examples/async_channel_l3.qme`"
                                </div>
                                <pre class="code-block" style="max-height: 220px;"><code inner_html=contract_html></code></pre>
                            </div>
                        </section>
                    </div>
                }
            }}

            {match lattice_svg {
                Some(svg) => view! {
                    <section class="card" style="margin-top: 1.15rem;">
                        <div class="row" style="justify-content: space-between; margin-bottom: 0.7rem;">
                            <div>
                                <h2 style="margin: 0; font-size: 1.06rem;">"Live Grade-0 Semantic Zoom Lattice (Rendered by qme-viz)"</h2>
                                <p style="margin: 0.2rem 0 0; font-size: 0.82rem; color: var(--ink-dim);">
                                    "Composite badge law: meet(TS, LIVE, LIVE) lifts to LIVE under sequential_bounded: true + ts_lifts_under_live."
                                </p>
                            </div>
                            <span class="badge badge-live">"AsyncChannelFullChain <=[LIVE]"</span>
                        </div>
                        <div class="svg-stage" inner_html=svg></div>
                    </section>
                }.into_any(),
                None => view! { <div /> }.into_any(),
            }}
        </main>
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zoom_layer_snippets_extract_non_empty_real_code_for_all_four_layers() {
        let ex = find_example("async_channel_l3");
        for spec in &ZOOM_LAYERS {
            let code = extract_layer_snippet(ex.source, spec.start_marker, spec.end_marker);
            assert!(
                code.lines().count() >= 10,
                "layer {} snippet unexpectedly short ({} lines)",
                spec.code,
                code.lines().count()
            );
            let contract = extract_layer_snippet(
                ex.source,
                spec.contract_start_marker,
                spec.contract_end_marker,
            );
            assert!(
                contract.contains("zoom "),
                "layer {} contract missing `zoom` declaration",
                spec.code
            );
        }
        assert_eq!(parse_zoom_layer("L0").unwrap(), 0);
        assert_eq!(parse_zoom_layer("3").unwrap(), 3);
        assert!(parse_zoom_layer("L9").is_err());
    }
}
