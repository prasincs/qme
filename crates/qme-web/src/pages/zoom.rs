//! Interactive Semantic Zoom Explorer & Animated Mapping Visualizer (`/zoom`).
//!
//! Visually demonstrates HOW a real 382-LOC concrete Perceus ring-buffer channel (`L0`)
//! maps step-by-step into an owned sequence (`L1`), a colorless-async modal fiber session (`L2`),
//! and a 13-LOC pure mathematical FIFO specification (`L3` — `29.38×` compression) over
//! `examples/async_channel_l3.qme` (`CONTRACT-CHECKED` per `ADR-031`; refinement proofs live in
//! the separate Lean 4 calculus model, not machine-linked to `.qme` source).

#![forbid(unsafe_code)]

use crate::engine::analyze_source;
use crate::examples::find_example;
use crate::highlight::highlight_qme_html;
use crate::{InlineCodeText, PlaygroundState, app_route};
use leptos::prelude::*;
use leptos_router::NavigateOptions;
use leptos_router::hooks::use_navigate;

/// A single concrete code-to-concept mapping row explaining HOW lower code refines into this layer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MappingStep {
    pub lower_code: &'static str,
    pub bridge_rule: &'static str,
    pub upper_view: &'static str,
}

/// Static metadata describing each of the 4 verified refinement layers of `examples/async_channel_l3.qme`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ZoomLayerSpec {
    pub index: u8,
    pub code: &'static str,
    pub short_title: &'static str,
    pub full_title: &'static str,
    pub badge_label: &'static str,
    pub badge_class: &'static str,
    pub loc_num: u32,
    pub loc_label: &'static str,
    pub compression_label: &'static str,
    pub bar_pct: u8,
    pub plain_english: &'static str,
    pub collapsed_items: &'static [&'static str],
    pub preserved_items: &'static [&'static str],
    pub mappings: &'static [MappingStep],
    pub modes_summary: &'static str,
    pub effects_summary: &'static str,
    pub edge_name: &'static str,
    pub gluing_invariant: &'static str,
    pub witness_term: &'static str,
    pub collapse_rules: &'static str,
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
        loc_num: 382,
        loc_label: "382 code LOC",
        compression_label: "1.00× baseline",
        bar_pct: 100,
        plain_english: "Start at machine reality: a fixed-capacity circular array (`buf[0..cap)`) with wrap-around `head`/`tail` cursors, static Perceus `unique` in-place writes, FIFO close-drain loops, and 25 `obs` probes (which erase to 0 B). Everything is concrete — nothing is hidden yet.",
        collapsed_items: &[
            "Nothing hidden yet — full low-level ring-buffer implementation visible",
        ],
        preserved_items: &[
            "cap > 0 && count <= cap",
            "head < cap && tail == (head + count) % cap",
            "Perceus unique in-place array writes",
            "25 Grade-0 obs probes (0 B binary diff)",
        ],
        mappings: &[
            MappingStep {
                lower_code: "buf[tail] = v; tail = (tail + 1) % cap;",
                bridge_rule: "qme-smt (oxiz + Farkas kernel) proves 0 <= tail < cap",
                upper_view: "In-place Perceus write on `unique Array<Int, cap>` (0 allocs)",
            },
            MappingStep {
                lower_code: "let item = buf[head]; head = (head + 1) % cap;",
                bridge_rule: "Invariant `tail == (head + count) % cap` preserved across wrap",
                upper_view: "Exact O(1) circular FIFO pop without shifting elements",
            },
            MappingStep {
                lower_code: "channel_l0_close_rx(ch) loop 0..count",
                bridge_rule: "SMT bounds + `closed = true` empties remaining items in FIFO order",
                upper_view: "Zero lost payloads when receiver closes early",
            },
        ],
        modes_summary: "`unique ChannelL0`, `unique Array<Int, cap>` (in-place Perceus reuse)",
        effects_summary: "Pure deterministic state transitions (`! ∅`)",
        edge_name: "Base Implementation (`channel_l0_*`)",
        gluing_invariant: "`cap > 0 && count <= cap && head < cap && tail < cap && tail == (head + count) % cap`",
        witness_term: "Concrete circular buffer `buf[0..cap)` with wrap-around cursors `head`, `tail`, `count`",
        collapse_rules: "Base layer — full machine-level ownership & bounds proofs discharged by `qme-smt` (`44` VCs).",
        start_marker: "// === LAYER L0 START ===",
        end_marker: "// === LAYER L0 END ===",
        contract_start_marker: "zoom ChannelL0ToL1",
        contract_end_marker: "zoom ChannelL1ToL2",
    },
    ZoomLayerSpec {
        index: 1,
        code: "L1",
        short_title: "Owned Sequence Step",
        full_title: "L1 · Unroll Ring Buffer into Logical Sequence (L0 <=[TS] L1)",
        badge_label: "<=[TS] Trace Safety",
        badge_class: "badge badge-ts",
        loc_num: 15,
        loc_label: "15 code LOC",
        compression_label: "25.5× vs L0",
        bar_pct: 22,
        plain_english: "Zoom out one level: the Event-B gluing witness `to_seq(buf, head, count, cap)` unrolls the wrapped circular slots `[30, _, 10, 20]` into a plain logical sequence `[10, 20, 30]`. Modulo arithmetic (`% cap`) and `unique` in-place mutation collapse away because they cannot change observable FIFO behavior.",
        collapsed_items: &[
            "head / tail cursor wrap-around (`% cap`)",
            "unique in-place Perceus array reuse (`ch: unique -> pure`)",
            "Internal slot layout `[30, _, 10, 20]`",
            "25 Grade-0 `obs` instrumentation probes",
        ],
        preserved_items: &[
            "Logical FIFO order `[10, 20, 30]` via `to_seq(...)` witness",
            "Capacity bound `0 <= len <= cap`",
            "Bounded sequential determinism (`sequential_bounded: true`)",
            "Badge: `TS` (Trace Safety — lifts cleanly under `LIVE`)",
        ],
        mappings: &[
            MappingStep {
                lower_code: "buf = [30, _, 10, 20], head = 2, tail = 1, count = 3",
                bridge_rule: "Event-B Witness: `ring_seq := to_seq(buf, head, count, cap)`",
                upper_view: "Flat logical sequence `[10, 20, 30]` (order independent of `head`)",
            },
            MappingStep {
                lower_code: "slot = (tail + 1) % cap; ch: unique ChannelL0",
                bridge_rule: "Asymmetric Mode Collapse: `collapse mode ch: unique -> pure`",
                upper_view: "Pure sequence append (`unique` is an internal memory optimization)",
            },
            MappingStep {
                lower_code: "channel_l0_send(ch, v) (382 LOC concrete ring ops)",
                bridge_rule: "Edge `ChannelL0ToL1 <=[TS]` (`sequential_bounded: true`)",
                upper_view: "`channel_l1_owned_step(ch, v)` — single atomic sequence step",
            },
        ],
        modes_summary: "`unique` channel collapsed to pure sequence view (`ch: unique -> pure`)",
        effects_summary: "Declares `Yield : LinearOneShot` & `Cancel : AbortiveOneShot`",
        edge_name: "Edge `ChannelL0ToL1 : channel_l0_send <=[TS] channel_l1_owned_step`",
        gluing_invariant: "`cap > 0 && count <= cap && head < cap && tail < cap` (`sequential_bounded: true`)",
        witness_term: "`slot_idx := (tail + 1) % cap` · `ring_seq := to_seq(buf, head, count, cap)`",
        collapse_rules: "Asymmetric Mode Collapse: `ch: unique -> pure` collapses freely once ring-buffer aliasing is discharged (`TS` lifts under `LIVE` via `ts_lifts_under_live`).",
        start_marker: "// === LAYERS L1 & L2:",
        end_marker: "fn channel_l2_async_session(",
        contract_start_marker: "zoom ChannelL0ToL1",
        contract_end_marker: "zoom ChannelL1ToL2",
    },
    ZoomLayerSpec {
        index: 2,
        code: "L2",
        short_title: "Colorless-Async Session",
        full_title: "L2 · Add Colorless-Async Fibers & Linear Defer (L1 <=[LIVE] L2)",
        badge_label: "<=[LIVE] Fair Liveness",
        badge_class: "badge badge-live",
        loc_num: 31,
        loc_label: "31 code LOC",
        compression_label: "12.3× vs L0",
        bar_pct: 36,
        plain_english: "Now wrap the sequence step inside real cooperative concurrency — with ZERO `async`/`await` coloring. A private `provide y: Cap<Yield>` drives fiber scheduling, while nested `defer` brackets statically guarantee linear `1 once unique Sender/Receiver` handles are closed even if `perform c.abort(1)` fires.",
        collapsed_items: &[
            "All L0 circular-buffer mechanics (already abstracted at L1)",
            "Concrete waiter-queue polling inside `channel_l1_owned_step`",
        ],
        preserved_items: &[
            "Context-local `provide y : Cap<Yield>` (`LinearOneShot`)",
            "Ambient `! Cancel` (`AbortiveOneShot`)",
            "Linear `1 once unique Sender/Receiver` + LIFO `defer` cleanup",
            "Badge: `LIVE` (declared fair progress; model formalized separately in Lean 4)",
        ],
        mappings: &[
            MappingStep {
                lower_code: "channel_l1_owned_step(ch, v) (single sync step)",
                bridge_rule: "Edge `ChannelL1ToL2 <=[LIVE]` (`ts_lifts_under_live`)",
                upper_view: "Multi-step cooperative session with `perform y.yield()`",
            },
            MappingStep {
                lower_code: "tx: 1 once unique Sender, rx: 1 once unique Receiver",
                bridge_rule: "Control-Flow Linearity (`F°_eff`) across `perform c.abort(1)`",
                upper_view: "Nested LIFO `defer tx => close_tx` & `defer rx => close_rx`",
            },
            MappingStep {
                lower_code: "ready == park_until_ready(ch.send_waiters)",
                bridge_rule: "Fairness witness `buf_seq := to_seq(...)` + `LIVE` badge",
                upper_view: "No silent livelock or dropped wakeups under fair scheduling",
            },
        ],
        modes_summary: "`1 once unique Sender` & `1 once unique Receiver` guarded by LIFO `defer`",
        effects_summary: "Context-local `provide y : Cap<Yield>`, ambient `! Cancel`",
        edge_name: "Edge `ChannelL1ToL2 : channel_l1_owned_step <=[LIVE] channel_l2_async_session`",
        gluing_invariant: "`ch.cap > 0 && ch.count <= ch.cap && ready == park_until_ready(ch.send_waiters)`",
        witness_term: "`buf_seq := to_seq(ch.buf, ch.head, ch.count, ch.cap)`",
        collapse_rules: "`ch: unique -> pure`; `once` handles (`tx`, `rx`) remain strictly enforced across every `perform c.abort(1)` exit path via nested lexical `defer`.",
        start_marker: "fn channel_l2_async_session(",
        end_marker: "// === LAYER L3 START ===",
        contract_start_marker: "zoom ChannelL1ToL2",
        contract_end_marker: "zoom ChannelL2ToL3",
    },
    ZoomLayerSpec {
        index: 3,
        code: "L3",
        short_title: "Pure Functional Spec",
        full_title: "L3 · Collapse Private Effects & Defer to 13-LOC Spec (L0 <=[LIVE] L3)",
        badge_label: "<=[LIVE] 29.38× Zoom",
        badge_class: "badge badge-live",
        loc_num: 13,
        loc_label: "13 code LOC",
        compression_label: "29.38× compression",
        bar_pct: 6,
        plain_english: "Zoom all the way out: because `Yield` is lexically private (`context_local`) and `tx`/`rx` are statically discharged on every normal and abortive path (`via lexical_defer`), BOTH collapse cleanly away. Ambient `! Cancel` stays honest — leaving a 13-line mathematical FIFO spec (`29.38×` smaller than L0) with composite `CONTRACT-CHECKED [LIVE]` status (structure checked; refinement proof lives in the separate Lean 4 calculus model, not machine-linked to this `.qme` source).",
        collapsed_items: &[
            "382 LOC circular ring buffer & modulo wrap-around (`L0 -> L1`)",
            "`unique` Perceus in-place reuse (`ch: unique -> pure`)",
            "Private `Yield` handler (`collapse effect Yield via context_local`)",
            "Linear `tx`/`rx` cleanup boilerplate (`once unique -> pure via lexical_defer`)",
        ],
        preserved_items: &[
            "13-line pure FIFO contract (`push_back`, `tail`, `close_rx -> old(buf)`)",
            "Capacity & fairness invariants (`0 <= buf.len() <= cap && fair_log_fulfilled`)",
            "Ambient `! Cancel` explicitly preserved (`preserve effect Cancel`)",
            "Composite `AsyncChannelFullChain <=[LIVE]` (`CONTRACT-CHECKED`, ADR-031; 71 thms cover the calculus model)",
        ],
        mappings: &[
            MappingStep {
                lower_code: "provide y : Cap<Yield> { ... perform y.yield(); ... }",
                bridge_rule: "Blaze Context-Local Exclusion: `collapse effect Yield via context_local`",
                upper_view: "Pure functional transition (private yields invisible to caller)",
            },
            MappingStep {
                lower_code: "defer tx => close_tx(tx) { defer rx => close_rx(rx) { ... } }",
                bridge_rule: "Asymmetric Mode Collapse: `tx/rx: once unique -> pure via lexical_defer`",
                upper_view: "Lexical discharge checked by checker; hidden in spec",
            },
            MappingStep {
                lower_code: "c: Cap<Cancel> -> Bool ! Cancel (ambient capability)",
                bridge_rule: "Anti-Hiding Rule: `preserve effect Cancel` (cannot be silently dropped!)",
                upper_view: "Caller still sees `! Cancel`; composite badge = `LIVE` (29.38×)",
            },
        ],
        modes_summary: "`tx/rx: once unique -> pure via lexical_defer` · `ch: unique -> pure`",
        effects_summary: "`Yield` collapsed (`context_local`); `Cancel` preserved (ambient)",
        edge_name: "Edge `ChannelL2ToL3` + Composite `AsyncChannelFullChain <=[LIVE]`",
        gluing_invariant: "`cap > 0 && buf.len() <= cap && fair_log_fulfilled && (completed => capacity_bound)`",
        witness_term: "`ghost_log := lion_fair_channel_trace(completed, closed)`",
        collapse_rules: "Asymmetric Mode Collapse + Context-Local Handler Exclusion: `once` collapses ONLY via checked `lexical_defer`; `Yield` collapses because `provide y` is context-local; ambient `Cancel` is preserved!",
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

/// Renders the animated interactive channel visual showing how the EXACT SAME bounded channel
/// (`cap = 4`, items `[10, 20, 30]`) transforms visually at each zoom layer (`L0 -> L1 -> L2 -> L3`).
fn render_channel_visual_stage(layer: u8) -> AnyView {
    match layer {
        0 => view! {
            <div class="zoom-stage-anim" data-stage="L0">
                <div class="zoom-visual-box">
                    <div class="zoom-visual-caption">
                        <span class="badge badge-violet">"L0 · Physical Memory Layout"</span>
                        <span><InlineCodeText text="Circular `unique Array<Int, 4>` with wrap-around cursors (`head = 2`, `tail = 1`, `count = 3`)" /></span>
                    </div>
                    <div class="ring-slots-grid">
                        <div class="ring-slot filled">
                            <div class="ring-slot-idx">"buf[0]"</div>
                            <div class="ring-slot-val">"30"</div>
                            <div class="ring-slot-tag">"wrapped (3rd)"</div>
                        </div>
                        <div class="ring-slot empty">
                            <div class="ring-slot-idx">"buf[1]"</div>
                            <div class="ring-slot-val">"_"</div>
                            <div class="ring-slot-tag tag-amber">"← tail (next write)"</div>
                        </div>
                        <div class="ring-slot filled head-slot">
                            <div class="ring-slot-idx">"buf[2]"</div>
                            <div class="ring-slot-val">"10"</div>
                            <div class="ring-slot-tag tag-cyan">"← head (oldest)"</div>
                        </div>
                        <div class="ring-slot filled">
                            <div class="ring-slot-idx">"buf[3]"</div>
                            <div class="ring-slot-val">"20"</div>
                            <div class="ring-slot-tag">"2nd item"</div>
                        </div>
                    </div>
                    <div class="zoom-visual-foot">
                        <span class="zoom-pill-chip">"In-place Perceus write: buf[tail] = v"</span>
                        <span class="zoom-pill-chip">"Wrap math: tail = (tail + 1) % 4"</span>
                        <span class="zoom-pill-chip">"SMT invariant: (2 + 3) % 4 == 1"</span>
                        <span class="zoom-pill-chip">"25 obs probes (0 B compiled)"</span>
                    </div>
                </div>
            </div>
        }.into_any(),
        1 => view! {
            <div class="zoom-stage-anim" data-stage="L1">
                <div class="zoom-transform-row">
                    <div class="zoom-visual-box dimmed-box">
                        <div class="zoom-visual-caption">
                            <span class="badge badge-violet">"From L0 (Abstracted)"</span>
                            <span>"Wrapped slots + cursors"</span>
                        </div>
                        <div class="ring-slots-mini">
                            <span class="mini-cell">"30"</span>
                            <span class="mini-cell empty">"_"</span>
                            <span class="mini-cell head">"10"</span>
                            <span class="mini-cell">"20"</span>
                        </div>
                        <div class="zoom-strike-note">
                            <s>"head=2, tail=1, % cap, unique reuse"</s>
                        </div>
                    </div>

                    <div class="zoom-bridge-arrow">
                        <div class="zoom-bridge-pill">"witness: to_seq(buf, head, count, cap)"</div>
                        <div class="zoom-arrow-glyph">"━━━ ≤[TS] ━━━▶"</div>
                        <div class="zoom-bridge-sub">"collapse mode ch: unique → pure"</div>
                    </div>

                    <div class="zoom-visual-box active-ts-box">
                        <div class="zoom-visual-caption">
                            <span class="badge badge-ts">"L1 · Unrolled Logical Queue"</span>
                            <span><InlineCodeText text="Flat bounded FIFO sequence (`len = 3 <= cap = 4`)" /></span>
                        </div>
                        <div class="seq-strip">
                            <div class="seq-item"><span class="seq-pos">"front"</span><strong>"10"</strong></div>
                            <span class="seq-link">"→"</span>
                            <div class="seq-item"><span class="seq-pos">"mid"</span><strong>"20"</strong></div>
                            <span class="seq-link">"→"</span>
                            <div class="seq-item"><span class="seq-pos">"back"</span><strong>"30"</strong></div>
                            <span class="seq-link">"+"</span>
                            <div class="seq-item free-slot"><span class="seq-pos">"free"</span><strong>"1 slot"</strong></div>
                        </div>
                        <div class="zoom-visual-foot">
                            <span class="zoom-pill-chip chip-ts">"No modulo arithmetic"</span>
                            <span class="zoom-pill-chip chip-ts">"Same observable FIFO order"</span>
                        </div>
                    </div>
                </div>
            </div>
        }.into_any(),
        2 => view! {
            <div class="zoom-stage-anim" data-stage="L2">
                <div class="zoom-visual-box active-live-box">
                    <div class="zoom-visual-caption">
                        <span class="badge badge-live">"L2 · Colorless-Async Modal Session"</span>
                        <span><InlineCodeText text="L1 sequence wrapped in private `Yield` + abort-safe `defer` brackets" /></span>
                    </div>

                    <div class="scope-frame yield-frame">
                        <div class="scope-frame-label">
                            <span class="badge badge-pass">"provide y : Cap<Yield>"</span>
                            <span>"Context-local cooperative scheduler (LinearOneShot · 1.24–1.29 ns/resume · no async/await)"</span>
                        </div>

                        <div class="scope-frame defer-frame">
                            <div class="scope-frame-label">
                                <span class="badge badge-ts">"defer tx => close_tx(tx) · defer rx => close_rx(rx)"</span>
                                <span><InlineCodeText text="F°_eff guarantees linear `1 once unique` handles discharge on EVERY path" /></span>
                            </div>

                            <div class="l2-flow-row">
                                <div class="l2-step">"1. channel_l1_owned_step([10, 20, 30], v)"</div>
                                <span class="seq-link">"→"</span>
                                <div class="l2-step yield-step">"2. perform y.yield()"</div>
                                <span class="seq-link">"→"</span>
                                <div class="l2-step abort-step">"3. if cancelled → perform c.abort(1) ⚡ runs LIFO defer!"</div>
                                <span class="seq-link">"→"</span>
                                <div class="l2-step">"4. recv + close_rx FIFO drain"</div>
                            </div>
                        </div>
                    </div>
                </div>
            </div>
        }.into_any(),
        _ => view! {
            <div class="zoom-stage-anim" data-stage="L3">
                <div class="zoom-transform-row">
                    <div class="zoom-visual-box dimmed-box">
                        <div class="zoom-visual-caption">
                            <span class="badge badge-ts">"Collapsed Across L0 → L2"</span>
                            <span>"382 LOC collapsed & hidden (contract-checked)"</span>
                        </div>
                        <div class="collapsed-pills-stack">
                            <span class="collapsed-pill"><s>"L0: head/tail/% cap + 25 obs"</s></span>
                            <span class="collapsed-pill"><s>"L1: unique Perceus in-place reuse"</s></span>
                            <span class="collapsed-pill"><s>"L2: private provide y : Cap<Yield>"</s></span>
                            <span class="collapsed-pill"><s>"L2: defer tx/rx cleanup boilerplate"</s></span>
                        </div>
                    </div>

                    <div class="zoom-bridge-arrow">
                        <div class="zoom-bridge-pill">"Blaze ctx-local + lexical_defer"</div>
                        <div class="zoom-arrow-glyph">"━━ ≤[LIVE] ━━▶"</div>
                        <div class="zoom-bridge-sub">"29.38× compression · CONTRACT-CHECKED"</div>
                    </div>

                    <div class="zoom-visual-box active-spec-box">
                        <div class="zoom-visual-caption">
                            <span class="badge badge-live">"L3 · 13-Line Pure FIFO Contract"</span>
                            <span><InlineCodeText text="All a caller or auditor needs to read (`! Cancel` honestly preserved)" /></span>
                        </div>
                        <div class="spec-ops-grid">
                            <div class="spec-op-card">
                                <code>"send(v)"</code>
                                <span>"buf' = buf.push_back(v)  (len < cap)"</span>
                            </div>
                            <div class="spec-op-card">
                                <code>"recv()"</code>
                                <span>"buf' = buf.tail()  (strict FIFO)"</span>
                            </div>
                            <div class="spec-op-card">
                                <code>"close_tx()"</code>
                                <span>"closed' = true, buf' = old(buf)"</span>
                            </div>
                            <div class="spec-op-card">
                                <code>"close_rx()"</code>
                                <span>"returns old(buf) in FIFO, buf' = []"</span>
                            </div>
                        </div>
                    </div>
                </div>
            </div>
        }.into_any(),
    }
}

#[component]
pub fn ZoomExplorerPage() -> impl IntoView {
    let state = use_context::<PlaygroundState>().unwrap_or_else(PlaygroundState::new_default);
    let zoom_layer = state.zoom_layer;
    let auto_playing = RwSignal::new(false);
    let navigate = use_navigate();

    let channel_ex = find_example("async_channel_l3");
    let live_analysis = analyze_source(channel_ex.path, channel_ex.source, true);
    let smt_count = live_analysis.smt_discharged;
    let zoom_ok = live_analysis.ok;
    let lattice_svg = live_analysis.zoom_lattice_svg.clone();

    // Auto-play timer (Pure Rust Leptos `set_interval_with_handle`, cleanly dropped on unmount)
    #[cfg(target_arch = "wasm32")]
    {
        use std::time::Duration;
        if let Ok(handle) = set_interval_with_handle(
            move || {
                if auto_playing.get_untracked() {
                    let cur = zoom_layer.get_untracked();
                    let next = if cur >= 3 { 0 } else { cur + 1 };
                    zoom_layer.set(next);
                }
            },
            Duration::from_millis(2800),
        ) {
            on_cleanup(move || handle.clear());
        }
    }

    let select_layer = move |idx: u8| {
        auto_playing.set(false);
        zoom_layer.set(idx.min(3));
    };

    let on_toggle_play = move |_| {
        let now_playing = !auto_playing.get_untracked();
        auto_playing.set(now_playing);
        if now_playing {
            // Immediately advance one step if already at L3 so the user sees instant motion!
            if zoom_layer.get_untracked() >= 3 {
                zoom_layer.set(0);
            } else {
                zoom_layer.update(|v| *v = (*v + 1).min(3));
            }
        }
    };

    let on_open_playground = move |_| {
        auto_playing.set(false);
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
            <section class="hero" style="padding: 1.55rem 1.75rem; margin-bottom: 1.15rem;">
                <div class="row" style="justify-content: space-between; align-items: flex-start;">
                    <div>
                        <span class="hero-eyebrow">"Semantic Zoom (CONTRACT-CHECKED) · L0 <=[TS] L1 <=[LIVE] L2 <=[LIVE] L3"</span>
                        <h1 style="font-size: clamp(1.5rem, 2.7vw, 2.15rem); margin: 0.6rem 0 0.4rem;">
                            "How 382 Lines of Ring-Buffer Code Map to a 13-Line Spec"
                        </h1>
                        <p class="hero-sub" style="margin: 0; font-size: 0.94rem;">
                            <InlineCodeText text="Semantic Zoom is NOT a lossy summary — every step up the slider applies a checked structural rule (Event-B gluing witness, Asymmetric Mode Collapse, or Blaze context-local handler exclusion) over `examples/async_channel_l3.qme`. Per `ADR-031`, refinement proofs live in the separate Lean 4 calculus model and are not yet machine-linked to `.qme` source." />
                        </p>
                    </div>
                    <div class="row" style="flex-shrink: 0;">
                        <span class=if zoom_ok { "badge badge-pass" } else { "badge badge-fail" }>
                            {if zoom_ok { "CONTRACT-CHECKED [LIVE] (0 errors)" } else { "CHECK FAILED" }}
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
                    <div class="row">
                        <button
                            id="zoom-play-btn"
                            type="button"
                            class=move || if auto_playing.get() { "btn btn-cyan btn-sm" } else { "btn btn-primary btn-sm" }
                            on:click=on_toggle_play
                        >
                            {move || if auto_playing.get() { "⏸ Pause Tour" } else { "▶ Play L0 → L3 Tour" }}
                        </button>
                        <button
                            type="button"
                            class="btn btn-sm"
                            disabled=move || zoom_layer.get() == 0
                            on:click=move |_| select_layer(zoom_layer.get_untracked().saturating_sub(1))
                        >
                            "← Zoom In (Detail)"
                        </button>
                        <button
                            type="button"
                            class="btn btn-sm"
                            disabled=move || zoom_layer.get() == 3
                            on:click=move |_| select_layer((zoom_layer.get_untracked() + 1).min(3))
                        >
                            "Zoom Out (Abstract) →"
                        </button>
                    </div>

                    <div class="row">
                        <span style="font-size: 0.84rem; color: var(--ink-dim);">
                            {move || {
                                let spec = ZOOM_LAYERS[zoom_layer.get().min(3) as usize];
                                format!("{} · {}", spec.loc_label, spec.compression_label)
                            }}
                        </span>
                        <span class=move || ZOOM_LAYERS[zoom_layer.get().min(3) as usize].badge_class>
                            {move || ZOOM_LAYERS[zoom_layer.get().min(3) as usize].badge_label}
                        </span>
                    </div>
                </div>

                // Animated 4-Stage Refinement Pipeline Breadcrumb (edges light up as you zoom out!)
                <div class="zoom-pipeline-bar" aria-label="Refinement chain progress">
                    {ZOOM_LAYERS.iter().enumerate().map(|(i, spec)| {
                        let idx = i as u8;
                        let edge_label = match i {
                            1 => "≤[TS] to_seq + unique→pure",
                            2 => "≤[LIVE] Yield + defer",
                            3 => "≤[LIVE] ctx-local + 29.38×",
                            _ => "",
                        };
                        view! {
                            <>
                                {(i > 0).then(|| view! {
                                    <div class=move || {
                                        let cur = zoom_layer.get();
                                        if cur == idx {
                                            "zoom-pipe-edge active-edge"
                                        } else if cur > idx {
                                            "zoom-pipe-edge done-edge"
                                        } else {
                                            "zoom-pipe-edge"
                                        }
                                    }>
                                        <span class="zoom-pipe-edge-lbl">{edge_label}</span>
                                        <span class="zoom-pipe-line"></span>
                                    </div>
                                })}
                                <button
                                    type="button"
                                    class=move || {
                                        let cur = zoom_layer.get();
                                        if cur == idx {
                                            "zoom-pipe-node active"
                                        } else if cur > idx {
                                            "zoom-pipe-node done"
                                        } else {
                                            "zoom-pipe-node"
                                        }
                                    }
                                    on:click=move |_| select_layer(idx)
                                >
                                    <strong>{spec.code}</strong>
                                    <span>{spec.short_title}</span>
                                </button>
                            </>
                        }
                    }).collect_view()}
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
                                select_layer(v);
                            }
                        }
                    />
                    <span class="zoom-end-label">"L3 Pure Spec (13 LOC · 29.38×)"</span>
                </div>

                // Smoothly animating LOC compression meter
                <div class="zoom-meter-row">
                    <span class="zoom-meter-lbl">"Visible Proof Surface:"</span>
                    <div class="zoom-meter-track">
                        <div
                            class="zoom-meter-fill"
                            style=move || {
                                let spec = ZOOM_LAYERS[zoom_layer.get().min(3) as usize];
                                format!("width: {}%;", spec.bar_pct)
                            }
                        ></div>
                    </div>
                    <span class="zoom-meter-val">
                        {move || {
                            let spec = ZOOM_LAYERS[zoom_layer.get().min(3) as usize];
                            format!("{} / 382 LOC ({})", spec.loc_num, spec.compression_label)
                        }}
                    </span>
                </div>
            </section>

            // CENTERPIECE: Animated Visual Channel Transformation + Plain-English Walkthrough + Concrete Mapping Table
            {move || {
                let idx = zoom_layer.get().min(3);
                let spec = ZOOM_LAYERS[idx as usize];
                view! {
                    <section class="card zoom-visual-stage-card" aria-label="Visual layer mapping">
                        <div class="row" style="justify-content: space-between; margin-bottom: 0.7rem;">
                            <h2 style="margin: 0; font-size: 1.1rem;">{spec.full_title}</h2>
                            <span class=spec.badge_class>{spec.badge_label}</span>
                        </div>

                        <p style="margin: 0 0 0.9rem; font-size: 0.9rem; color: var(--ink);">
                            <InlineCodeText text=spec.plain_english />
                        </p>

                        {render_channel_visual_stage(idx)}

                        <div class="zoom-diff-grid">
                            <div class="card-subtle zoom-diff-col collapsed-col">
                                <div class="zoom-field-label">"Abstracted Away (Contract-Checked)"</div>
                                <ul class="zoom-bullet-list">
                                    {spec.collapsed_items.iter().map(|item| view! {
                                        <li><InlineCodeText text=*item /></li>
                                    }).collect_view()}
                                </ul>
                            </div>
                            <div class="card-subtle zoom-diff-col preserved-col">
                                <div class="zoom-field-label">"Preserved & Guaranteed Here"</div>
                                <ul class="zoom-bullet-list">
                                    {spec.preserved_items.iter().map(|item| view! {
                                        <li><InlineCodeText text=*item /></li>
                                    }).collect_view()}
                                </ul>
                            </div>
                        </div>

                        <div style="margin-top: 0.9rem;">
                            <div class="zoom-field-label" style="margin-bottom: 0.45rem;">
                                "Exact Code-to-Concept Mapping at This Layer"
                            </div>
                            <div class="table-wrap">
                                <table class="bench-table zoom-map-table">
                                    <thead>
                                        <tr>
                                            <th>"Concrete Construct (Lower)"</th>
                                            <th>"Structural Contract Rule"</th>
                                            <th>"Resulting View at This Layer"</th>
                                        </tr>
                                    </thead>
                                    <tbody>
                                        {spec.mappings.iter().map(|m| view! {
                                            <tr>
                                                <td class="mono"><InlineCodeText text=m.lower_code /></td>
                                                <td><InlineCodeText text=m.bridge_rule /></td>
                                                <td><InlineCodeText text=m.upper_view /></td>
                                            </tr>
                                        }).collect_view()}
                                    </tbody>
                                </table>
                            </div>
                        </div>
                    </section>
                }
            }}

            // Real Syntax-Highlighted `.qme` Code Slice + Formal `zoom` Contract Side-by-Side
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
                    <div class="zoom-split-grid zoom-stage-anim">
                        <section class="card" style="display: flex; flex-direction: column; gap: 0.7rem;">
                            <div class="row" style="justify-content: space-between;">
                                <div>
                                    <h2 style="margin: 0; font-size: 1.04rem;">{format!("Real `.qme` Source at {}", spec.code)}</h2>
                                    <div style="font-size: 0.78rem; color: var(--ink-muted); font-family: var(--font-mono);">
                                        {format!("examples/async_channel_l3.qme · {} lines displayed", line_count)}
                                    </div>
                                </div>
                                <span class="badge badge-violet">"qme-core Lexer"</span>
                            </div>

                            <pre class="code-block zoom-code-pane"><code inner_html=layer_html></code></pre>
                        </section>

                        <section class="card" style="display: flex; flex-direction: column; gap: 0.75rem;">
                            <div class="row" style="justify-content: space-between;">
                                <h2 style="margin: 0; font-size: 1.04rem;">"Checked Formal Contract"</h2>
                                <span class="badge badge-pass">"CONTRACT-CHECKED (ADR-031)"</span>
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
                                    <div class="zoom-field-label">"OxCaml Modes & QTT"</div>
                                    <div class="zoom-field-val"><InlineCodeText text=spec.modes_summary /></div>
                                </div>
                                <div class="card-subtle">
                                    <div class="zoom-field-label">"Modal Effect Row"</div>
                                    <div class="zoom-field-val"><InlineCodeText text=spec.effects_summary /></div>
                                </div>
                            </div>

                            <div>
                                <div class="zoom-field-label" style="margin-bottom: 0.35rem;">
                                    "Checked `zoom` Block in `examples/async_channel_l3.qme`"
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
                                <h2 style="margin: 0; font-size: 1.04rem;">"Live Grade-0 Semantic Zoom Lattice (Rendered by qme-viz)"</h2>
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
            assert!(!spec.mappings.is_empty());
            assert!(!spec.collapsed_items.is_empty());
            assert!(!spec.preserved_items.is_empty());
        }
        assert_eq!(parse_zoom_layer("L0").unwrap(), 0);
        assert_eq!(parse_zoom_layer("3").unwrap(), 3);
        assert!(parse_zoom_layer("L9").is_err());
    }
}
