//! Deterministic pure-Rust SVG emitters for Core-QME Grade-0 (`Obs_0`) projections.
//!
//! Strictly pure-Rust and WASM-compatible: ZERO `std::fs`, `std::process`, or native GUI dependencies.

use crate::graph::{VizEdge, VizGraph, VizNode};
use qme_core::zoom::{LivenessBadge, VerifiedZoomEdge};
use std::collections::BTreeMap;
use std::fmt::Write as _;

/// Pure-Rust XML/HTML text escaper.
pub fn escape_xml(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    for ch in input.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            _ => out.push(ch),
        }
    }
    out
}

fn truncate_chars(input: &str, max_chars: usize) -> String {
    let mut chars = input.chars();
    let collected: String = chars.by_ref().take(max_chars).collect();
    if chars.next().is_some() {
        let trimmed: String = collected
            .chars()
            .take(max_chars.saturating_sub(1))
            .collect();
        format!("{trimmed}…")
    } else {
        collected
    }
}

/// Default M0 Ownership & 3-Axis OxCaml Mode Graph showcasing `unique`/`aliased`, `once`/`many`, `local`/`global`.
pub fn default_mode_graph() -> VizGraph {
    VizGraph::new(
        "Ownership & 3-Axis Mode Graph (Obs_0)",
        vec![
            VizNode::new(
                "ring",
                "ring_buf : RingBuf<T>",
                "grade=1 | (unique, many, global)",
                Some("UNIQUE".to_string()),
                "#38bdf8",
            ),
            VizNode::new(
                "tx",
                "tx : Sender<T>",
                "grade=1 | (unique, once, global)",
                Some("ONCE".to_string()),
                "#f59e0b",
            ),
            VizNode::new(
                "rx",
                "rx : Receiver<T>",
                "grade=1 | (unique, once, global)",
                Some("ONCE".to_string()),
                "#f59e0b",
            ),
            VizNode::new(
                "slice",
                "slot_ref : &Slot<T>",
                "grade=Aff | (aliased, many, local)",
                Some("LOCAL".to_string()),
                "#a78bfa",
            ),
        ],
        vec![
            VizEdge::new("ring", "slice", "borrow (unique -> aliased, local)", None),
            VizEdge::new("tx", "ring", "in-place push (Perceus reuse)", None),
            VizEdge::new("rx", "ring", "FIFO pop (bounds verified)", None),
        ],
    )
}

/// Default M0 Lexical Effect & Control-Flow Linearity (`F°_eff`) Scope Tree.
pub fn default_effect_tree() -> VizGraph {
    VizGraph::new(
        "Lexical Effect & Control-Flow Linearity Tree (F°_eff)",
        vec![
            VizNode::new(
                "sched",
                "provide cap_y : Cap<Yield>",
                "LinearOneShot (resumed = 1) — unique/once ALLOWED",
                Some("1-SHOT".to_string()),
                "#10b981",
            ),
            VizNode::new(
                "cancel",
                "provide cap_f : Cap<Cancel>",
                "AbortiveOneShot (0..1) — once requires lexical `defer`",
                Some("DEFER".to_string()),
                "#f59e0b",
            ),
            VizNode::new(
                "choice",
                "provide cap_c : Cap<Choice>",
                "Multishot (0..N) — live once/unique REJECTED",
                Some("MULTI".to_string()),
                "#ef4444",
            ),
            VizNode::new(
                "probe",
                "provide Tasks.Deterministic",
                "Obs_0 Live Probe — erases to () before MIR",
                Some("OBS_0".to_string()),
                "#6366f1",
            ),
        ],
        vec![
            VizEdge::new("sched", "cancel", "row split: Yield ⊙ Cancel", None),
            VizEdge::new("cancel", "probe", "Grade-0 read-only inspect", None),
            VizEdge::new(
                "sched",
                "choice",
                "static E-CFL guard",
                Some("REJECT once/unique".to_string()),
            ),
        ],
    )
}

fn dynamic_box_height(node_count: usize) -> usize {
    let rows = node_count.div_ceil(2).max(1);
    60 + rows * 150 - 66 + 26
}

/// Renders an Ownership & Mode Graph as a deterministic standalone SVG string.
pub fn render_mode_graph_svg(graph: &VizGraph) -> String {
    render_box_graph_svg(graph, 880, dynamic_box_height(graph.nodes.len()).max(320), "mode")
}

/// Renders a Lexical Effect & Continuation Scope Tree as a deterministic standalone SVG string.
pub fn render_effect_tree_svg(graph: &VizGraph) -> String {
    render_box_graph_svg(graph, 880, dynamic_box_height(graph.nodes.len()).max(320), "effect")
}

fn render_box_graph_svg(graph: &VizGraph, width: usize, height: usize, id_prefix: &str) -> String {
    let mut svg = String::new();
    let _ = writeln!(
        svg,
        r#"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" width="{width}" height="{height}" role="img" aria-label="{}">"#,
        escape_xml(&graph.title)
    );
    let _ = writeln!(
        svg,
        r##"  <defs>
    <marker id="arrow-{id_prefix}" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#94a3b8"/>
    </marker>
  </defs>
  <rect x="0" y="0" width="{width}" height="{height}" rx="12" fill="#0f172a" stroke="#1e293b" stroke-width="1.5"/>
  <text x="24" y="34" fill="#f8fafc" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" font-size="14.5" font-weight="700">{}</text>"##,
        escape_xml(&truncate_chars(&graph.title, 96))
    );

    // Deterministic 2-column grid placement for clean readability with zero external layout deps.
    let cols = 2usize;
    let box_w = 370usize;
    let box_h = 84usize;
    let start_x = 32usize;
    let start_y = 60usize;
    let gap_x = 76usize;
    let gap_y = 66usize;

    let mut centers: BTreeMap<&str, (usize, usize, usize, usize)> = BTreeMap::new();
    for (idx, node) in graph.nodes.iter().enumerate() {
        let col = idx % cols;
        let row = idx / cols;
        let x = start_x + col * (box_w + gap_x);
        let y = start_y + row * (box_h + gap_y);
        centers.insert(node.id.as_str(), (x, y, box_w, box_h));
    }

    // Draw edges behind nodes
    for (edge_idx, edge) in graph.edges.iter().enumerate() {
        if let (Some(&(x1, y1, w1, h1)), Some(&(x2, y2, w2, h2))) =
            (centers.get(edge.from.as_str()), centers.get(edge.to.as_str()))
        {
            let cx1 = x1 + w1 / 2;
            let cy1 = y1 + h1 / 2;
            let cx2 = x2 + w2 / 2;
            let cy2 = y2 + h2 / 2;
            let mid_x = (cx1 + cx2) / 2;
            let mid_y = (cy1 + cy2) / 2 + (edge_idx % 2) * 14;
            let _ = writeln!(
                svg,
                r##"  <line x1="{cx1}" y1="{cy1}" x2="{cx2}" y2="{cy2}" stroke="#64748b" stroke-width="1.8" stroke-dasharray="4 3" marker-end="url(#arrow-{id_prefix})"/>"##
            );
            let label_text = match &edge.badge {
                Some(b) => format!("{} [{}]", edge.label, b),
                None => edge.label.clone(),
            };
            let _ = writeln!(
                svg,
                r##"  <rect x="{}" y="{}" width="220" height="20" rx="4" fill="#1e293b" stroke="#334155"/>
  <text x="{mid_x}" y="{}" text-anchor="middle" fill="#cbd5e1" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" font-size="10.5">{}</text>"##,
                mid_x.saturating_sub(110),
                mid_y.saturating_sub(13),
                mid_y + 1,
                escape_xml(&truncate_chars(&label_text, 34))
            );
        }
    }

    // Draw nodes (resource-critical nodes use solid borders; collapsed SHARED summary uses dashed)
    for node in &graph.nodes {
        if let Some(&(x, y, w, h)) = centers.get(node.id.as_str()) {
            let (fill, dash_attr) = if node.is_summary {
                ("#0b1220", r#" stroke-dasharray="6 4""#)
            } else {
                ("#1e293b", "")
            };
            let badge_w = node
                .badge
                .as_ref()
                .map_or(0, |b| (b.chars().count() * 7 + 16).clamp(62, 128));
            let label_max_chars = if badge_w > 0 {
                (w.saturating_sub(badge_w + 32) / 8).max(16)
            } else {
                42
            };
            let _ = writeln!(
                svg,
                r##"  <rect x="{x}" y="{y}" width="{w}" height="{h}" rx="10" fill="{fill}" stroke="{}" stroke-width="2"{dash_attr}/>
  <text x="{}" y="{}" fill="#f8fafc" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" font-size="12.5" font-weight="700">{}</text>
  <text x="{}" y="{}" fill="#94a3b8" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" font-size="10.5">{}</text>"##,
                escape_xml(&node.accent),
                x + 14,
                y + 32,
                escape_xml(&truncate_chars(&node.label, label_max_chars)),
                x + 14,
                y + 58,
                escape_xml(&truncate_chars(&node.subtitle, 52))
            );
            if let Some(badge) = &node.badge {
                let bx = x + w - badge_w - 12;
                let by = y + 12;
                let _ = writeln!(
                    svg,
                    r##"  <rect x="{bx}" y="{by}" width="{badge_w}" height="20" rx="5" fill="{}"/>
  <text x="{}" y="{}" text-anchor="middle" fill="#0f172a" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" font-size="10.5" font-weight="700">{}</text>"##,
                    escape_xml(&node.accent),
                    bx + badge_w / 2,
                    by + 14,
                    escape_xml(badge)
                );
            }
        }
    }

    svg.push_str("</svg>\n");
    svg
}

fn badge_colors(badge: LivenessBadge) -> (&'static str, &'static str) {
    match badge {
        LivenessBadge::Ti => ("#ef4444", "TI (SAFETY ONLY — DIVERGENCE WARNING)"),
        LivenessBadge::Ts => ("#38bdf8", "TS (TERMINATION-SENSITIVE)"),
        LivenessBadge::Live => ("#10b981", "LIVE (FAIR-SCHEDULER LIVENESS)"),
    }
}

/// Renders the Verified Semantic Zoom Refinement Lattice (`L0 <= L1 <= L2 <= L3`) as deterministic SVG.
pub fn render_zoom_lattice_svg(edges: &[VerifiedZoomEdge]) -> String {
    let width = 880usize;
    let layer_count = edges.len() + 1;
    let row_h = 112usize;
    let height = 74 + layer_count * row_h;

    let mut layers: Vec<(String, String)> = Vec::new();
    if let Some(first) = edges.first() {
        let src = &first.edge().source_layer;
        let desc = match src.as_str() {
            "L0" => "Concrete Perceus Reuse + Unboxed Ring Array (bounds eliminated)",
            _ => "Concrete Implementation Layer",
        };
        layers.push((src.clone(), desc.to_string()));
    }
    for ve in edges {
        let tgt = &ve.edge().target_layer;
        let desc = match tgt.as_str() {
            "L1" => "Safe 3-Axis Mode Implementation (unique ring + once Sender/Receiver)",
            "L2" => "Effect-Collapsed Cooperative Yield/Send/Recv ITree Protocol (unique -> Seq<T>)",
            "L3" => "Pure ~20-Line Human-Auditable FIFO Spec over Seq<T> (once preserved, Yield collapsed)",
            _ => "Refinement Abstraction / Specification Layer",
        };
        layers.push((tgt.clone(), desc.to_string()));
    }

    let mut svg = String::new();
    let _ = writeln!(
        svg,
        r#"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" width="{width}" height="{height}" role="img" aria-label="Verified Semantic Zoom Lattice L0 to L3">"#
    );
    let _ = writeln!(
        svg,
        r##"  <defs>
    <marker id="arrow-zoom" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="8" markerHeight="8" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#10b981"/>
    </marker>
  </defs>
  <rect x="0" y="0" width="{width}" height="{height}" rx="12" fill="#0f172a" stroke="#1e293b" stroke-width="1.5"/>
  <text x="24" y="34" fill="#f8fafc" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" font-size="15" font-weight="700">Verified Semantic Zoom Lattice</text>"##
    );

    // Draw top-down from highest abstraction (top) to concrete implementation (bottom).
    let total = layers.len();
    for (idx, (layer_id, desc)) in layers.iter().enumerate() {
        let visual_row = total - 1 - idx;
        let x = 40usize;
        let y = 56 + visual_row * row_h;
        let box_w = 800usize;
        let box_h = 56usize;
        let border = if idx == total - 1 { "#10b981" } else { "#38bdf8" };
        let pill_w = (layer_id.len() * 9 + 20).clamp(52, 240);
        let pill_x = x + 14;
        let pill_cx = pill_x + pill_w / 2;
        let desc_x = pill_x + pill_w + 16;
        let _ = writeln!(
            svg,
            r##"  <rect x="{x}" y="{y}" width="{box_w}" height="{box_h}" rx="10" fill="#1e293b" stroke="{border}" stroke-width="2"/>
  <rect x="{pill_x}" y="{}" width="{pill_w}" height="32" rx="6" fill="{border}"/>
  <text x="{pill_cx}" y="{}" text-anchor="middle" fill="#0f172a" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" font-size="13" font-weight="700">{}</text>
  <text x="{desc_x}" y="{}" fill="#f8fafc" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" font-size="12.5" font-weight="600">{}</text>"##,
            y + 12,
            y + 33,
            escape_xml(layer_id),
            y + 33,
            escape_xml(desc)
        );
    }

    // Draw refinement arrows between consecutive layers with explicit badge + witness summary.
    for (idx, ve) in edges.iter().enumerate() {
        let lower_row = total - 1 - idx;
        let upper_row = total - 1 - (idx + 1);
        let y_lower = 56 + lower_row * row_h;
        let y_upper_bottom = 56 + upper_row * row_h + 56;
        let (color, badge_label) = badge_colors(ve.badge());
        let witness = ve
            .edge()
            .event_b_witnesses
            .first()
            .map_or("witness", String::as_str);
        let mid_y = (y_lower + y_upper_bottom) / 2;

        let _ = writeln!(
            svg,
            r##"  <line x1="120" y1="{y_lower}" x2="120" y2="{}" stroke="{color}" stroke-width="2.5" marker-end="url(#arrow-zoom)"/>
  <rect x="142" y="{}" width="698" height="38" rx="6" fill="#0b1220" stroke="{color}" stroke-width="1.2"/>
  <rect x="152" y="{}" width="256" height="22" rx="4" fill="{color}"/>
  <text x="280" y="{}" text-anchor="middle" fill="#0f172a" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" font-size="10.5" font-weight="700">{}</text>
  <text x="420" y="{}" fill="#cbd5e1" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" font-size="10.5">{}</text>"##,
            y_upper_bottom + 4,
            mid_y.saturating_sub(19),
            mid_y.saturating_sub(11),
            mid_y + 4,
            escape_xml(badge_label),
            mid_y + 4,
            escape_xml(witness)
        );
    }

    svg.push_str("</svg>\n");
    svg
}

#[cfg(test)]
mod tests {
    use super::*;
    use qme_core::zoom::{canonical_m3_channel_zoom_edges, verify_zoom_chain};

    #[test]
    fn xml_escaper_handles_all_special_chars() {
        assert_eq!(
            escape_xml(r#"a < b & c > "d" 'e'"#),
            "a &lt; b &amp; c &gt; &quot;d&quot; &#39;e&#39;"
        );
    }

    #[test]
    fn svg_emitters_are_deterministic_and_well_formed() {
        let m1 = render_mode_graph_svg(&default_mode_graph());
        let m2 = render_mode_graph_svg(&default_mode_graph());
        assert_eq!(m1, m2);
        assert!(m1.starts_with("<svg ") && m1.trim_end().ends_with("</svg>"));

        let e1 = render_effect_tree_svg(&default_effect_tree());
        assert!(e1.contains("LinearOneShot") && e1.contains("Multishot"));

        let chain = verify_zoom_chain(canonical_m3_channel_zoom_edges(), LivenessBadge::Live, true)
            .expect("canonical chain");
        let z1 = render_zoom_lattice_svg(chain.edges());
        assert!(z1.contains("LIVE") && z1.contains("TS") && z1.contains("witness"));
    }

    #[test]
    fn summary_nodes_render_with_dashed_border_and_dynamic_badge_pill() {
        let g = VizGraph::new(
            "Summary Test",
            vec![VizNode::collapsed_summary(
                "shared_summary",
                "12 trivial SHARED binding(s) collapsed",
                "f::a, f::b, f::c, +9 more",
                "SHARED x12",
                "#64748b",
                vec!["f::a".to_string()],
            )],
            Vec::new(),
        );
        let svg = render_mode_graph_svg(&g);
        assert!(svg.contains(r#"stroke-dasharray="6 4""#));
        assert!(svg.contains("SHARED x12"));
    }
}
