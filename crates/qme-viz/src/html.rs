//! Self-contained Pure-Rust HTML5 + Inline SVG M0 Inspection Snapshot (`crates/qme-viz`).
//!
//! Zero external CDNs, zero Node.js/JS build chains, and zero GUI headers (`ADR-008`).

use crate::svg::{
    default_effect_tree, default_mode_graph, escape_xml, render_effect_tree_svg,
    render_mode_graph_svg, render_zoom_lattice_svg,
};
use qme_core::qtt::Grade;
use qme_core::zoom::VerifiedZoomChain;
use std::fmt::Write as _;

/// Generates a complete standalone HTML5 inspection report containing all 3 SVG projections
/// and live-computed QTT 5-point semiring tables.
pub fn render_m0_demo_html(verified_chain: &VerifiedZoomChain) -> String {
    let mode_svg = render_mode_graph_svg(&default_mode_graph());
    let effect_svg = render_effect_tree_svg(&default_effect_tree());
    let zoom_svg = render_zoom_lattice_svg(verified_chain.edges());
    let qtt_add_table = render_qtt_table("Addition (+)", |a, b| a.add(b).to_string());
    let qtt_mul_table = render_qtt_table("Multiplication (*)", |a, b| a.mul(b).to_string());
    let qtt_sub_table = render_qtt_table("Sub-Usaging (demand <= supply)", |demand, supply| {
        if Grade::sub_usage_allows(supply, demand) {
            "T".to_string()
        } else {
            "F".to_string()
        }
    });

    format!(
        r##"<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8"/>
  <meta name="viewport" content="width=device-width, initial-scale=1"/>
  <title>Core-QME M0 — Grade-0 (Obs_0) &amp; Verified Semantic Zoom Preview</title>
  <style>
    :root {{
      --bg: #020617;
      --card: #0f172a;
      --border: #1e293b;
      --text: #e2e8f0;
      --muted: #94a3b8;
      --accent: #38bdf8;
      --ok: #10b981;
      --warn: #f59e0b;
    }}
    body {{
      margin: 0;
      padding: 2rem;
      background: var(--bg);
      color: var(--text);
      font-family: ui-sans-serif, system-ui, -apple-system, sans-serif;
      line-height: 1.5;
    }}
    main {{
      max-width: 960px;
      margin: 0 auto;
    }}
    header {{
      border: 1px solid var(--border);
      background: var(--card);
      border-radius: 12px;
      padding: 1.5rem;
      margin-bottom: 1.5rem;
    }}
    h1 {{ margin: 0 0 0.5rem 0; font-size: 1.6rem; color: #f8fafc; }}
    h2 {{ margin: 0 0 0.75rem 0; font-size: 1.15rem; color: var(--accent); }}
    p.meta {{ margin: 0.25rem 0; color: var(--muted); font-size: 0.92rem; }}
    .pill {{
      display: inline-block;
      padding: 0.15rem 0.55rem;
      border-radius: 999px;
      font-family: ui-monospace, SFMono-Regular, Menlo, monospace;
      font-size: 0.78rem;
      font-weight: 700;
      margin-right: 0.4rem;
    }}
    .pill-ok {{ background: #064e3b; color: #6ee7b7; border: 1px solid #10b981; }}
    .pill-warn {{ background: #451a03; color: #fcd34d; border: 1px solid #f59e0b; }}
    section {{
      border: 1px solid var(--border);
      background: var(--card);
      border-radius: 12px;
      padding: 1.25rem;
      margin-bottom: 1.5rem;
      overflow-x: auto;
    }}
    .tables {{
      display: grid;
      grid-template-columns: repeat(auto-fit, minmax(260px, 1fr));
      gap: 1rem;
    }}
    table {{
      width: 100%;
      border-collapse: collapse;
      font-family: ui-monospace, SFMono-Regular, Menlo, monospace;
      font-size: 0.85rem;
    }}
    th, td {{
      border: 1px solid var(--border);
      padding: 0.35rem 0.5rem;
      text-align: center;
    }}
    th {{ background: #1e293b; color: #f8fafc; }}
    td.ok {{ color: #34d399; font-weight: 700; }}
    td.no {{ color: #f87171; }}
    svg {{ max-width: 100%; height: auto; display: block; margin: 0.5rem auto 0 auto; }}
  </style>
</head>
<body>
  <main>
    <header>
      <h1>Core-QME M0 — Pure-Rust Grade-0 (Obs_0) Inspection Snapshot</h1>
      <p class="meta">
        <span class="pill pill-ok">PURE RUST</span>
        <span class="pill pill-ok">Exec &le; Prop_0 &lt; Obs_0</span>
        <span class="pill pill-ok">COMPOSITE BADGE: {}</span>
        <span class="pill pill-warn">M0 PRE-FREEZE (NO specs/SHA256SUMS)</span>
      </p>
      <p class="meta">
        Generated deterministically by <code>crates/qme-viz</code> with zero JavaScript, zero external CDNs, and zero runtime binary overhead (all <code>Obs_0</code> views erase to <code>()</code> before MIR lowering).
      </p>
    </header>

    <section>
      <h2>1. Ownership &amp; 3-Axis OxCaml Mode Graph</h2>
      {mode_svg}
    </section>

    <section>
      <h2>2. Lexical Effect &amp; Control-Flow Linearity Tree (F&deg;_eff)</h2>
      {effect_svg}
    </section>

    <section>
      <h2>3. Verified Semantic Zoom Lattice (L0 &sqsubseteq; L1 &sqsubseteq; L2 &sqsubseteq; L3)</h2>
      <p class="meta">
        Composite Badge: <strong>{}</strong> (ts_lifts_under_live = <code>{}</code>). Asymmetric Mode Collapse: <code>unique</code> ring buffer collapses freely to pure <code>Seq&lt;T&gt;</code>; <code>once</code> handles (<code>Sender&lt;T&gt;</code>, <code>Receiver&lt;T&gt;</code>) remain preserved across all layers; private <code>Yield</code> collapses via Blaze context-local handler exclusion.
      </p>
      {zoom_svg}
    </section>

    <section>
      <h2>4. QTT 5-Point Semiring &#123;0, 1, Aff, Rel, omega&#125; (Live-Computed)</h2>
      <div class="tables">
        {qtt_add_table}
        {qtt_mul_table}
        {qtt_sub_table}
      </div>
    </section>
  </main>
</body>
</html>
"##,
        escape_xml(&verified_chain.composite_badge().to_string()),
        escape_xml(&verified_chain.composite_badge().to_string()),
        verified_chain.used_ts_lift_under_live(),
    )
}

fn render_qtt_table<F>(title: &str, cell: F) -> String
where
    F: Fn(Grade, Grade) -> String,
{
    let mut html = String::new();
    let _ = writeln!(html, "<div><h3>{}</h3><table><thead><tr><th></th>", escape_xml(title));
    for &g in &Grade::ALL {
        let _ = write!(html, "<th>{}</th>", escape_xml(&g.to_string()));
    }
    html.push_str("</tr></thead><tbody>");
    for &row in &Grade::ALL {
        let _ = write!(html, "<tr><th>{}</th>", escape_xml(&row.to_string()));
        for &col in &Grade::ALL {
            let val = cell(row, col);
            let cls = if val == "T" {
                " class=\"ok\""
            } else if val == "F" {
                " class=\"no\""
            } else {
                ""
            };
            let _ = write!(html, "<td{cls}>{}</td>", escape_xml(&val));
        }
        html.push_str("</tr>");
    }
    html.push_str("</tbody></table></div>");
    html
}

use crate::graph::{VizEdge, VizGraph, VizNode};
use qme_core::effects::ControlFlowLinearity;
use qme_core::lang::checker::CheckReport;
use qme_core::lang::debug_zoom::AutoBadge;
use qme_core::modes::{Linearity, Locality, Uniqueness};

/// Generates a standalone zero-JS HTML5/SVG Grade-0 (`Obs_0`) inspection report for any
/// checked `.qme` source file, including dynamic Ownership Mode Graph, Effect Tree,
/// Inferred `Obs_0` Debug Zoom (`ADR-012`), and any opt-in Verified Semantic Zoom lattice.
pub fn render_qme_report_html(title: &str, source: &str, report: &CheckReport) -> String {
    let mut mode_nodes = Vec::new();
    for f in &report.functions {
        for (idx, (bname, grade, mode)) in f.bindings.iter().enumerate() {
            let (badge, color) = if mode.linearity == Linearity::Once {
                ("ONCE", "#f59e0b")
            } else if mode.uniqueness == Uniqueness::Unique {
                ("UNIQUE", "#38bdf8")
            } else if mode.locality == Locality::Local {
                ("LOCAL", "#a78bfa")
            } else {
                ("SHARED", "#64748b")
            };
            let id = format!("{}_{idx}_{bname}", f.name);
            mode_nodes.push(VizNode {
                id,
                label: format!("{}::{}", f.name, bname),
                subtitle: format!("grade={grade} | {mode}"),
                badge: Some(badge.to_string()),
                accent: color.to_string(),
            });
        }
    }
    if mode_nodes.is_empty() {
        mode_nodes.push(VizNode {
            id: "empty".to_string(),
            label: "No runtime bindings in module".to_string(),
            subtitle: "pure spec or zoom module".to_string(),
            badge: Some("PURE".to_string()),
            accent: "#10b981".to_string(),
        });
    }
    let mode_graph = VizGraph::new(
        "Ownership & 3-Axis Mode Graph (Obs_0 — From Checked .qme)",
        mode_nodes,
        Vec::new(),
    );

    let mut eff_nodes = Vec::new();
    let mut eff_edges = Vec::new();
    for eff in &report.effects {
        let (badge, color, desc) = match eff.cfl {
            ControlFlowLinearity::LinearOneShot => (
                "1-SHOT",
                "#10b981",
                "LinearOneShot (1) — preserves unique/once",
            ),
            ControlFlowLinearity::AbortiveOneShot => (
                "DEFER",
                "#f59e0b",
                "AbortiveOneShot (0..1) — per-binding defer required",
            ),
            ControlFlowLinearity::Multishot => (
                "MULTI",
                "#ef4444",
                "Multishot (0..N) — rejects once/unique/non-omega",
            ),
        };
        eff_nodes.push(VizNode {
            id: format!("eff_{}", eff.name),
            label: format!("effect {}", eff.name),
            subtitle: desc.to_string(),
            badge: Some(badge.to_string()),
            accent: color.to_string(),
        });
    }
    for f in &report.functions {
        if !f.effects.is_empty() {
            let fid = format!("fn_{}", f.name);
            eff_nodes.push(VizNode {
                id: fid.clone(),
                label: format!("fn {}", f.name),
                subtitle: format!("declares ! ({})", f.effects.join(" + ")),
                badge: Some("FN".to_string()),
                accent: "#38bdf8".to_string(),
            });
            for eff in &f.effects {
                eff_edges.push(VizEdge {
                    from: fid.clone(),
                    to: format!("eff_{eff}"),
                    label: "performs".to_string(),
                    badge: None,
                });
            }
        }
    }
    if eff_nodes.is_empty() {
        eff_nodes.push(VizNode {
            id: "pure_eff".to_string(),
            label: "Pure module (ζ = ∅)".to_string(),
            subtitle: "Zero algebraic effects declared".to_string(),
            badge: Some("PURE".to_string()),
            accent: "#10b981".to_string(),
        });
    }
    let eff_graph = VizGraph::new(
        "Lexical Effects & Control-Flow Linearity (F°_eff)",
        eff_nodes,
        eff_edges,
    );

    let mode_svg = render_mode_graph_svg(&mode_graph);
    let effect_svg = render_effect_tree_svg(&eff_graph);

    let mut debug_zoom_html = String::new();
    for dz in &report.debug_zooms {
        let pill_cls = match dz.auto_badge {
            AutoBadge::AutoTs => "pill-ok",
            AutoBadge::AutoTiUnproven => "pill-warn",
        };
        let _ = writeln!(
            debug_zoom_html,
            "<div class=\"dz-card\"><h3><code>fn {}</code> <span class=\"pill {pill_cls}\">{}</span></h3>",
            escape_xml(&dz.fn_name),
            escape_xml(&dz.auto_badge.to_string())
        );
        let _ = writeln!(
            debug_zoom_html,
            "<div class=\"dz-grid\">\
             <div><strong>L0 — Full Impl</strong><ul><li>Statements: {}</li><li>Loops: {} (unbounded: {})</li><li>Obs_0 probes: {}</li></ul></div>\
             <div><strong>L1 — Ownership &amp; Effect Skeleton</strong><ul><li>Unique: {}</li><li>Once: {}</li><li>Regions: {}</li><li>Effects: {}</li><li>Defers: {}</li></ul></div>\
             <div><strong>L2 — Caller Summary (Obs_0 AUTO)</strong><ul><li>Public effects: {}</li><li>Collapsed: {}</li><li>Obligations: {}</li></ul></div>\
             </div></div>",
            dz.statement_count,
            dz.loop_count,
            dz.unbounded_loop_count,
            dz.obs_probe_count,
            escape_xml(&join_or_none(&dz.unique_resources)),
            escape_xml(&join_or_none(&dz.once_handles)),
            escape_xml(&join_or_none(&dz.local_regions)),
            escape_xml(&join_or_none(&dz.effect_ops)),
            escape_xml(&join_or_none(&dz.defer_discharges)),
            escape_xml(&join_or_none(&dz.surviving_public_effects)),
            escape_xml(&join_or_none(&dz.collapsed_internal_summary)),
            escape_xml(&join_or_none(&dz.caller_obligations)),
        );
    }
    if debug_zoom_html.is_empty() {
        debug_zoom_html.push_str("<p class=\"meta\">No functions in this module.</p>");
    }

    let zoom_section = if !report.verified_chains.is_empty() {
        let mut s = String::new();
        for ch in &report.verified_chains {
            let _ = writeln!(
                s,
                "<p class=\"meta\"><span class=\"pill pill-ok\">VERIFIED CHAIN: {}</span> (ts_lifts_under_live = <code>{}</code>)</p>",
                escape_xml(&ch.composite_badge().to_string()),
                ch.used_ts_lift_under_live()
            );
            s.push_str(&render_zoom_lattice_svg(ch.edges()));
        }
        s
    } else if !report.verified_edges.is_empty() {
        render_zoom_lattice_svg(&report.verified_edges)
    } else {
        "<p class=\"meta\">No explicit opt-in <code>zoom</code> contracts in this file (see Inferred <code>Obs_0</code> Debug Zoom above).</p>".to_string()
    };

    let status_pill = if report.is_ok() {
        "<span class=\"pill pill-ok\">CHECK: PASS (0 diagnostics)</span>".to_string()
    } else {
        format!(
            "<span class=\"pill pill-err\">CHECK: {} DIAGNOSTIC(S)</span>",
            report.diagnostics.len()
        )
    };

    let mut diag_html = String::new();
    if report.diagnostics.is_empty() {
        diag_html.push_str("<p class=\"meta\">All static Core-QME checks passed.</p>");
    } else {
        diag_html.push_str("<ul>");
        for d in &report.diagnostics {
            let _ = writeln!(
                diag_html,
                "<li><code>{}</code></li>",
                escape_xml(&d.to_string())
            );
        }
        diag_html.push_str("</ul>");
    }

    format!(
        r##"<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8"/>
  <meta name="viewport" content="width=device-width, initial-scale=1"/>
  <title>Core-QME Check Report — {title_esc}</title>
  <style>
    :root {{ --bg: #020617; --card: #0f172a; --border: #1e293b; --text: #e2e8f0; --muted: #94a3b8; --accent: #38bdf8; }}
    body {{ margin: 0; padding: 2rem; background: var(--bg); color: var(--text); font-family: ui-sans-serif, system-ui, sans-serif; line-height: 1.5; }}
    main {{ max-width: 980px; margin: 0 auto; }}
    header, section {{ border: 1px solid var(--border); background: var(--card); border-radius: 12px; padding: 1.25rem; margin-bottom: 1.25rem; overflow-x: auto; }}
    h1 {{ margin: 0 0 0.5rem 0; font-size: 1.45rem; color: #f8fafc; }}
    h2 {{ margin: 0 0 0.75rem 0; font-size: 1.1rem; color: var(--accent); }}
    h3 {{ margin: 0 0 0.5rem 0; font-size: 1rem; color: #f8fafc; }}
    p.meta {{ margin: 0.25rem 0; color: var(--muted); font-size: 0.9rem; }}
    .pill {{ display: inline-block; padding: 0.15rem 0.55rem; border-radius: 999px; font-family: ui-monospace, Menlo, monospace; font-size: 0.76rem; font-weight: 700; margin-right: 0.35rem; }}
    .pill-ok {{ background: #064e3b; color: #6ee7b7; border: 1px solid #10b981; }}
    .pill-warn {{ background: #451a03; color: #fcd34d; border: 1px solid #f59e0b; }}
    .pill-err {{ background: #450a0a; color: #fca5a5; border: 1px solid #ef4444; }}
    .dz-card {{ border: 1px solid #334155; border-radius: 8px; padding: 0.9rem; margin-bottom: 0.9rem; background: #0b1220; }}
    .dz-grid {{ display: grid; grid-template-columns: repeat(auto-fit, minmax(250px, 1fr)); gap: 0.8rem; font-size: 0.86rem; }}
    .dz-grid ul {{ margin: 0.35rem 0 0 1.1rem; padding: 0; color: #cbd5e1; }}
    pre {{ background: #020617; border: 1px solid #1e293b; border-radius: 8px; padding: 0.9rem; overflow-x: auto; font-family: ui-monospace, Menlo, monospace; font-size: 0.83rem; color: #e2e8f0; }}
    svg {{ max-width: 100%; height: auto; display: block; margin: 0.5rem auto 0 auto; }}
  </style>
</head>
<body>
  <main>
    <header>
      <h1>Core-QME Grade-0 (Obs_0) Report — {title_esc}</h1>
      <p class="meta">
        {status_pill}
        <span class="pill pill-ok">PURE RUST</span>
        <span class="pill pill-warn">AUTO DEBUG ZOOM = Obs_0 (UNPROVEN)</span>
      </p>
    </header>
    <section><h2>1. Diagnostics</h2>{diag_html}</section>
    <section><h2>2. Inferred Debug Zoom (Obs_0 — Zero Boilerplate)</h2>{debug_zoom_html}</section>
    <section><h2>3. Ownership &amp; 3-Axis Mode Graph</h2>{mode_svg}</section>
    <section><h2>4. Lexical Effect &amp; Control-Flow Linearity Tree</h2>{effect_svg}</section>
    <section><h2>5. Opt-In Verified Semantic Zoom (Prop_0)</h2>{zoom_section}</section>
    <section><h2>6. Checked Source</h2><pre>{source_esc}</pre></section>
  </main>
</body>
</html>
"##,
        title_esc = escape_xml(title),
        source_esc = escape_xml(source),
    )
}

fn join_or_none(items: &[String]) -> String {
    if items.is_empty() {
        "none".to_string()
    } else {
        items.join("; ")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use qme_core::lang::check_source;
    use qme_core::zoom::{LivenessBadge, canonical_m3_channel_zoom_edges, verify_zoom_chain};

    #[test]
    fn renders_complete_self_contained_html_document() {
        let chain = verify_zoom_chain(canonical_m3_channel_zoom_edges(), LivenessBadge::Live, true)
            .expect("canonical chain");
        let html = render_m0_demo_html(&chain);
        assert!(html.starts_with("<!DOCTYPE html>"));
        assert!(html.contains("<svg "));
        assert!(html.contains("Verified Semantic Zoom Lattice"));
        assert!(html.contains("QTT 5-Point Semiring"));
        assert!(!html.contains("<script"));
    }

    #[test]
    fn renders_dynamic_qme_report_with_debug_zoom() {
        let src = "fn demo(x: 1 Int) -> Int { obs { #probe(x); } return x; }";
        let report = check_source(src);
        let html = render_qme_report_html("demo.qme", src, &report);
        assert!(html.contains("AUTO [TS"));
        assert!(html.contains("Inferred Debug Zoom"));
        assert!(!html.contains("<script"));
    }
}
