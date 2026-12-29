//! Headless graph model shared between static SVG/HTML exports, WASM JSON projections,
//! and future M2 `egui_graphs` UI shells (`ADR-008`, `ADR-015`).
//!
//! Strictly pure-Rust and WASM-compatible: ZERO `std::fs`, `std::process`, or native GUI dependencies.

use qme_core::effects::ControlFlowLinearity;
use qme_core::lang::checker::CheckReport;
use qme_core::modes::{Linearity, Locality, Mode, Uniqueness};
use qme_core::qtt::Grade;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

/// A node in a headless Core-QME visualization graph.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VizNode {
    pub id: String,
    pub label: String,
    pub subtitle: String,
    pub badge: Option<String>,
    pub accent: String,
    /// True when this node represents a collapsed group of trivial scalar bindings (`ADR-015`).
    #[serde(default)]
    pub is_summary: bool,
    /// Expanded member descriptors when `is_summary == true` (for interactive toggle/inspection).
    #[serde(default)]
    pub collapsed_members: Vec<String>,
}

impl VizNode {
    pub fn new(
        id: impl Into<String>,
        label: impl Into<String>,
        subtitle: impl Into<String>,
        badge: Option<String>,
        accent: impl Into<String>,
    ) -> Self {
        Self {
            id: id.into(),
            label: label.into(),
            subtitle: subtitle.into(),
            badge,
            accent: accent.into(),
            is_summary: false,
            collapsed_members: Vec::new(),
        }
    }

    /// Constructs a compact summary node representing collapsed trivial `SHARED` bindings.
    pub fn collapsed_summary(
        id: impl Into<String>,
        label: impl Into<String>,
        subtitle: impl Into<String>,
        badge: impl Into<String>,
        accent: impl Into<String>,
        collapsed_members: Vec<String>,
    ) -> Self {
        Self {
            id: id.into(),
            label: label.into(),
            subtitle: subtitle.into(),
            badge: Some(badge.into()),
            accent: accent.into(),
            is_summary: true,
            collapsed_members,
        }
    }
}

/// A directed edge in a headless Core-QME visualization graph.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VizEdge {
    pub from: String,
    pub to: String,
    pub label: String,
    pub badge: Option<String>,
}

impl VizEdge {
    pub fn new(
        from: impl Into<String>,
        to: impl Into<String>,
        label: impl Into<String>,
        badge: Option<String>,
    ) -> Self {
        Self {
            from: from.into(),
            to: to.into(),
            label: label.into(),
            badge,
        }
    }
}

/// Headless visualization graph container.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VizGraph {
    pub title: String,
    pub nodes: Vec<VizNode>,
    pub edges: Vec<VizEdge>,
}

impl VizGraph {
    pub fn new(title: impl Into<String>, nodes: Vec<VizNode>, edges: Vec<VizEdge>) -> Self {
        Self {
            title: title.into(),
            nodes,
            edges,
        }
    }
}

/// Options controlling empirical v0.2 mode-graph density reduction (`ADR-015`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct ModeGraphOptions {
    /// When `true` (default in v0.2), groups trivial scalar `SHARED` (`aliased`, `many`, `global`)
    /// bindings into a compact summary node while keeping all resource-critical nodes (`unique`,
    /// `once`, `local`, `Cap<...>`, `Obs_0` probes, `region`/`defer` scopes) prominently expanded.
    pub collapse_trivial_shared: bool,
    /// Minimum number of trivial `SHARED` bindings required to emit a collapsed summary node.
    /// Defaults to `1` when `collapse_trivial_shared` is enabled.
    pub shared_collapse_threshold: usize,
}

impl Default for ModeGraphOptions {
    fn default() -> Self {
        Self {
            collapse_trivial_shared: true,
            shared_collapse_threshold: 1,
        }
    }
}

/// Result of projecting a checked `.qme` module into an Ownership & 3-Axis Mode Graph.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ModeGraphProjection {
    pub graph: VizGraph,
    pub resource_critical_count: usize,
    pub collapsed_shared_count: usize,
    pub collapsed_shared_bindings: Vec<String>,
    pub options: ModeGraphOptions,
}

/// Returns `true` when a binding is a trivial scalar `SHARED` (`aliased`, `many`, `global`)
/// binding rather than a resource-critical handle, capability, or linear/ghost binding.
pub fn is_trivial_shared_binding(
    binding_name: &str,
    grade: Grade,
    mode: Mode,
    capability_names: &BTreeSet<String>,
) -> bool {
    if mode.linearity == Linearity::Once
        || mode.uniqueness == Uniqueness::Unique
        || mode.locality == Locality::Local
    {
        return false;
    }
    if matches!(grade, Grade::Zero | Grade::One) {
        return false;
    }
    if is_capability_name(binding_name, capability_names) {
        return false;
    }
    mode == Mode::global_shared()
}

fn is_capability_name(binding_name: &str, capability_names: &BTreeSet<String>) -> bool {
    binding_name == "cap"
        || binding_name.starts_with("cap_")
        || binding_name.contains("Cap<")
        || capability_names.contains(binding_name)
}

/// Builds the v0.2 Ownership & 3-Axis Mode Graph from a [`CheckReport`], collapsing trivial
/// scalar `SHARED` bindings into a compact summary node when enabled (`ADR-015`).
pub fn build_mode_graph(report: &CheckReport, options: ModeGraphOptions) -> ModeGraphProjection {
    let mut capability_names = BTreeSet::new();
    for dz in &report.debug_zooms {
        for prov in &dz.private_provides {
            if let Some(cap) = prov.split_whitespace().next() {
                capability_names.insert(
                    cap.trim_matches(|c: char| !c.is_alphanumeric() && c != '_')
                        .to_string(),
                );
            }
        }
        for op in &dz.effect_ops {
            let trimmed = op.trim().strip_prefix("perform ").unwrap_or(op.trim());
            if let Some((recv, _)) = trimmed.split_once('.') {
                let name = recv
                    .trim()
                    .trim_matches(|c: char| !c.is_alphanumeric() && c != '_');
                if !name.is_empty() {
                    capability_names.insert(name.to_string());
                }
            }
        }
    }

    let mut nodes = Vec::new();
    let mut edges = Vec::new();
    let mut trivial_shared: Vec<(String, String, String)> = Vec::new();
    let mut resource_critical_count = 0usize;

    for f in &report.functions {
        for (idx, (bname, grade, mode)) in f.bindings.iter().enumerate() {
            let id = format!("{}_{idx}_{bname}", f.name);
            let qualified = format!("{}::{}", f.name, bname);
            let subtitle = format!("grade={grade} | {mode}");

            if is_trivial_shared_binding(bname, *grade, *mode, &capability_names) {
                trivial_shared.push((id, qualified, subtitle));
                continue;
            }

            let (badge, color) = if mode.linearity == Linearity::Once {
                ("ONCE", "#f59e0b")
            } else if mode.uniqueness == Uniqueness::Unique {
                ("UNIQUE", "#38bdf8")
            } else if mode.locality == Locality::Local {
                ("LOCAL", "#a78bfa")
            } else if is_capability_name(bname, &capability_names) {
                ("CAP", "#10b981")
            } else if *grade == Grade::Zero {
                ("GRADE-0", "#6366f1")
            } else {
                ("LINEAR", "#f59e0b")
            };

            resource_critical_count += 1;
            nodes.push(VizNode::new(id, qualified, subtitle, Some(badge.to_string()), color));
        }
    }

    // Prominently include resource-critical scope & Obs_0 probe nodes from Inferred Debug Zoom.
    for dz in &report.debug_zooms {
        for (r_idx, region_desc) in dz.local_regions.iter().enumerate() {
            if region_desc.starts_with("local param") {
                continue;
            }
            let rid = format!("region_{}_{r_idx}", dz.fn_name);
            resource_critical_count += 1;
            nodes.push(VizNode::new(
                rid,
                format!("{}::{region_desc}", dz.fn_name),
                "lexical region scope (local escape blocked)",
                Some("REGION".to_string()),
                "#a78bfa",
            ));
        }
        for (d_idx, defer_desc) in dz.defer_discharges.iter().enumerate() {
            let did = format!("defer_{}_{d_idx}", dz.fn_name);
            resource_critical_count += 1;
            nodes.push(VizNode::new(
                did.clone(),
                format!("{}::defer {defer_desc}", dz.fn_name),
                "lexical discharge for abortive exit safety",
                Some("DEFER".to_string()),
                "#f59e0b",
            ));
            // Link defer discharge to matching once/linear binding if present in same function.
            if let Some(target_var) = defer_desc.split("=>").next().map(str::trim)
                && let Some(target_node) = nodes.iter().find(|n| {
                    !n.is_summary && n.label == format!("{}::{target_var}", dz.fn_name)
                })
            {
                edges.push(VizEdge::new(
                    did,
                    target_node.id.clone(),
                    "lexical defer discharge",
                    Some("SAFE".to_string()),
                ));
            }
        }
        for (p_idx, prov_desc) in dz.private_provides.iter().enumerate() {
            let pid = format!("provide_{}_{p_idx}", dz.fn_name);
            resource_critical_count += 1;
            nodes.push(VizNode::new(
                pid,
                format!("{}::provide {prov_desc}", dz.fn_name),
                "context-local Cap<...> handler scope",
                Some("CAP".to_string()),
                "#10b981",
            ));
        }
        if dz.obs_probe_count > 0 {
            let oid = format!("obs_{}", dz.fn_name);
            resource_critical_count += 1;
            nodes.push(VizNode::new(
                oid,
                format!("{}::obs ({} probe/s)", dz.fn_name, dz.obs_probe_count),
                "Grade-0 Obs_0 — erases to () before MIR",
                Some("OBS_0".to_string()),
                "#6366f1",
            ));
        }
    }

    let mut collapsed_shared_bindings = Vec::new();
    let mut collapsed_shared_count = 0usize;

    if options.collapse_trivial_shared
        && !trivial_shared.is_empty()
        && trivial_shared.len() >= options.shared_collapse_threshold.max(1)
    {
        collapsed_shared_count = trivial_shared.len();
        for (_, qual, sub) in &trivial_shared {
            collapsed_shared_bindings.push(format!("{qual} ({sub})"));
        }
        let preview_names: Vec<&str> = trivial_shared
            .iter()
            .take(3)
            .map(|(_, qual, _)| qual.as_str())
            .collect();
        let preview = if collapsed_shared_count > 3 {
            format!(
                "{}, +{} more (aliased, many, global)",
                preview_names.join(", "),
                collapsed_shared_count - 3
            )
        } else {
            format!("{} (aliased, many, global)", preview_names.join(", "))
        };
        nodes.push(VizNode::collapsed_summary(
            "shared_summary",
            format!("{collapsed_shared_count} trivial SHARED binding(s) collapsed"),
            preview,
            format!("SHARED x{collapsed_shared_count}"),
            "#64748b",
            collapsed_shared_bindings.clone(),
        ));
    } else {
        for (id, qual, sub) in trivial_shared {
            nodes.push(VizNode::new(
                id,
                qual,
                sub,
                Some("SHARED".to_string()),
                "#64748b",
            ));
        }
    }

    if nodes.is_empty() {
        nodes.push(VizNode::new(
            "empty",
            "No runtime bindings in module",
            "pure spec or zoom module",
            Some("PURE".to_string()),
            "#10b981",
        ));
    }

    let title = if collapsed_shared_count > 0 {
        format!(
            "Ownership & 3-Axis Mode Graph (Obs_0 — {resource_critical_count} critical, {collapsed_shared_count} SHARED collapsed)"
        )
    } else {
        "Ownership & 3-Axis Mode Graph (Obs_0 — From Checked .qme)".to_string()
    };

    ModeGraphProjection {
        graph: VizGraph::new(title, nodes, edges),
        resource_critical_count,
        collapsed_shared_count,
        collapsed_shared_bindings,
        options,
    }
}

/// Builds the Lexical Effects & Control-Flow Linearity (`F°_eff`) graph from a [`CheckReport`].
pub fn build_effect_graph(report: &CheckReport) -> VizGraph {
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
        eff_nodes.push(VizNode::new(
            format!("eff_{}", eff.name),
            format!("effect {}", eff.name),
            desc,
            Some(badge.to_string()),
            color,
        ));
    }
    for f in &report.functions {
        if !f.effects.is_empty() {
            let fid = format!("fn_{}", f.name);
            eff_nodes.push(VizNode::new(
                fid.clone(),
                format!("fn {}", f.name),
                format!("declares ! ({})", f.effects.join(" + ")),
                Some("FN".to_string()),
                "#38bdf8",
            ));
            for eff in &f.effects {
                eff_edges.push(VizEdge::new(
                    fid.clone(),
                    format!("eff_{eff}"),
                    "performs",
                    None,
                ));
            }
        }
    }
    if eff_nodes.is_empty() {
        eff_nodes.push(VizNode::new(
            "pure_eff",
            "Pure module (ζ = ∅)",
            "Zero algebraic effects declared",
            Some("PURE".to_string()),
            "#10b981",
        ));
    }
    VizGraph::new(
        "Lexical Effects & Control-Flow Linearity (F°_eff)",
        eff_nodes,
        eff_edges,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use qme_core::lang::check_source;

    #[test]
    fn collapses_trivial_shared_bindings_while_keeping_resource_critical_expanded() {
        let src = r#"
effect Cancel : AbortiveOneShot { op fail() -> () }
extern fn release(tx: 1 once unique TxHandle) -> ();

fn close_tx(tx: 1 once unique TxHandle) -> () {
    release(tx);
    return ();
}

fn transfer(
    a: Int,
    b: Int,
    c: Int,
    buf: Aff unique Array<Int>,
    tx: 1 once unique TxHandle,
    cap_c: Cap<Cancel>
) -> Int ! (Cancel) {
    let i = a + b;
    let j = i + c;
    defer tx => close_tx(tx) {
        if j < 0 {
            let _ = perform cap_c.fail();
        }
        obs { #probe(j); }
    }
    let _u = buf;
    close_tx(tx);
    return j;
}
"#;
        let report = check_source(src);
        assert!(
            report.is_ok(),
            "test .qme source should check cleanly, got: {:?}",
            report.diagnostics
        );
        let collapsed = build_mode_graph(&report, ModeGraphOptions::default());
        assert!(
            collapsed.collapsed_shared_count >= 5,
            "expected a, b, c, i, j trivial SHARED bindings collapsed, got {}",
            collapsed.collapsed_shared_count
        );
        assert!(
            collapsed
                .graph
                .nodes
                .iter()
                .any(|n| n.is_summary && n.id == "shared_summary"),
            "expected compact shared_summary node"
        );
        // Resource-critical nodes remain expanded!
        assert!(
            collapsed
                .graph
                .nodes
                .iter()
                .any(|n| !n.is_summary && n.label == "transfer::buf"),
            "unique buf must remain expanded"
        );
        assert!(
            collapsed
                .graph
                .nodes
                .iter()
                .any(|n| !n.is_summary && n.label == "transfer::tx"),
            "once tx must remain expanded"
        );
        assert!(
            collapsed
                .graph
                .nodes
                .iter()
                .any(|n| !n.is_summary && n.label == "transfer::cap_c"),
            "Cap<Cancel> must remain expanded"
        );
        assert!(
            collapsed
                .graph
                .nodes
                .iter()
                .any(|n| !n.is_summary && n.badge.as_deref() == Some("DEFER")),
            "defer discharge must remain expanded"
        );
        assert!(
            collapsed
                .graph
                .nodes
                .iter()
                .any(|n| !n.is_summary && n.badge.as_deref() == Some("OBS_0")),
            "Obs_0 probe must remain expanded"
        );

        // Toggle off: every binding expands individually with 0 collapsed summary nodes.
        let expanded = build_mode_graph(
            &report,
            ModeGraphOptions {
                collapse_trivial_shared: false,
                shared_collapse_threshold: 1,
            },
        );
        assert_eq!(expanded.collapsed_shared_count, 0);
        assert!(!expanded.graph.nodes.iter().any(|n| n.is_summary));
        assert!(expanded.graph.nodes.len() > collapsed.graph.nodes.len());
    }
}
