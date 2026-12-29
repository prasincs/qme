//! WASM-Compatible Pure-Rust Headless JSON Projection API (`crates/qme-viz`).
//!
//! Designed for browser/WASM and `egui`/`egui_graphs` embedding (`ADR-008`, `ADR-015`):
//! - 100% pure Rust with ZERO `std::fs`, `std::process`, or native OpenGL/Wayland headers.
//! - Deterministic SHA-256 content-addressed projection keys (`grade0-viz.md`).
//! - Hygienic `TextEdit` JSON applicator ensuring `Obs_0` views never mutate live runtime memory.

use crate::graph::{ModeGraphOptions, VizGraph, build_effect_graph, build_mode_graph};
use crate::html::render_qme_report_html_with_options;
use crate::svg::{render_effect_tree_svg, render_mode_graph_svg, render_zoom_lattice_svg};
use crate::text_edit::{TextEdit, apply_text_edits};
use qme_core::lang::check_source;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

/// Compact diagnostic descriptor for WASM / JSON frontends.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WasmDiagnostic {
    pub code: String,
    pub message: String,
    pub line: usize,
    pub col: usize,
}

/// Complete deterministic Grade-0 (`Obs_0`) JSON projection bundle for WASM/browser/egui hosts.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WasmProjectionBundle {
    /// Content-addressed SHA-256 digest of the input `.qme` source (zero spurious widget reloads).
    pub source_sha256: String,
    pub title: String,
    pub ok: bool,
    pub diagnostic_count: usize,
    pub diagnostics: Vec<WasmDiagnostic>,
    pub mode_graph: VizGraph,
    pub effect_graph: VizGraph,
    pub mode_graph_svg: String,
    pub effect_tree_svg: String,
    pub zoom_lattice_svg: Option<String>,
    pub report_html: String,
    pub resource_critical_count: usize,
    pub collapsed_shared_count: usize,
    pub collapsed_shared_bindings: Vec<String>,
    pub debug_zoom_count: usize,
    pub verified_edge_count: usize,
    pub verified_chain_count: usize,
}

/// Computes lowercase hex SHA-256 of UTF-8 source text for content-addressed `Obs_0` caching.
pub fn content_sha256_hex(source: &str) -> String {
    let mut hasher = Sha256::new();
    hasher.update(source.as_bytes());
    let digest = hasher.finalize();
    let mut hex = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(&mut hex, "{b:02x}");
    }
    hex
}

/// Projects raw `.qme` source into a complete deterministic [`WasmProjectionBundle`].
pub fn project_qme_source(
    title: &str,
    source: &str,
    options: ModeGraphOptions,
) -> WasmProjectionBundle {
    let report = check_source(source);
    let mode_proj = build_mode_graph(&report, options);
    let effect_graph = build_effect_graph(&report);

    let mode_graph_svg = render_mode_graph_svg(&mode_proj.graph);
    let effect_tree_svg = render_effect_tree_svg(&effect_graph);
    let zoom_lattice_svg = if let Some(first_chain) = report.verified_chains.first() {
        Some(render_zoom_lattice_svg(first_chain.edges()))
    } else if !report.verified_edges.is_empty() {
        Some(render_zoom_lattice_svg(&report.verified_edges))
    } else {
        None
    };
    let report_html = render_qme_report_html_with_options(title, source, &report, options);

    let diagnostics: Vec<WasmDiagnostic> = report
        .diagnostics
        .iter()
        .map(|d| WasmDiagnostic {
            code: d.code.clone(),
            message: d.message.clone(),
            line: d.span.line,
            col: d.span.col,
        })
        .collect();

    WasmProjectionBundle {
        source_sha256: content_sha256_hex(source),
        title: title.to_string(),
        ok: report.is_ok(),
        diagnostic_count: diagnostics.len(),
        diagnostics,
        mode_graph: mode_proj.graph,
        effect_graph,
        mode_graph_svg,
        effect_tree_svg,
        zoom_lattice_svg,
        report_html,
        resource_critical_count: mode_proj.resource_critical_count,
        collapsed_shared_count: mode_proj.collapsed_shared_count,
        collapsed_shared_bindings: mode_proj.collapsed_shared_bindings,
        debug_zoom_count: report.debug_zooms.len(),
        verified_edge_count: report.verified_edges.len(),
        verified_chain_count: report.verified_chains.len(),
    }
}

/// Serializes [`project_qme_source`] directly to a JSON string for WASM / JS / egui host bridges.
pub fn project_qme_source_json(
    title: &str,
    source: &str,
    collapse_trivial_shared: bool,
) -> Result<String, serde_json::Error> {
    let opts = ModeGraphOptions {
        collapse_trivial_shared,
        shared_collapse_threshold: 1,
    };
    let bundle = project_qme_source(title, source, opts);
    serde_json::to_string(&bundle)
}

/// Pure-Rust WASM-ready shortcut: checks `.qme` source and returns deterministic Mode Graph SVG.
pub fn render_source_mode_graph_svg(source: &str, collapse_trivial_shared: bool) -> String {
    let report = check_source(source);
    let proj = build_mode_graph(
        &report,
        ModeGraphOptions {
            collapse_trivial_shared,
            shared_collapse_threshold: 1,
        },
    );
    render_mode_graph_svg(&proj.graph)
}

/// Pure-Rust WASM-ready shortcut: checks `.qme` source and returns standalone zero-JS HTML5 report.
pub fn render_source_report_html(
    title: &str,
    source: &str,
    collapse_trivial_shared: bool,
) -> String {
    let report = check_source(source);
    render_qme_report_html_with_options(
        title,
        source,
        &report,
        ModeGraphOptions {
            collapse_trivial_shared,
            shared_collapse_threshold: 1,
        },
    )
}

/// Hygienic `Obs_0` `TextEdit` batch applicator accepting a JSON array of [`TextEdit`].
pub fn apply_text_edits_json(source: &str, edits_json: &str) -> Result<String, String> {
    let edits: Vec<TextEdit> = serde_json::from_str(edits_json)
        .map_err(|e| format!("invalid TextEdit JSON payload: {e}"))?;
    apply_text_edits(source, &edits).map_err(|e| e.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wasm_projection_bundle_is_deterministic_and_content_addressed() {
        let src = r#"
fn sample(a: Int, b: Int, buf: 1 unique Array<Int>) -> Int {
    obs { #probe(a); }
    let _u = buf;
    return a + b;
}
"#;
        let j1 = project_qme_source_json("sample.qme", src, true).expect("serialize");
        let j2 = project_qme_source_json("sample.qme", src, true).expect("serialize");
        assert_eq!(j1, j2);

        let bundle: WasmProjectionBundle = serde_json::from_str(&j1).expect("deserialize");
        assert_eq!(bundle.source_sha256.len(), 64);
        assert!(bundle.ok);
        assert_eq!(bundle.collapsed_shared_count, 2);
        assert!(bundle.resource_critical_count >= 2);
        assert!(bundle.mode_graph_svg.starts_with("<svg "));
        assert!(bundle.effect_tree_svg.starts_with("<svg "));
        assert!(bundle.report_html.starts_with("<!DOCTYPE html>"));
        assert!(!bundle.report_html.contains("<script"));
    }

    #[test]
    fn wasm_text_edit_json_applies_hygienic_patch() {
        let src = "fn f(x: Int) -> Int { return x; }";
        let edits = r#"[{"file":"f.qme","start_byte":8,"end_byte":11,"replacement":"1 Int"}]"#;
        let out = apply_text_edits_json(src, edits).expect("apply json edits");
        assert_eq!(out, "fn f(x: 1 Int) -> Int { return x; }");
    }

    #[test]
    fn headless_library_modules_have_zero_fs_or_process_dependencies() {
        for (name, src) in [
            ("graph.rs", include_str!("graph.rs")),
            ("svg.rs", include_str!("svg.rs")),
            ("html.rs", include_str!("html.rs")),
            ("text_edit.rs", include_str!("text_edit.rs")),
            ("wasm_api.rs", include_str!("wasm_api.rs")),
        ] {
            let prod_code = src.split("#[cfg(test)]").next().unwrap_or(src);
            for line in prod_code.lines() {
                let trimmed = line.trim();
                if trimmed.starts_with("//") {
                    continue;
                }
                assert!(
                    !trimmed.contains("std::fs") && !trimmed.contains("std::process"),
                    "WASM-compatible module `{name}` must not depend on std::fs or std::process: `{trimmed}`"
                );
            }
        }
    }
}
