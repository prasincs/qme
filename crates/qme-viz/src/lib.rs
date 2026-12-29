//! Pure-Rust Grade-0 (`Obs_0`) Headless Graph Engine, WASM Projection API, & Deterministic SVG/HTML Snapshot Exporter.
//!
//! Splits headless graph layout & static SVG/HTML rendering from M2's optional `eframe`/`egui_graphs`
//! interactive workbench (`ADR-008`, `ADR-015`), keeping default builds 100% free of native OpenGL/Wayland headers
//! and all library modules 100% free of `std::fs` / `std::process` for direct WASM embedding.

#![forbid(unsafe_code)]

pub mod graph;
pub mod html;
pub mod svg;
pub mod text_edit;
pub mod wasm_api;

pub use graph::{
    ModeGraphOptions, ModeGraphProjection, VizEdge, VizGraph, VizNode, build_effect_graph,
    build_mode_graph, is_trivial_shared_binding,
};
pub use html::{
    render_m0_demo_html, render_qme_report_html, render_qme_report_html_with_options,
};
pub use svg::{
    default_effect_tree, default_mode_graph, escape_xml, render_effect_tree_svg,
    render_mode_graph_svg, render_zoom_lattice_svg,
};
pub use text_edit::{TextEdit, TextEditError, apply_text_edits};
pub use wasm_api::{
    WasmDiagnostic, WasmProjectionBundle, apply_text_edits_json, content_sha256_hex,
    project_qme_source, project_qme_source_json, render_source_mode_graph_svg,
    render_source_report_html,
};
