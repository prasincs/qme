//! Pure-Rust Grade-0 (`Obs_0`) Headless Graph Engine & Deterministic SVG/HTML Snapshot Exporter.
//!
//! Splits headless graph layout & static SVG/HTML rendering from M2's optional `eframe`/`egui_graphs`
//! interactive workbench (`ADR-008`), keeping default builds 100% free of native OpenGL/Wayland headers.

#![forbid(unsafe_code)]

pub mod graph;
pub mod html;
pub mod svg;
pub mod text_edit;

pub use graph::{VizEdge, VizGraph, VizNode};
pub use html::{render_m0_demo_html, render_qme_report_html};
pub use svg::{
    default_effect_tree, default_mode_graph, escape_xml, render_effect_tree_svg,
    render_mode_graph_svg, render_zoom_lattice_svg,
};
pub use text_edit::{TextEdit, TextEditError, apply_text_edits};
