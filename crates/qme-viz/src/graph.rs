//! Headless graph model shared between static SVG/HTML exports and future M2 `egui_graphs` shell.

use serde::{Deserialize, Serialize};

/// A node in a headless Core-QME visualization graph.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VizNode {
    pub id: String,
    pub label: String,
    pub subtitle: String,
    pub badge: Option<String>,
    pub accent: String,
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
