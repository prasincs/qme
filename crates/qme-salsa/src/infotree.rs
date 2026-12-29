//! Rich content-addressed `InfoTree` data model for `.qme` modules (`Obs_0`).
//!
//! Each [`DefInfoTree`] is keyed by `(module_path, def_name)` and stamped with the
//! SHA-256 [`DefinitionHash`] of its span-stripped canonical AST. All collections use
//! deterministic ordering (`Vec` in AST order or sorted `BTreeMap`/`BTreeSet`) so
//! JSON snapshots are byte-for-byte deterministic across repeated runs.

use crate::{DefinitionHash, InfoNode, InfoTree};
use qme_core::cbpv::Universe;
use qme_core::effects::EffectLabel;
use qme_core::lang::ast::Item;
use qme_core::lang::{
    AutoBadge, CheckedFn, Diagnostic, InferredDebugZoom, Span,
};
use qme_core::modes::{Linearity, Locality, Mode, Uniqueness};
use qme_core::qtt::Grade;
use qme_core::zoom::{LivenessBadge, VerifiedZoomChain, VerifiedZoomEdge};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fmt;

/// Top-level declaration kind in a `.qme` module.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum DefKind {
    Effect,
    Spec,
    Struct,
    Enum,
    ExternFn,
    Fn,
    Zoom,
    ZoomChain,
}

impl DefKind {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Effect => "effect",
            Self::Spec => "spec",
            Self::Struct => "struct",
            Self::Enum => "enum",
            Self::ExternFn => "extern_fn",
            Self::Fn => "fn",
            Self::Zoom => "zoom",
            Self::ZoomChain => "zoom_chain",
        }
    }
}

impl fmt::Display for DefKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Stable definition key `(ModulePath, DefName)`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct DefKey {
    pub module_path: String,
    pub def_name: String,
}

impl DefKey {
    pub fn new(module_path: impl Into<String>, def_name: impl Into<String>) -> Self {
        Self {
            module_path: module_path.into(),
            def_name: def_name.into(),
        }
    }
}

/// Detailed QTT grade & 3-axis OxCaml mode record for a parameter or local binding.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BindingModeInfo {
    pub name: String,
    pub is_param: bool,
    pub grade: Grade,
    pub mode: Mode,
    pub is_unique: bool,
    pub is_once: bool,
    pub is_local: bool,
}

impl BindingModeInfo {
    pub fn new(name: impl Into<String>, is_param: bool, grade: Grade, mode: Mode) -> Self {
        Self {
            name: name.into(),
            is_param,
            grade,
            mode,
            is_unique: mode.uniqueness == Uniqueness::Unique,
            is_once: mode.linearity == Linearity::Once,
            is_local: mode.locality == Locality::Local,
        }
    }
}

/// Grade-0 `Obs_0` probe or diagram construct kind.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ObsProbeKind {
    ObsBlock,
    Probe,
    Diagram,
}

/// Strictly isolated `Obs_0` probe marker recorded inside a [`DefInfoTree`].
///
/// Always carries `universe == Universe::Obs0` and `erased_before_mir == true`
/// (`specs/core_qme_calculus.md` §6.1).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ObsProbeMarker {
    pub universe: Universe,
    pub kind: ObsProbeKind,
    pub label: Option<String>,
    pub args: Vec<String>,
    pub erased_before_mir: bool,
}

/// L0 (Full Implementation) summary in Tier-1 Inferred Debug Zoom (`Obs_0`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DebugZoomL0 {
    pub statement_count: usize,
    pub loop_count: usize,
    pub unbounded_loop_count: usize,
    pub obs_probe_count: usize,
}

/// L1 (Ownership & Effect Skeleton) summary in Tier-1 Inferred Debug Zoom (`Obs_0`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DebugZoomL1 {
    pub unique_resources: Vec<String>,
    pub once_handles: Vec<String>,
    pub local_regions: Vec<String>,
    pub effect_ops: Vec<String>,
    pub defer_discharges: Vec<String>,
    pub private_provides: Vec<String>,
}

/// L2 (Caller Summary) in Tier-1 Inferred Debug Zoom (`Obs_0`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DebugZoomL2 {
    pub surviving_public_effects: Vec<String>,
    pub collapsed_internal_summary: Vec<String>,
    pub caller_obligations: Vec<String>,
}

/// Stratified `L0`/`L1`/`L2` Inferred Debug Zoom projection (`ADR-012`, strictly `Obs_0`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DebugZoomProjection {
    pub fn_name: String,
    pub universe: Universe,
    pub badge: AutoBadge,
    pub badge_label: String,
    pub l0: DebugZoomL0,
    pub l1: DebugZoomL1,
    pub l2: DebugZoomL2,
}

impl DebugZoomProjection {
    pub fn from_inferred(dz: &InferredDebugZoom) -> Self {
        Self {
            fn_name: dz.fn_name.clone(),
            universe: Universe::Obs0,
            badge: dz.auto_badge,
            badge_label: dz.auto_badge.to_string(),
            l0: DebugZoomL0 {
                statement_count: dz.statement_count,
                loop_count: dz.loop_count,
                unbounded_loop_count: dz.unbounded_loop_count,
                obs_probe_count: dz.obs_probe_count,
            },
            l1: DebugZoomL1 {
                unique_resources: dz.unique_resources.clone(),
                once_handles: dz.once_handles.clone(),
                local_regions: dz.local_regions.clone(),
                effect_ops: dz.effect_ops.clone(),
                defer_discharges: dz.defer_discharges.clone(),
                private_provides: dz.private_provides.clone(),
            },
            l2: DebugZoomL2 {
                surviving_public_effects: dz.surviving_public_effects.clone(),
                collapsed_internal_summary: dz.collapsed_internal_summary.clone(),
                caller_obligations: dz.caller_obligations.clone(),
            },
        }
    }
}

/// Per-definition static check output produced by Salsa's incremental `check_definition` query.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DefCheckSummary {
    pub module_path: String,
    pub def_name: String,
    pub def_kind: DefKind,
    pub content_hash: DefinitionHash,
    pub diagnostics: Vec<Diagnostic>,
    pub effect_label: Option<EffectLabel>,
    pub checked_fn: Option<CheckedFn>,
    pub verified_edge: Option<VerifiedZoomEdge>,
    pub verified_chain: Option<VerifiedZoomChain>,
    pub debug_zoom: Option<InferredDebugZoom>,
    pub smt_discharged: usize,
}

impl DefCheckSummary {
    pub fn is_ok(&self) -> bool {
        self.diagnostics.is_empty()
    }
}

/// Rich content-addressed `InfoTree` for one `.qme` definition.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DefInfoTree {
    pub module_path: String,
    pub def_name: String,
    pub def_kind: DefKind,
    pub span: Span,
    pub content_hash: DefinitionHash,
    pub direct_deps: Vec<String>,
    pub is_comptime: bool,
    pub binding_modes: Vec<BindingModeInfo>,
    pub effect_row: Vec<String>,
    pub debug_zoom: Option<DebugZoomProjection>,
    pub verified_zoom_badge: Option<LivenessBadge>,
    pub obs_probes: Vec<ObsProbeMarker>,
    pub diagnostics: Vec<Diagnostic>,
    pub nodes: Vec<InfoNode>,
}

impl DefInfoTree {
    /// Returns a copy with an updated source [`Span`] (used to attach live line/col
    /// positions without invalidating the span-independent memoized query result).
    pub fn with_span(&self, span: Span) -> Self {
        let mut cloned = self.clone();
        cloned.span = span;
        cloned
    }

    /// Projects this rich `.qme` `DefInfoTree` down to the M0/M1 [`InfoTree`] contract.
    pub fn to_legacy_info_tree(&self) -> InfoTree {
        InfoTree {
            def_name: self.def_name.clone(),
            def_hash: self.content_hash.clone(),
            nodes: self.nodes.clone(),
        }
    }

    /// Serializes this `DefInfoTree` to deterministic pretty-printed JSON.
    pub fn to_deterministic_json(&self) -> Result<String, serde_json::Error> {
        serde_json::to_string_pretty(self)
    }
}

/// Complete content-addressed `InfoTree` snapshot for an entire `.qme` module.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ModuleInfoTree {
    pub module_path: String,
    #[serde(default)]
    pub imports: Vec<String>,
    #[serde(default)]
    pub interface_hash: Option<DefinitionHash>,
    pub parse_error: Option<Diagnostic>,
    pub definition_order: Vec<String>,
    pub definitions: BTreeMap<String, DefInfoTree>,
}

impl ModuleInfoTree {
    /// Serializes this `ModuleInfoTree` to deterministic pretty-printed JSON.
    pub fn to_deterministic_json(&self) -> Result<String, serde_json::Error> {
        serde_json::to_string_pretty(self)
    }

    /// Returns the total number of `Obs_0` probe markers across all definitions in this module.
    pub fn total_obs_probes(&self) -> usize {
        self.definitions
            .values()
            .map(|d| d.obs_probes.len())
            .sum()
    }
}

/// Canonical exported public signature for one top-level declaration in a `.qme` module.
///
/// Strictly excludes function bodies and raw source spans so body-only edits NEVER
/// alter `signature_hash` or invalidate cross-module importers.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExportedSignature {
    pub def_name: String,
    pub def_kind: DefKind,
    pub signature_hash: DefinitionHash,
    /// Body-stripped canonical AST item injected into downstream modules during checking
    /// (`Item::Fn` is lowered to body-free `Item::ExternFn`).
    pub interface_item: Item,
}

/// Canonical public signature table for a `.qme` module (2-tier early-cutoff boundary).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ModuleInterface {
    pub module_path: String,
    /// Map of exported `fn`/`extern fn`/`struct`/`enum`/`spec`/`effect` names to
    /// their SHA-256 signature hash (strictly excluding function bodies).
    pub signatures: BTreeMap<String, DefinitionHash>,
    /// Exported signature entries keyed by symbol name.
    pub items: BTreeMap<String, ExportedSignature>,
    /// Aggregate SHA-256 hash over the entire public signature table.
    pub interface_hash: DefinitionHash,
}

/// Workspace-wide incremental check summary returned by `QmeSalsaDb::check_workspace_incremental`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WorkspaceCheckSummary {
    pub total_modules: usize,
    pub total_definitions: usize,
    pub modules_ok: usize,
    pub modules_with_errors: usize,
    pub total_diagnostics: usize,
    /// Diagnostics grouped by module path (only modules with non-empty diagnostics).
    pub diagnostics_by_module: BTreeMap<String, Vec<Diagnostic>>,
    /// Exact number of `check_definition` Salsa queries executed during this check pass.
    pub defs_recomputed: u64,
    /// Number of modules that had at least one definition recomputed during this check pass.
    pub modules_rechecked: usize,
    /// Sorted list of module paths that had at least one definition recomputed during this pass.
    pub rechecked_modules: Vec<String>,
    /// Total SMT proof obligations discharged across the workspace.
    pub smt_discharged: usize,
}

impl WorkspaceCheckSummary {
    pub fn is_ok(&self) -> bool {
        self.total_diagnostics == 0
    }
}
