//! Verified Semantic Zoom (`L0 <= L1 <= L2 <= L3`) Invariant Checker.
//!
//! Implements `specs/semantic_zoom_contract.md`:
//! - Explicit liveness badges (`TI < TS < LIVE`) with meet composition (`compose_badges`)
//!   and strict rejection of `TI`-under-`LIVE` divergence laundering (`Z-No-Launder`).
//! - Mandatory Event-B gluing invariants & explicit witness instantiations (`Z-Glue`, `Z-Witness`).
//! - Asymmetric Mode Collapse Law (`unique` collapses freely; `once` preserved unless
//!   lexically discharged across normal & abortive paths).
//! - Lexical Effect Collapse & Blaze context-local handler exclusion (`Z-CtxLocal`, `Z-ExtEff`).

use crate::modes::{Linearity, Locality, Mode, Uniqueness};
use serde::{Deserialize, Serialize};
use std::fmt;
use thiserror::Error;

/// Explicit machine-checked liveness badge (`TI < TS < LIVE`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum LivenessBadge {
    /// Termination-Insensitive (safety only; infinite loops / deadlocks NOT ruled out).
    Ti,
    /// Termination-Sensitive (`decreases` measure or ITree `eutt`).
    Ts,
    /// Fair-scheduler liveness (`TS` + Simuliris/Lion ghost event progress).
    Live,
}

impl fmt::Display for LivenessBadge {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Ti => write!(f, "TI"),
            Self::Ts => write!(f, "TS"),
            Self::Live => write!(f, "LIVE"),
        }
    }
}

/// Exact badge composition meet law: `compose_badges(a, b) = min(a, b)`.
pub fn compose_badges(a: LivenessBadge, b: LivenessBadge) -> LivenessBadge {
    a.min(b)
}

/// Mode transformation across a single zoom edge `M_low <= M_high`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ModeBoundary {
    pub name: String,
    pub low_mode: Mode,
    /// `None` indicates collapsing into a pure mathematical value in `M_high`.
    pub high_mode: Option<Mode>,
    /// True iff a verified lexical scope (`defer` / join) proves exact linear consumption on all paths.
    pub lexical_discharge_proved: bool,
}

/// Effect boundary across a single zoom edge `M_low <= M_high`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EffectBoundary {
    pub name: String,
    /// True iff the effect capability is created privately inside lexical `provide`.
    pub is_private_provide: bool,
    /// True iff Blaze context-local handler exclusion is proved (outer contexts cannot intercept).
    pub outer_context_cannot_intercept: bool,
    /// True iff the effect remains exposed in `M_high`'s public signature.
    pub retained_in_high: bool,
}

/// Unverified candidate Semantic Zoom edge.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ZoomEdge {
    pub name: String,
    pub source_layer: String,
    pub target_layer: String,
    pub proven_badge: LivenessBadge,
    pub claimed_badge: LivenessBadge,
    pub gluing_invariant: String,
    pub event_b_witnesses: Vec<String>,
    pub mode_boundaries: Vec<ModeBoundary>,
    pub effect_boundaries: Vec<EffectBoundary>,
    /// True iff this edge refines sequential O(1)/bounded steps without yielding (`ts_lifts_under_live`).
    pub sequential_bounded_steps: bool,
}

/// A verified Semantic Zoom edge (constructible ONLY via [`verify_zoom_edge`]).
///
/// Intentionally omits `serde::Deserialize` so untrusted JSON cannot forge a verified edge:
/// ```compile_fail
/// fn assert_deserializable<'de, T: serde::Deserialize<'de>>() {}
/// assert_deserializable::<qme_core::zoom::VerifiedZoomEdge>();
/// ```
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct VerifiedZoomEdge {
    edge: ZoomEdge,
}

impl VerifiedZoomEdge {
    pub fn edge(&self) -> &ZoomEdge {
        &self.edge
    }

    pub fn badge(&self) -> LivenessBadge {
        self.edge.claimed_badge
    }
}

/// A verified vertical Semantic Zoom chain (`L0 <= ... <= Ln`).
///
/// Intentionally omits `serde::Deserialize` so untrusted JSON cannot forge a `LIVE` chain:
/// ```compile_fail
/// fn assert_deserializable<'de, T: serde::Deserialize<'de>>() {}
/// assert_deserializable::<qme_core::zoom::VerifiedZoomChain>();
/// ```
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct VerifiedZoomChain {
    edges: Vec<VerifiedZoomEdge>,
    composite_badge: LivenessBadge,
    used_ts_lift_under_live: bool,
}

impl VerifiedZoomChain {
    pub fn edges(&self) -> &[VerifiedZoomEdge] {
        &self.edges
    }

    pub fn composite_badge(&self) -> LivenessBadge {
        self.composite_badge
    }

    pub fn used_ts_lift_under_live(&self) -> bool {
        self.used_ts_lift_under_live
    }
}

/// Semantic Zoom verification errors.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum ZoomError {
    #[error("Z-No-Launder violation on edge `{edge}`: claimed badge `{claimed}` exceeds proven badge `{proven}`")]
    DivergenceLaundering {
        edge: String,
        proven: LivenessBadge,
        claimed: LivenessBadge,
    },
    #[error("Z-Glue violation on edge `{edge}`: Event-B gluing invariant is empty")]
    MissingGluingInvariant { edge: String },
    #[error("Z-Witness violation on edge `{edge}`: at least one non-empty Event-B `witness` term is required")]
    MissingEventBWitness { edge: String },
    #[error("Z-Once-Preservation violation on edge `{edge}`: `once` handle `{handle}` cannot be collapsed or weakened to `many` without proved lexical discharge")]
    AsymmetricOnceCollapseViolation { edge: String, handle: String },
    #[error("Z-CtxLocal violation on edge `{edge}`: collapsing private effect `{effect}` requires proved Blaze context-local handler exclusion")]
    ContextLocalExclusionMissing { edge: String, effect: String },
    #[error("Z-ExtEff violation on edge `{edge}`: unhandled external modal effect `[{effect}]` cannot be silently dropped")]
    ExternalEffectSilentlyDropped { edge: String, effect: String },
    #[error("zoom chain must contain at least one refinement edge")]
    EmptyChain,
    #[error("discontinuous zoom chain: `{prev_target}` does not connect to `{next_source}`")]
    DiscontinuousChain {
        prev_target: String,
        next_source: String,
    },
    #[error("Z-No-Launder violation on composite chain: claimed `{claimed}` exceeds effective composed badge `{effective}`")]
    ChainBadgeLaundering {
        effective: LivenessBadge,
        claimed: LivenessBadge,
    },
}

/// Verifies a single Semantic Zoom edge against all contract invariants.
pub fn verify_zoom_edge(edge: ZoomEdge) -> Result<VerifiedZoomEdge, ZoomError> {
    if edge.claimed_badge > edge.proven_badge {
        return Err(ZoomError::DivergenceLaundering {
            edge: edge.name,
            proven: edge.proven_badge,
            claimed: edge.claimed_badge,
        });
    }
    if edge.gluing_invariant.trim().is_empty() {
        return Err(ZoomError::MissingGluingInvariant { edge: edge.name });
    }
    if edge.event_b_witnesses.is_empty()
        || edge.event_b_witnesses.iter().any(|w| w.trim().is_empty())
    {
        return Err(ZoomError::MissingEventBWitness { edge: edge.name });
    }

    // Asymmetric Mode Collapse Law: `unique` collapses freely; `once` must remain `once`
    // unless `lexical_discharge_proved == true`.
    for mb in &edge.mode_boundaries {
        if mb.low_mode.linearity == Linearity::Once {
            let preserved_as_once = mb
                .high_mode
                .is_some_and(|hm| hm.linearity == Linearity::Once);
            if !preserved_as_once && !mb.lexical_discharge_proved {
                return Err(ZoomError::AsymmetricOnceCollapseViolation {
                    edge: edge.name,
                    handle: mb.name.clone(),
                });
            }
        }
    }

    // Lexical Effect Collapse & Context-Local Handler Exclusion.
    for eb in &edge.effect_boundaries {
        if !eb.retained_in_high {
            if !eb.is_private_provide {
                return Err(ZoomError::ExternalEffectSilentlyDropped {
                    edge: edge.name,
                    effect: eb.name.clone(),
                });
            }
            if !eb.outer_context_cannot_intercept {
                return Err(ZoomError::ContextLocalExclusionMissing {
                    edge: edge.name,
                    effect: eb.name.clone(),
                });
            }
        }
    }

    Ok(VerifiedZoomEdge { edge })
}

/// Verifies a full vertical Semantic Zoom chain (`L0 <= L1 <= ... <= Ln`).
///
/// Enforces:
/// 1. Every individual edge passes [`verify_zoom_edge`].
/// 2. Adjacent edges connect (`edges[i].target_layer == edges[i+1].source_layer`).
/// 3. Badge meet law (`TI < TS < LIVE`) with optional `ts_lifts_under_live` ONLY when
///    zero `TI` edges exist and every `TS` edge is proved sequential-bounded alongside a `LIVE` edge.
pub fn verify_zoom_chain(
    edges: Vec<ZoomEdge>,
    claimed_composite: LivenessBadge,
    allow_ts_lift_under_live: bool,
) -> Result<VerifiedZoomChain, ZoomError> {
    if edges.is_empty() {
        return Err(ZoomError::EmptyChain);
    }

    let mut verified = Vec::with_capacity(edges.len());
    for edge in edges {
        verified.push(verify_zoom_edge(edge)?);
    }

    for pair in verified.windows(2) {
        let prev = pair[0].edge();
        let next = pair[1].edge();
        if prev.target_layer != next.source_layer {
            return Err(ZoomError::DiscontinuousChain {
                prev_target: prev.target_layer.clone(),
                next_source: next.source_layer.clone(),
            });
        }
    }

    let raw_meet = verified
        .iter()
        .fold(LivenessBadge::Live, |acc, e| compose_badges(acc, e.badge()));

    let any_ti = verified.iter().any(|e| e.badge() == LivenessBadge::Ti);
    let first_live_idx = verified
        .iter()
        .position(|e| e.badge() == LivenessBadge::Live);
    let all_ts_in_lower_prefix = match first_live_idx {
        Some(live_pos) => verified
            .iter()
            .enumerate()
            .filter(|(_, e)| e.badge() == LivenessBadge::Ts)
            .all(|(idx, _)| idx < live_pos),
        None => false,
    };
    let all_ts_bounded_and_effect_preserving = verified
        .iter()
        .filter(|e| e.badge() == LivenessBadge::Ts)
        .all(|e| {
            e.edge().sequential_bounded_steps
                && e.edge().effect_boundaries.iter().all(|eb| eb.retained_in_high)
        });

    let (effective, used_lift) = if allow_ts_lift_under_live
        && !any_ti
        && first_live_idx.is_some()
        && raw_meet == LivenessBadge::Ts
        && all_ts_in_lower_prefix
        && all_ts_bounded_and_effect_preserving
    {
        (LivenessBadge::Live, true)
    } else {
        (raw_meet, false)
    };

    if claimed_composite > effective {
        return Err(ZoomError::ChainBadgeLaundering {
            effective,
            claimed: claimed_composite,
        });
    }

    Ok(VerifiedZoomChain {
        edges: verified,
        composite_badge: claimed_composite,
        used_ts_lift_under_live: used_lift,
    })
}

/// Canonical M3 4-layer cooperative colorless-async bounded channel zoom chain (`specs/semantic_zoom_contract.md` §8).
pub fn canonical_m3_channel_zoom_edges() -> Vec<ZoomEdge> {
    let unique_ring = Mode::new(Uniqueness::Unique, Linearity::Many, Locality::Global);
    let once_sender = Mode::linear_handle();
    let once_receiver = Mode::linear_handle();

    vec![
        ZoomEdge {
            name: "E01: Perceus Reuse -> Safe Mode Ring".to_string(),
            source_layer: "L0".to_string(),
            target_layer: "L1".to_string(),
            proven_badge: LivenessBadge::Ts,
            claimed_badge: LivenessBadge::Ts,
            gluing_invariant: "ring_l0.head == ring_l1.head && ring_l0.len == ring_l1.len && cap > 0".to_string(),
            event_b_witnesses: vec![
                "witness slot_idx := (head + len) % cap".to_string(),
                "witness reuse_ptr := ring_l0.buf_ptr".to_string(),
            ],
            mode_boundaries: vec![
                ModeBoundary {
                    name: "ring_buf".to_string(),
                    low_mode: unique_ring,
                    high_mode: Some(unique_ring),
                    lexical_discharge_proved: false,
                },
                ModeBoundary {
                    name: "Sender<T>".to_string(),
                    low_mode: once_sender,
                    high_mode: Some(once_sender),
                    lexical_discharge_proved: false,
                },
                ModeBoundary {
                    name: "Receiver<T>".to_string(),
                    low_mode: once_receiver,
                    high_mode: Some(once_receiver),
                    lexical_discharge_proved: false,
                },
            ],
            effect_boundaries: vec![],
            sequential_bounded_steps: true,
        },
        ZoomEdge {
            name: "E12: Safe Mode Ring -> ITree Protocol".to_string(),
            source_layer: "L1".to_string(),
            target_layer: "L2".to_string(),
            proven_badge: LivenessBadge::Live,
            claimed_badge: LivenessBadge::Live,
            gluing_invariant: "to_seq(ring_l1.arr, ring_l1.head, ring_l1.len) == itree_l2.buf && buf.len() <= cap".to_string(),
            event_b_witnesses: vec![
                "witness buf_seq := slice_ring(arr, head, len)".to_string(),
            ],
            mode_boundaries: vec![
                // Asymmetric Mode Collapse: `unique` ring buffer collapses freely to pure Seq<T>
                ModeBoundary {
                    name: "ring_buf".to_string(),
                    low_mode: unique_ring,
                    high_mode: None,
                    lexical_discharge_proved: false,
                },
                // `once` handles remain preserved in L2 interface
                ModeBoundary {
                    name: "Sender<T>".to_string(),
                    low_mode: once_sender,
                    high_mode: Some(once_sender),
                    lexical_discharge_proved: false,
                },
                ModeBoundary {
                    name: "Receiver<T>".to_string(),
                    low_mode: once_receiver,
                    high_mode: Some(once_receiver),
                    lexical_discharge_proved: false,
                },
            ],
            effect_boundaries: vec![EffectBoundary {
                name: "Yield".to_string(),
                is_private_provide: true,
                outer_context_cannot_intercept: true,
                retained_in_high: true,
            }],
            sequential_bounded_steps: false,
        },
        ZoomEdge {
            name: "E23: ITree Protocol -> Pure L3 FIFO Spec".to_string(),
            source_layer: "L2".to_string(),
            target_layer: "L3".to_string(),
            proven_badge: LivenessBadge::Live,
            claimed_badge: LivenessBadge::Live,
            gluing_invariant: "itree_l2.buf == spec_l3.buf && itree_l2.closed == spec_l3.closed && fair_log_fulfilled".to_string(),
            event_b_witnesses: vec![
                "witness ghost_log := lion_accept_fulfill_trace(sched)".to_string(),
            ],
            mode_boundaries: vec![
                ModeBoundary {
                    name: "Sender<T>".to_string(),
                    low_mode: once_sender,
                    high_mode: Some(once_sender),
                    lexical_discharge_proved: false,
                },
                ModeBoundary {
                    name: "Receiver<T>".to_string(),
                    low_mode: once_receiver,
                    high_mode: Some(once_receiver),
                    lexical_discharge_proved: false,
                },
            ],
            effect_boundaries: vec![EffectBoundary {
                name: "Yield".to_string(),
                is_private_provide: true,
                outer_context_cannot_intercept: true,
                retained_in_high: false,
            }],
            sequential_bounded_steps: false,
        },
    ]
}

/// Status label for an explicit `zoom` edge or chain that passed `qme check`.
///
/// The checker validates the contract's *structure*: layers resolve, `invariant`/`witness`
/// terms are pure `Prop_0` over real bindings, badges compose without laundering, `once`
/// handles are lexically discharged, and collapsed handlers are context-local. It does NOT
/// prove that the source refines the target; that proof lives in `proofs/SemanticZoom/` and is
/// not derived from the `.qme` source. The label therefore must not say `VERIFIED`.
pub const ZOOM_CONTRACT_STATUS: &str = "CONTRACT-CHECKED";

/// One-line caveat shown next to [`ZOOM_CONTRACT_STATUS`].
pub const ZOOM_CONTRACT_CAVEAT: &str =
    "structure checked; refinement proof is not machine-linked to this source";

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn badge_meet_law_matches_spec_table() {
        use LivenessBadge::{Live, Ti, Ts};
        assert_eq!(compose_badges(Ti, Live), Ti);
        assert_eq!(compose_badges(Live, Ti), Ti);
        assert_eq!(compose_badges(Ts, Live), Ts);
        assert_eq!(compose_badges(Live, Ts), Ts);
        assert_eq!(compose_badges(Live, Live), Live);
        assert_eq!(compose_badges(Ts, Ts), Ts);
        assert_eq!(compose_badges(Ti, Ti), Ti);
    }

    #[test]
    fn canonical_m3_channel_chain_verifies_with_live_via_ts_lift() {
        let edges = canonical_m3_channel_zoom_edges();
        // Without lift, raw meet is TS
        assert!(verify_zoom_chain(edges.clone(), LivenessBadge::Ts, false).is_ok());
        assert!(matches!(
            verify_zoom_chain(edges.clone(), LivenessBadge::Live, false),
            Err(ZoomError::ChainBadgeLaundering { .. })
        ));
        // With verified sequential-bounded `ts_lifts_under_live`, composite earns LIVE
        let chain = verify_zoom_chain(edges, LivenessBadge::Live, true)
            .expect("canonical L0..L3 channel should earn LIVE");
        assert_eq!(chain.composite_badge(), LivenessBadge::Live);
        assert!(chain.used_ts_lift_under_live());
    }

    #[test]
    fn rejects_ti_under_live_divergence_laundering_even_with_lift_enabled() {
        let mut edges = canonical_m3_channel_zoom_edges();
        edges[0].proven_badge = LivenessBadge::Ti;
        edges[0].claimed_badge = LivenessBadge::Ti;
        // TI can NEVER lift to LIVE or TS
        assert!(matches!(
            verify_zoom_chain(edges.clone(), LivenessBadge::Live, true),
            Err(ZoomError::ChainBadgeLaundering {
                effective: LivenessBadge::Ti,
                claimed: LivenessBadge::Live
            })
        ));
        assert!(matches!(
            verify_zoom_chain(edges, LivenessBadge::Ts, true),
            Err(ZoomError::ChainBadgeLaundering {
                effective: LivenessBadge::Ti,
                claimed: LivenessBadge::Ts
            })
        ));
    }

    #[test]
    fn rejects_asymmetric_once_collapse_without_lexical_discharge() {
        let mut edges = canonical_m3_channel_zoom_edges();
        edges[1].mode_boundaries[1].high_mode = None;
        edges[1].mode_boundaries[1].lexical_discharge_proved = false;
        assert!(matches!(
            verify_zoom_edge(edges[1].clone()),
            Err(ZoomError::AsymmetricOnceCollapseViolation { .. })
        ));

        // Succeeds when lexical discharge is proved
        edges[1].mode_boundaries[1].lexical_discharge_proved = true;
        assert!(verify_zoom_edge(edges[1].clone()).is_ok());
    }

    #[test]
    fn rejects_non_context_local_or_external_effect_collapse() {
        let mut edges = canonical_m3_channel_zoom_edges();
        edges[2].effect_boundaries[0].outer_context_cannot_intercept = false;
        assert!(matches!(
            verify_zoom_edge(edges[2].clone()),
            Err(ZoomError::ContextLocalExclusionMissing { .. })
        ));

        edges[2].effect_boundaries[0].is_private_provide = false;
        edges[2].effect_boundaries[0].outer_context_cannot_intercept = true;
        assert!(matches!(
            verify_zoom_edge(edges[2].clone()),
            Err(ZoomError::ExternalEffectSilentlyDropped { .. })
        ));
    }

    #[test]
    fn rejects_ts_lift_when_ts_edge_is_above_live_or_collapses_effect() {
        // Case 1: L0 <=[LIVE] L1 <=[TS] L2 (TS edge sits ABOVE LIVE edge -> must NOT lift!)
        let mut upper_ts = canonical_m3_channel_zoom_edges();
        upper_ts[0].proven_badge = LivenessBadge::Live;
        upper_ts[0].claimed_badge = LivenessBadge::Live;
        upper_ts[1].proven_badge = LivenessBadge::Ts;
        upper_ts[1].claimed_badge = LivenessBadge::Ts;
        upper_ts[1].sequential_bounded_steps = true;
        assert!(matches!(
            verify_zoom_chain(upper_ts, LivenessBadge::Live, true),
            Err(ZoomError::ChainBadgeLaundering {
                effective: LivenessBadge::Ts,
                claimed: LivenessBadge::Live
            })
        ));

        // Case 2: Lower prefix TS edge collapses a private effect -> must NOT lift!
        let mut hidden_eff_ts = canonical_m3_channel_zoom_edges();
        hidden_eff_ts[0].effect_boundaries.push(EffectBoundary {
            name: "Yield".to_string(),
            is_private_provide: true,
            outer_context_cannot_intercept: true,
            retained_in_high: false,
        });
        assert!(matches!(
            verify_zoom_chain(hidden_eff_ts, LivenessBadge::Live, true),
            Err(ZoomError::ChainBadgeLaundering {
                effective: LivenessBadge::Ts,
                claimed: LivenessBadge::Live
            })
        ));
    }
}
