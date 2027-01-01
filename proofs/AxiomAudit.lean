import CoreQME

/-!
# Core-QME Gate 2 Audit Script

Runnable via `lake env lean AxiomAudit.lean` (from `proofs/` CWD).
Prints the exact dependency closure for every headline metatheory theorem so Gate 2
verifies every theorem depends strictly on a subset of `{propext, Quot.sound, Classical.choice}`.
-/

-- QTT 5-point semiring & 0 non-promotability
#print axioms CoreQME.QTT.Grade.qtt_semiring_laws
#print axioms CoreQME.QTT.Grade.subUsage_iff_interval_subset
#print axioms CoreQME.QTT.Grade.add_sound_interval
#print axioms CoreQME.QTT.Grade.mul_sound_interval
#print axioms CoreQME.QTT.Grade.qtt_zero_non_promotable
#print axioms CoreQME.QTT.Grade.drop_only_when_zero_allowed

-- OxCaml 3-axis mode lattice & closure capture soundness
#print axioms CoreQME.Modes.mode_lattice_and_capture_soundness
#print axioms CoreQME.Modes.many_closure_capture_sound
#print axioms CoreQME.Modes.many_closure_rejects_non_omega_runtime
#print axioms CoreQME.Modes.global_closure_rejects_local
#print axioms CoreQME.Modes.capture_monotone_in_closure_mode

-- Monoidal effect rows & Control-Flow Linearity (F°_eff)
#print axioms CoreQME.Effects.cfl_no_multishot_linear_or_unique
#print axioms CoreQME.Effects.cfl_abortive_once_discharged
#print axioms CoreQME.Effects.cfl_defer_rejects_non_linear_cleanup
#print axioms CoreQME.Effects.cfl_linear_oneshot_permits_all

-- CBPV Fire Triangle consistency & Obs_0 isolation / erasure
#print axioms CoreQME.CBPV.obs0_proof_isolation
#print axioms CoreQME.CBPV.effectful_thunk_rejected_in_prop0
#print axioms CoreQME.CBPV.fire_triangle_consistency
#print axioms CoreQME.CBPV.fire_triangle_no_bot
#print axioms CoreQME.CBPV.eraseGrade0_removes_all
#print axioms CoreQME.CBPV.obs0_runtime_erasure_commutes

-- Verified Semantic Zoom contract & WET
#print axioms CoreQME.Zoom.no_divergence_laundering
#print axioms CoreQME.Zoom.ts_lifts_under_live
#print axioms CoreQME.Zoom.upper_ts_cannot_lift_under_live
#print axioms CoreQME.Zoom.effect_hiding_ts_cannot_lift
#print axioms CoreQME.Zoom.asymmetric_mode_collapse_unique_allowed
#print axioms CoreQME.Zoom.asymmetric_mode_collapse_once_preserved
#print axioms CoreQME.Zoom.context_local_effect_collapse_sound
#print axioms CoreQME.Zoom.refines_trans
#print axioms CoreQME.Zoom.ti_allows_divergence_but_ts_rejects
#print axioms CoreQME.Zoom.wrapper_elimination_theorem

-- Core CBPV calculus Progress, Preservation, Type Safety & Obs_0 Erasure Equivalence
#print axioms CoreQME.Metatheory.progress
#print axioms CoreQME.Metatheory.preservation
#print axioms CoreQME.Metatheory.type_safety
#print axioms CoreQME.Metatheory.obs0_erasure_equivalence

-- Dependent subtyping (§5.4)
#print axioms CoreQME.Subtyping.subtyping_sound
#print axioms CoreQME.Subtyping.subtyping_refl
#print axioms CoreQME.Subtyping.subtyping_trans
#print axioms CoreQME.Subtyping.covariant_parameter_unsound

-- M3 Bounded Channel L0 -> L3 Ring-Buffer Gluing Refinement
#print axioms SemanticZoom.ChannelL0L3.ring_l0_empty_wf
#print axioms SemanticZoom.ChannelL0L3.ring_l0_capacity_bound
#print axioms SemanticZoom.ChannelL0L3.ring_l0_glue_wf
#print axioms SemanticZoom.ChannelL0L3.ring_l0_send_wf
#print axioms SemanticZoom.ChannelL0L3.ring_l0_send_refines_l3
#print axioms SemanticZoom.ChannelL0L3.ring_l0_send_res_refines_l3
#print axioms SemanticZoom.ChannelL0L3.ring_l0_recv_wf
#print axioms SemanticZoom.ChannelL0L3.ring_l0_recv_refines_l3
#print axioms SemanticZoom.ChannelL0L3.ring_l0_close_tx_refines_l3
#print axioms SemanticZoom.ChannelL0L3.ring_l0_close_rx_drains_exact

-- M3 Cooperative Fair-Scheduler Liveness (`LIVE`) & 4-Layer L0..L3 WET Verification
#print axioms SemanticZoom.FairLiveness.schedStep_wf
#print axioms SemanticZoom.FairLiveness.runSched_wf
#print axioms SemanticZoom.FairLiveness.fair_send_eventually_completes
#print axioms SemanticZoom.FairLiveness.fair_recv_eventually_completes
#print axioms SemanticZoom.FairLiveness.m3_channel_l0_to_l3_live_verified

-- M3 Real QTT Context-Splitting Preservation & Non-Vacuity Bounds
#print axioms SemanticZoom.QttSplitting.qtt_weakening_zero_at
#print axioms SemanticZoom.QttSplitting.qtt_weakening_zero
#print axioms SemanticZoom.QttSplitting.qtt_substitution_at
#print axioms SemanticZoom.QttSplitting.qtt_substitution_preserves_grades
#print axioms SemanticZoom.QttSplitting.qtt_no_grade_zero_use
#print axioms SemanticZoom.QttSplitting.qtt_no_linear_drop
#print axioms SemanticZoom.QttSplitting.qtt_no_linear_duplication

-- M4 Wave 2 Track C: Explicit `tail_eq` & Genuinely Distinct 4-Layer Refinement (`L0..L3`)
#print axioms SemanticZoom.ChannelL0L3.ring_l0_tail_eq
#print axioms SemanticZoom.ChannelL0L3.ring_l0_send_preserves_tail_eq
#print axioms SemanticZoom.ChannelL0L3.ring_l0_recv_preserves_tail_eq
#print axioms SemanticZoom.ChannelL0L3.ring_l0_close_tx_preserves_tail_eq
#print axioms SemanticZoom.ChannelL0L3.ring_l0_close_rx_preserves_tail_eq
#print axioms SemanticZoom.FairLiveness.refines_L0_L1
#print axioms SemanticZoom.FairLiveness.refines_L0_L1_live_lift
#print axioms SemanticZoom.FairLiveness.refines_L1_L2
#print axioms SemanticZoom.FairLiveness.refines_L2_L3
#print axioms SemanticZoom.FairLiveness.modal_l2_abort_discharges_all_once
#print axioms SemanticZoom.FairLiveness.glueL0ToL1_collapses_unique_layout
#print axioms SemanticZoom.FairLiveness.glueL2ToL3_collapses_internal_yield
#print axioms SemanticZoom.FairLiveness.certified_edge_valid
#print axioms SemanticZoom.FairLiveness.channel_four_layer_wet_refinement
