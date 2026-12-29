/-!
# Core-QME Stage B Frozen Metatheory Challenge Statements (35 Theorems)

Status: FROZEN — Stage B (Locked by `specs/SHA256SUMS` alongside `benchmarks/frozen/challenge.ndjson`)
Lean Toolchain: `leanprover/lean4:v4.37.0`
Authoritative binary comparator target: `benchmarks/frozen/challenge.ndjson` (verified by `con-ron --compare`).

Every theorem below is checked verbatim against `proofs/CoreQME` via `con-ron --compare`
during Gate 2. Do NOT modify without an approved `/plan` artifact.
-/

import CoreQME

#check @CoreQME.QTT.Grade.qtt_semiring_laws
#check @CoreQME.QTT.Grade.subUsage_iff_interval_subset
#check @CoreQME.QTT.Grade.add_sound_interval
#check @CoreQME.QTT.Grade.mul_sound_interval
#check @CoreQME.QTT.Grade.qtt_zero_non_promotable
#check @CoreQME.QTT.Grade.drop_only_when_zero_allowed
#check @CoreQME.Modes.mode_lattice_and_capture_soundness
#check @CoreQME.Modes.many_closure_capture_sound
#check @CoreQME.Modes.many_closure_rejects_non_omega_runtime
#check @CoreQME.Modes.global_closure_rejects_local
#check @CoreQME.Modes.capture_monotone_in_closure_mode
#check @CoreQME.Effects.cfl_no_multishot_linear_or_unique
#check @CoreQME.Effects.cfl_abortive_once_discharged
#check @CoreQME.Effects.cfl_defer_rejects_non_linear_cleanup
#check @CoreQME.Effects.cfl_linear_oneshot_permits_all
#check @CoreQME.CBPV.obs0_proof_isolation
#check @CoreQME.CBPV.effectful_thunk_rejected_in_prop0
#check @CoreQME.CBPV.fire_triangle_consistency
#check @CoreQME.CBPV.fire_triangle_no_bot
#check @CoreQME.CBPV.eraseGrade0_removes_all
#check @CoreQME.CBPV.obs0_runtime_erasure_commutes
#check @CoreQME.Zoom.no_divergence_laundering
#check @CoreQME.Zoom.ts_lifts_under_live
#check @CoreQME.Zoom.upper_ts_cannot_lift_under_live
#check @CoreQME.Zoom.effect_hiding_ts_cannot_lift
#check @CoreQME.Zoom.asymmetric_mode_collapse_unique_allowed
#check @CoreQME.Zoom.asymmetric_mode_collapse_once_preserved
#check @CoreQME.Zoom.context_local_effect_collapse_sound
#check @CoreQME.Zoom.refines_trans
#check @CoreQME.Zoom.ti_allows_divergence_but_ts_rejects
#check @CoreQME.Zoom.wrapper_elimination_theorem
#check @CoreQME.Metatheory.progress
#check @CoreQME.Metatheory.preservation
#check @CoreQME.Metatheory.type_safety
#check @CoreQME.Metatheory.obs0_erasure_equivalence
