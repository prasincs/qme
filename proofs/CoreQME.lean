import CoreQME.QTT
import CoreQME.Modes
import CoreQME.Effects
import CoreQME.CBPV
import CoreQME.Zoom
import CoreQME.Metatheory

/-!
# Core-QME Mechanized Metatheory Root Module

Aggregates all M1 mechanized Core-QME calculus and Semantic Zoom soundness proofs:
- `CoreQME.QTT`: 5-point semiring `{0, 1, Aff, Rel, omega}`, interval soundness, `0` non-promotability
- `CoreQME.Modes`: 3-axis OxCaml mode lattice, weakening, `ADR-013` closure capture soundness
- `CoreQME.Effects`: Monoidal effect rows & `F°_eff` Control-Flow Linearity (`Multishot` & `AbortiveOneShot` + `defer`)
- `CoreQME.CBPV`: Universe stratification `Exec ≤ Prop_0 < Obs_0`, Fire Triangle consistency, Grade-0 erasure
- `CoreQME.Zoom`: Liveness badge meet lattice (`TI < TS < LIVE`), strict lower-prefix `ts_lifts_under_live`,
  Asymmetric Mode Collapse, context-local handler exclusion, behavioral transitivity & WET
- `CoreQME.Metatheory`: De Bruijn CBPV small-step semantics, Progress, Preservation, Type Safety,
  and bidirectional `Obs_0` Erasure Equivalence
-/
