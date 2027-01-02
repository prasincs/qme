import CoreQME.QTT
import CoreQME.Modes
import CoreQME.Effects
import CoreQME.CBPV
import CoreQME.Zoom
import CoreQME.Metatheory
import CoreQME.Subtyping
import SemanticZoom.ChannelL0L3
import SemanticZoom.FairLiveness
import SemanticZoom.QttSplitting

/-!
# Core-QME Mechanized Metatheory Root Module

Aggregates all M1 & M3 mechanized Core-QME calculus and Semantic Zoom soundness proofs:
- `CoreQME.QTT`: 5-point semiring `{0, 1, Aff, Rel, omega}`, interval soundness, `0` non-promotability
- `CoreQME.Modes`: 3-axis OxCaml mode lattice, weakening, `ADR-013` closure capture soundness
- `CoreQME.Effects`: Monoidal effect rows & `F°_eff` Control-Flow Linearity (`Multishot` & `AbortiveOneShot` + `defer`)
- `CoreQME.CBPV`: Universe stratification `Exec ≤ Prop_0 < Obs_0`, Fire Triangle consistency, Grade-0 erasure
- `CoreQME.Zoom`: Liveness badge meet lattice (`TI < TS < LIVE`), strict lower-prefix `ts_lifts_under_live`,
  Asymmetric Mode Collapse, context-local handler exclusion, behavioral transitivity & WET
- `CoreQME.Metatheory`: De Bruijn CBPV small-step semantics, Progress, Preservation, Type Safety,
  and bidirectional `Obs_0` Erasure Equivalence
- `CoreQME.Subtyping`: Dependent subtyping `Γ; Φ ⊢ A <: B` is sound, reflexive and transitive (`ADR-042`)
- `SemanticZoom.ChannelL0L3`: Concrete ring-buffer `L0` to functional `Seq` `L3` refinement & exact FIFO drain
- `SemanticZoom.FairLiveness`: Cooperative 2-fiber fair-scheduler `LIVE` progress & 4-layer `L0..L3` WET chain
- `SemanticZoom.QttSplitting`: Genuine QTT context-splitting weakening, scaled substitution, & linearity bounds
-/
