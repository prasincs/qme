import CoreQME.Modes

/-!
# Core-QME Verified Semantic Zoom Contract (`L0 ≤ L1 ≤ L2 ≤ L3`)

Formalizes `specs/semantic_zoom_contract.md` (`ADR-009`, `ADR-013` Gap 5):
- Liveness badge meet lattice (`TI < TS < LIVE`) and `no_divergence_laundering`.
- Strict lower-prefix `ts_lifts_under_live` soundness (and counter-proofs rejecting
  `TS` edges above `LIVE` or `TS` edges hiding effects).
- Asymmetric Mode Collapse (`unique` collapses freely; `once` preserved unless
  lexically discharged across normal & abortive paths).
- Context-local lexical effect collapse soundness (`Z-CtxLocal`, `Z-ExtEff`).
- Behavioral refinement transitivity (`Refines`) & Wrapper Elimination Theorem (WET).
-/

namespace CoreQME.Zoom

open CoreQME.Modes

/-! ### Liveness Badge Lattice (`TI < TS < LIVE`) -/

inductive LivenessBadge where
  | ti
  | ts
  | live
  deriving DecidableEq, Repr

namespace LivenessBadge

def le : LivenessBadge → LivenessBadge → Bool
  | .ti, _      => true
  | .ts, .ts    => true
  | .ts, .live  => true
  | .live, .live => true
  | _, _        => false

def meet : LivenessBadge → LivenessBadge → LivenessBadge
  | .ti, _      => .ti
  | _, .ti      => .ti
  | .ts, _      => .ts
  | _, .ts      => .ts
  | .live, .live => .live

theorem le_refl (b : LivenessBadge) : le b b = true := by
  cases b <;> rfl

theorem le_antisymm {a b : LivenessBadge} (h1 : le a b = true) (h2 : le b a = true) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [le] at h1 h2)

theorem le_trans {a b c : LivenessBadge} (h1 : le a b = true) (h2 : le b c = true) :
    le a c = true := by
  cases a <;> cases b <;> cases c <;> first | rfl | (simp [le] at h1 h2)

theorem meet_comm (a b : LivenessBadge) : meet a b = meet b a := by
  cases a <;> cases b <;> rfl

theorem meet_assoc (a b c : LivenessBadge) : meet (meet a b) c = meet a (meet b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem meet_idem (a : LivenessBadge) : meet a a = a := by
  cases a <;> rfl

theorem meet_live_left (a : LivenessBadge) : meet .live a = a := by
  cases a <;> rfl

theorem meet_live_right (a : LivenessBadge) : meet a .live = a := by
  cases a <;> rfl

theorem meet_ti_left (a : LivenessBadge) : meet .ti a = .ti := by
  cases a <;> rfl

theorem meet_ti_right (a : LivenessBadge) : meet a .ti = .ti := by
  cases a <;> rfl

theorem meet_le_left (a b : LivenessBadge) : le (meet a b) a = true := by
  cases a <;> cases b <;> rfl

theorem meet_le_right (a b : LivenessBadge) : le (meet a b) b = true := by
  cases a <;> cases b <;> rfl

theorem meet_glb {a b lower : LivenessBadge}
    (h1 : le lower a = true) (h2 : le lower b = true) :
    le lower (meet a b) = true := by
  cases a <;> cases b <;> cases lower <;> first | rfl | (simp [le] at h1 h2)

end LivenessBadge

/-! ### Asymmetric Mode Collapse & Context-Local Effect Collapse -/

structure ModeBoundary where
  lowMode                : Mode
  highMode               : Option Mode
  lexicalDischargeProved : Bool
  deriving DecidableEq, Repr

/-- Asymmetric Mode Collapse predicate (`specs/semantic_zoom_contract.md` §4):
    `unique` collapses freely to `none`; `once` MUST stay `once` in `highMode`
    unless `lexicalDischargeProved = true`. -/
def modeBoundaryValid (mb : ModeBoundary) : Bool :=
  if mb.lowMode.linearity == .once then
    let preserved :=
      match mb.highMode with
      | some hm => hm.linearity == .once
      | none    => false
    preserved || mb.lexicalDischargeProved
  else
    true

/-- `unique` (with `many` linearity) collapses freely into a pure abstract value (`highMode = none`). -/
theorem asymmetric_mode_collapse_unique_allowed (loc : Locality) (discharged : Bool) :
    modeBoundaryValid ⟨⟨.unique, .many, loc⟩, none, discharged⟩ = true := rfl

/-- `once` MUST be preserved as `once` in `highMode` unless lexical discharge is proved. -/
theorem asymmetric_mode_collapse_once_preserved {mb : ModeBoundary}
    (hValid : modeBoundaryValid mb = true)
    (hOnce : mb.lowMode.linearity = .once) :
    (∃ hm, mb.highMode = some hm ∧ hm.linearity = .once) ∨ mb.lexicalDischargeProved = true := by
  unfold modeBoundaryValid at hValid
  simp [hOnce] at hValid
  cases hHigh : mb.highMode with
  | none =>
    simp [hHigh] at hValid
    exact Or.inr hValid
  | some hm =>
    simp [hHigh] at hValid
    cases hValid with
    | inl hLin => exact Or.inl ⟨hm, rfl, hLin⟩
    | inr hDis => exact Or.inr hDis

structure EffectBoundary where
  isPrivateProvide           : Bool
  outerContextCannotIntercept : Bool
  retainedInHigh             : Bool
  deriving DecidableEq, Repr

/-- Lexical effect collapse predicate (`Z-CtxLocal` & `Z-ExtEff`, §5.1):
    an effect removed from `M_high` MUST be a private `provide` capability with
    proved Blaze context-local handler exclusion. -/
def effectBoundaryValid (eb : EffectBoundary) : Bool :=
  if eb.retainedInHigh then
    true
  else
    eb.isPrivateProvide && eb.outerContextCannotIntercept

/-- Soundness of context-local effect collapse: hiding an effect requires BOTH
    lexical privacy (`isPrivateProvide = true`) AND context-local handler exclusion. -/
theorem context_local_effect_collapse_sound {eb : EffectBoundary}
    (hValid : effectBoundaryValid eb = true)
    (hCollapsed : eb.retainedInHigh = false) :
    eb.isPrivateProvide = true ∧ eb.outerContextCannotIntercept = true := by
  unfold effectBoundaryValid at hValid
  simp [hCollapsed] at hValid
  exact hValid

/-! ### Chain Composition & Strict Lower-Prefix `ts_lifts_under_live` (`ADR-013` Gap 5) -/

structure ZoomEdge where
  provenBadge            : LivenessBadge
  claimedBadge           : LivenessBadge
  modeBoundaries         : List ModeBoundary
  effectBoundaries       : List EffectBoundary
  sequentialBoundedSteps : Bool
  deriving DecidableEq, Repr

def edgeAllEffectsRetained (e : ZoomEdge) : Bool :=
  e.effectBoundaries.all (fun eb => eb.retainedInHigh)

def edgeValid (e : ZoomEdge) : Bool :=
  LivenessBadge.le e.claimedBadge e.provenBadge &&
  e.modeBoundaries.all modeBoundaryValid &&
  e.effectBoundaries.all effectBoundaryValid

def rawChainBadge : List ZoomEdge → LivenessBadge
  | []      => .live
  | e :: es => LivenessBadge.meet e.claimedBadge (rawChainBadge es)

/-- Strict lower-prefix `ts_lifts_under_live` predicate (`ADR-013` Gap 5):
    walks a chain `L0 ≤ ... ≤ Ln` and checks:
    1. Every `TS` edge sits strictly BEFORE the first `LIVE` edge (`seenLive = false`),
    2. Every `TS` edge has `sequentialBoundedSteps = true` AND hides zero effects,
    3. Zero `TI` edges occur anywhere, and
    4. At least one `LIVE` edge occurs (`seenLive = true` at end). -/
def tsLowerPrefixCheck (seenLive : Bool) : List ZoomEdge → Bool
  | [] => seenLive
  | e :: es =>
    match e.claimedBadge with
    | .ti => false
    | .ts =>
      if seenLive then
        false
      else
        e.sequentialBoundedSteps && edgeAllEffectsRetained e && tsLowerPrefixCheck false es
    | .live => tsLowerPrefixCheck true es

def tsLiftsUnderLiveEligible (edges : List ZoomEdge) : Bool :=
  (rawChainBadge edges == .ts) && tsLowerPrefixCheck false edges

def effectiveChainBadge (allowLift : Bool) (edges : List ZoomEdge) : LivenessBadge :=
  if allowLift && tsLiftsUnderLiveEligible edges then
    .live
  else
    rawChainBadge edges

private theorem rawChainBadge_eq_ti_of_mem {edges : List ZoomEdge} {e : ZoomEdge}
    (hMem : e ∈ edges) (hTi : e.claimedBadge = .ti) :
    rawChainBadge edges = .ti := by
  induction edges with
  | nil => cases hMem
  | cons hd tl ih =>
    simp only [rawChainBadge]
    cases hMem with
    | head =>
      rw [hTi]
      exact LivenessBadge.meet_ti_left _
    | tail _ hTail =>
      rw [ih hTail]
      exact LivenessBadge.meet_ti_right _

private theorem tsLowerPrefixCheck_false_of_ti (seen : Bool) {edges : List ZoomEdge} {e : ZoomEdge}
    (hMem : e ∈ edges) (hTi : e.claimedBadge = .ti) :
    tsLowerPrefixCheck seen edges = false := by
  induction edges generalizing seen with
  | nil => cases hMem
  | cons hd tl ih =>
    cases hMem with
    | head =>
      simp [tsLowerPrefixCheck, hTi]
    | tail _ hTail =>
      unfold tsLowerPrefixCheck
      cases hB : hd.claimedBadge with
      | ti => rfl
      | ts =>
        cases seen with
        | true => rfl
        | false => simp [ih false hTail]
      | live => exact ih true hTail

/-- Anti-Divergence-Laundering Law (`Z-No-Launder`):
    a chain containing ANY `TI` edge ALWAYS composes to `TI`, even with `ts_lifts_under_live`. -/
theorem no_divergence_laundering (allowLift : Bool) {edges : List ZoomEdge} {e : ZoomEdge}
    (hMem : e ∈ edges) (hTi : e.claimedBadge = .ti) :
    effectiveChainBadge allowLift edges = .ti := by
  have hRaw := rawChainBadge_eq_ti_of_mem hMem hTi
  have hCheck := tsLowerPrefixCheck_false_of_ti false hMem hTi
  simp [effectiveChainBadge, tsLiftsUnderLiveEligible, hRaw, hCheck]

private theorem tsLowerPrefixCheck_true_suffix {liveSuf : List ZoomEdge}
    (hAllLive : ∀ e ∈ liveSuf, e.claimedBadge = .live) :
    tsLowerPrefixCheck true liveSuf = true := by
  induction liveSuf with
  | nil => rfl
  | cons hd tl ih =>
    have hHd : hd.claimedBadge = .live := hAllLive hd (List.Mem.head tl)
    simp [tsLowerPrefixCheck, hHd]
    exact ih (fun e he => hAllLive e (List.Mem.tail hd he))

private theorem rawChainBadge_all_live {liveSuf : List ZoomEdge}
    (hAllLive : ∀ e ∈ liveSuf, e.claimedBadge = .live) :
    rawChainBadge liveSuf = .live := by
  induction liveSuf with
  | nil => rfl
  | cons hd tl ih =>
    have hHd : hd.claimedBadge = .live := hAllLive hd (List.Mem.head tl)
    simp [rawChainBadge, hHd, ih (fun e he => hAllLive e (List.Mem.tail hd he))]
    rfl

private theorem rawChainBadge_ts_prefix_live_suffix {tsPref liveSuf : List ZoomEdge}
    (hTsNonEmpty : tsPref ≠ [])
    (hAllTs : ∀ e ∈ tsPref, e.claimedBadge = .ts)
    (hAllLive : ∀ e ∈ liveSuf, e.claimedBadge = .live) :
    rawChainBadge (tsPref ++ liveSuf) = .ts := by
  induction tsPref with
  | nil => exact absurd rfl hTsNonEmpty
  | cons hd tl ih =>
    have hHd : hd.claimedBadge = .ts := hAllTs hd (List.Mem.head tl)
    cases tl with
    | nil =>
      simp [rawChainBadge, hHd, rawChainBadge_all_live hAllLive]
      rfl
    | cons hd2 tl2 =>
      have hRest := ih (by simp) (fun e he => hAllTs e (List.Mem.tail hd he))
      rw [List.cons_append, rawChainBadge, hHd, hRest]
      rfl

private theorem tsLowerPrefixCheck_split {tsPref liveSuf : List ZoomEdge}
    (hLiveNonEmpty : liveSuf ≠ [])
    (hAllTs : ∀ e ∈ tsPref,
      e.claimedBadge = .ts ∧ e.sequentialBoundedSteps = true ∧ edgeAllEffectsRetained e = true)
    (hAllLive : ∀ e ∈ liveSuf, e.claimedBadge = .live) :
    tsLowerPrefixCheck false (tsPref ++ liveSuf) = true := by
  induction tsPref with
  | nil =>
    cases liveSuf with
    | nil => exact absurd rfl hLiveNonEmpty
    | cons lhd ltl =>
      have hHd : lhd.claimedBadge = .live := hAllLive lhd (List.Mem.head ltl)
      simp [tsLowerPrefixCheck, hHd]
      exact tsLowerPrefixCheck_true_suffix (fun e he => hAllLive e (List.Mem.tail lhd he))
  | cons hd tl ih =>
    have ⟨hB, hSeq, hRet⟩ := hAllTs hd (List.Mem.head tl)
    simp [tsLowerPrefixCheck, hB, hSeq, hRet]
    exact ih (fun e he => hAllTs e (List.Mem.tail hd he))

/-- Strict Lower-Prefix `ts_lifts_under_live` Soundness (`ADR-013` Gap 5):
    when a non-empty lower prefix of bounded, effect-preserving `TS` edges precedes a
    non-empty upper suffix of `LIVE` edges, the composite chain validly earns `LIVE`. -/
theorem ts_lifts_under_live {tsPref liveSuf : List ZoomEdge}
    (hTsNonEmpty : tsPref ≠ [])
    (hLiveNonEmpty : liveSuf ≠ [])
    (hAllTs : ∀ e ∈ tsPref,
      e.claimedBadge = .ts ∧ e.sequentialBoundedSteps = true ∧ edgeAllEffectsRetained e = true)
    (hAllLive : ∀ e ∈ liveSuf, e.claimedBadge = .live) :
    effectiveChainBadge true (tsPref ++ liveSuf) = .live := by
  have hRaw := rawChainBadge_ts_prefix_live_suffix hTsNonEmpty
    (fun e he => (hAllTs e he).1) hAllLive
  have hChk := tsLowerPrefixCheck_split hLiveNonEmpty hAllTs hAllLive
  simp [effectiveChainBadge, tsLiftsUnderLiveEligible, hRaw, hChk]

private theorem tsLowerPrefixCheck_true_false_of_ts {xs : List ZoomEdge} {e : ZoomEdge}
    (hMem : e ∈ xs) (hTs : e.claimedBadge = .ts) :
    tsLowerPrefixCheck true xs = false := by
  induction xs with
  | nil => cases hMem
  | cons hd tl ih =>
    cases hMem with
    | head => simp [tsLowerPrefixCheck, hTs]
    | tail _ hTail =>
      unfold tsLowerPrefixCheck
      cases hd.claimedBadge with
      | ti => rfl
      | ts => rfl
      | live => exact ih hTail

private theorem tsLowerPrefixCheck_append_live_then_ts (pref mid suf : List ZoomEdge)
    (eLive eTs : ZoomEdge)
    (hLive : eLive.claimedBadge = .live) (hTs : eTs.claimedBadge = .ts) (seen : Bool) :
    tsLowerPrefixCheck seen (pref ++ eLive :: (mid ++ eTs :: suf)) = false := by
  induction pref generalizing seen with
  | nil =>
    rw [List.nil_append, tsLowerPrefixCheck, hLive]
    exact tsLowerPrefixCheck_true_false_of_ts
      (List.mem_append_right mid (List.Mem.head suf)) hTs
  | cons hd tl ih =>
    rw [List.cons_append]
    unfold tsLowerPrefixCheck
    cases hd.claimedBadge with
    | ti => rfl
    | ts =>
      cases seen with
      | true => rfl
      | false =>
        rw [ih false]
        simp
    | live => exact ih true

/-- An upper `TS` edge sitting ABOVE a `LIVE` edge can NEVER lift to `LIVE` (`ADR-013`). -/
theorem upper_ts_cannot_lift_under_live (pref mid suf : List ZoomEdge)
    (eLive eTs : ZoomEdge)
    (hLive : eLive.claimedBadge = .live) (hTs : eTs.claimedBadge = .ts) :
    tsLiftsUnderLiveEligible (pref ++ eLive :: (mid ++ eTs :: suf)) = false := by
  unfold tsLiftsUnderLiveEligible
  rw [tsLowerPrefixCheck_append_live_then_ts pref mid suf eLive eTs hLive hTs false]
  simp

private theorem tsLowerPrefixCheck_false_of_hidden_effect (seen : Bool)
    {edges : List ZoomEdge} {e : ZoomEdge}
    (hMem : e ∈ edges) (hTs : e.claimedBadge = .ts)
    (hHidden : edgeAllEffectsRetained e = false) :
    tsLowerPrefixCheck seen edges = false := by
  induction edges generalizing seen with
  | nil => cases hMem
  | cons hd tl ih =>
    cases hMem with
    | head =>
      unfold tsLowerPrefixCheck
      simp [hTs, hHidden]
    | tail _ hTail =>
      unfold tsLowerPrefixCheck
      cases hd.claimedBadge with
      | ti => rfl
      | ts =>
        cases seen with
        | true => rfl
        | false => simp [ih false hTail]
      | live => exact ih true hTail

/-- A `TS` edge that hides/collapses an effect can NEVER be lifted under `LIVE` (`ADR-013`). -/
theorem effect_hiding_ts_cannot_lift {edges : List ZoomEdge} {e : ZoomEdge}
    (hMem : e ∈ edges) (hTs : e.claimedBadge = .ts)
    (hHidden : edgeAllEffectsRetained e = false) :
    tsLiftsUnderLiveEligible edges = false := by
  simp [tsLiftsUnderLiveEligible, tsLowerPrefixCheck_false_of_hidden_effect false hMem hTs hHidden]

/-! ### Behavioral Refinement Transitivity & Wrapper Elimination Theorem (WET) -/

/-- Minimal closed behavioral denotation: terminating result (`Option R`) +
    fair-scheduler liveness satisfaction (`fairLive`). -/
structure Behavior (R : Type) where
  result   : Option R
  fairLive : Prop

/-- Badge-indexed behavioral refinement (`M_low ⊑_{beh, κ} M_high`).
    - `TI`: safety only (divergence `none` trivially refines any spec).
    - `TS`: termination-sensitive (exact `result` agreement; divergence cannot refine termination).
    - `LIVE`: `TS` + fair-scheduler progress preservation. -/
def Refines {R : Type} (κ : LivenessBadge) (low high : Behavior R) : Prop :=
  match κ with
  | .ti   => ∀ v, low.result = some v → high.result = some v
  | .ts   => low.result = high.result
  | .live => low.result = high.result ∧ (high.fairLive → low.fairLive)

theorem refines_refl {R : Type} (κ : LivenessBadge) (b : Behavior R) : Refines κ b b := by
  cases κ with
  | ti   => intro _ h; exact h
  | ts   => rfl
  | live => exact ⟨rfl, fun h => h⟩

theorem refines_weaken {R : Type} {κ1 κ2 : LivenessBadge} {a b : Behavior R}
    (hLe : LivenessBadge.le κ2 κ1 = true) (hRef : Refines κ1 a b) : Refines κ2 a b := by
  cases κ1 <;> cases κ2
  · exact hRef
  · simp [LivenessBadge.le] at hLe
  · simp [LivenessBadge.le] at hLe
  · intro v hv; rw [← hRef]; exact hv
  · exact hRef
  · simp [LivenessBadge.le] at hLe
  · intro v hv; rw [← hRef.1]; exact hv
  · exact hRef.1
  · exact hRef

/-- Vertical transitivity of behavioral refinement under the badge meet law (`ADR-009`). -/
theorem refines_trans {R : Type} {κ1 κ2 : LivenessBadge} {a b c : Behavior R}
    (h1 : Refines κ1 a b) (h2 : Refines κ2 b c) :
    Refines (LivenessBadge.meet κ1 κ2) a c := by
  cases κ1 <;> cases κ2
  · intro v hv; exact h2 v (h1 v hv)
  · intro v hv; rw [← h2]; exact h1 v hv
  · intro v hv; rw [← h2.1]; exact h1 v hv
  · intro v hv; exact h2 v (by rw [← h1]; exact hv)
  · exact h1.trans h2
  · exact h1.trans h2.1
  · intro v hv; exact h2 v (by rw [← h1.1]; exact hv)
  · exact h1.1.trans h2
  · exact ⟨h1.1.trans h2.1, fun hc => h1.2 (h2.2 hc)⟩

/-- Mathematical witness explaining WHY `TI` divergence laundering is unsound:
    silent divergence (`none`) refines `some 0` at `TI`, yet fails `TS`. -/
theorem ti_allows_divergence_but_ts_rejects :
    Refines .ti (⟨none, False⟩ : Behavior Nat) ⟨some 0, True⟩ ∧
    ¬ Refines .ts (⟨none, False⟩ : Behavior Nat) ⟨some 0, True⟩ := by
  constructor
  · intro _ h; cases h
  · intro h; cases h

/-- Open CCR module with precondition/postcondition interface wrapper `pre` / `eval`. -/
structure WrappedModule (S R : Type) where
  pre  : S → Prop
  eval : S → Behavior R

/-- Wrapper Elimination Theorem (WET, `specs/semantic_zoom_contract.md` §6):
    if a closed initial state `s0` discharges every module's interface wrapper (`pre`),
    and a refinement chain of open modules holds at badges `κ1, κ2`, stripping wrappers
    yields closed whole-program behavioral refinement at `κ1 ⊓ κ2`. -/
theorem wrapper_elimination_theorem {S R : Type} {κ1 κ2 : LivenessBadge}
    (mLow mMid mHigh : WrappedModule S R) (s0 : S)
    (hPreLow : mLow.pre s0) (hPreMid : mMid.pre s0)
    (hRef1 : ∀ s, mLow.pre s → Refines κ1 (mLow.eval s) (mMid.eval s))
    (hRef2 : ∀ s, mMid.pre s → Refines κ2 (mMid.eval s) (mHigh.eval s)) :
    Refines (LivenessBadge.meet κ1 κ2) (mLow.eval s0) (mHigh.eval s0) :=
  refines_trans (hRef1 s0 hPreLow) (hRef2 s0 hPreMid)

end CoreQME.Zoom
