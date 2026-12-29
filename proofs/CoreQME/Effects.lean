import CoreQME.QTT
import CoreQME.Modes

/-!
# Core-QME Monoidal Effect Rows & Control-Flow Linearity (`F°_eff`)

Formalizes `specs/core_qme_calculus.md` §4 (`ADR-013` Gap 3):
- Three-way Control-Flow Linearity (`LinearOneShot`, `AbortiveOneShot`, `Multishot`).
- Monoidal effect rows (`ζ₁ ⊙ ζ₂ ~ ζ₃`) with label disjointness and empty identity.
- Static rejection of `once`, `unique`, and non-`omega` bindings across `Multishot`
  resumptions (even if a `defer` exists).
- Per-binding lexical `defer` discharge for `AbortiveOneShot` AND cleanup purity
  (cleanup bodies restricted strictly to pure `∅` or `LinearOneShot` effects).
-/

namespace CoreQME.Effects

open CoreQME.QTT
open CoreQME.Modes

/-- Three-way Control-Flow Linearity class (`F°_eff`). -/
inductive ControlFlowLinearity where
  | linearOneShot
  | abortiveOneShot
  | multishot
  deriving DecidableEq, Repr

/-- An effect label inside a monoidal effect row. -/
structure EffectLabel where
  name          : String
  cfl           : ControlFlowLinearity
  modalAbsolute : Bool
  deriving DecidableEq, Repr

/-- Monoidal effect row `ζ`. -/
abbrev EffectRow := List EffectLabel

/-- Label-disjointness predicate between two effect rows. -/
def rowsDisjoint (r1 r2 : EffectRow) : Bool :=
  r1.all (fun e1 => r2.all (fun e2 => e1.name != e2.name))

/-- Monoidal row composition `r1 ⊙ r2`, succeeding only when labels are disjoint. -/
def rowCompose (r1 r2 : EffectRow) : Option EffectRow :=
  if rowsDisjoint r1 r2 then some (r1 ++ r2) else none

theorem rowCompose_empty_left (r : EffectRow) : rowCompose [] r = some r := by
  simp [rowCompose, rowsDisjoint]

theorem rowCompose_empty_right (r : EffectRow) : rowCompose r [] = some r := by
  simp [rowCompose, rowsDisjoint]

theorem rowCompose_mem {r1 r2 r3 : EffectRow} (h : rowCompose r1 r2 = some r3) (e : EffectLabel) :
    e ∈ r3 ↔ e ∈ r1 ∨ e ∈ r2 := by
  unfold rowCompose at h
  split at h
  · injection h with hEq
    subst hEq
    exact List.mem_append
  · cases h

/-- A binding remaining live in the delimited continuation frame `Δ_live` at a `perform` site. -/
structure LiveBinding where
  mode                : Mode
  grade               : Grade
  hasLexicalDefer     : Bool
  deferCleanupEffects : EffectRow
  deriving DecidableEq, Repr

/-- Cleanup purity predicate (`ADR-013` Gap 3): every effect performed inside a `defer`
    cleanup body MUST be `LinearOneShot` (so pure `[]` and `LinearOneShot` pass, while
    `AbortiveOneShot` and `Multishot` are statically rejected). -/
def cleanupPureOrLinear (effs : EffectRow) : Bool :=
  effs.all (fun e => e.cfl == .linearOneShot)

/-- Static per-binding Control-Flow Linearity admissibility (`E-CFL-Violation`). -/
def cflBindingAllowed (cfl : ControlFlowLinearity) (b : LiveBinding) : Bool :=
  if b.grade == .zero then
    true
  else
    match cfl with
    | .linearOneShot => true
    | .abortiveOneShot =>
      let needsDefer :=
        (b.mode.linearity == .once) || (b.grade == .one) || (b.grade == .rel)
      if needsDefer then
        b.hasLexicalDefer && cleanupPureOrLinear b.deferCleanupEffects
      else
        true
    | .multishot =>
      (b.mode.linearity == .many) &&
      (b.mode.uniqueness == .aliased) &&
      (b.grade == .omega)

/-- Full live continuation frame check (`Δ_live`). -/
def cflFrameAllowed (cfl : ControlFlowLinearity) (live : List LiveBinding) : Bool :=
  live.all (cflBindingAllowed cfl)

/-! ### Control-Flow Linearity Soundness Theorems -/

theorem cfl_linear_oneshot_permits_all (live : List LiveBinding) :
    cflFrameAllowed .linearOneShot live = true := by
  induction live with
  | nil => rfl
  | cons b bs ih =>
    simp only [cflFrameAllowed, List.all_cons, Bool.and_eq_true]
    refine ⟨?_, ih⟩
    unfold cflBindingAllowed
    split <;> rfl

/-- `Multishot` unconditionally forbids live `once`, `unique`, and non-`omega` bindings
    (even when `hasLexicalDefer = true`). (`specs/core_qme_calculus.md` §7.5) -/
theorem cfl_no_multishot_linear_or_unique {live : List LiveBinding}
    (hFrame : cflFrameAllowed .multishot live = true)
    {b : LiveBinding} (hMem : b ∈ live) (hLive : b.grade ≠ .zero) :
    b.mode.linearity = .many ∧ b.mode.uniqueness = .aliased ∧ b.grade = .omega := by
  have hB : cflBindingAllowed .multishot b = true :=
    (List.all_eq_true.mp hFrame) b hMem
  cases b with | mk bm bg hd ce =>
  cases bm with | mk bu bl br =>
  cases bg <;> cases bu <;> cases bl <;>
    first
    | exact ⟨rfl, rfl, rfl⟩
    | exact absurd rfl hLive
    | (simp [cflBindingAllowed] at hB)

/-- Corollary: `Multishot` rejects any live `once` binding even with `hasLexicalDefer = true`. -/
theorem multishot_rejects_once_even_with_defer (b : LiveBinding)
    (hLive : b.grade ≠ .zero) (hOnce : b.mode.linearity = .once) :
    cflBindingAllowed .multishot b = false := by
  cases b with | mk bm bg hd ce =>
  cases bm with | mk bu bl br =>
  cases hOnce
  cases bg with
  | zero => exact absurd rfl hLive
  | one | aff | rel | omega => cases bu <;> rfl

/-- Corollary: `Multishot` rejects any live `unique` binding even with `hasLexicalDefer = true`. -/
theorem multishot_rejects_unique_even_with_defer (b : LiveBinding)
    (hLive : b.grade ≠ .zero) (hUniq : b.mode.uniqueness = .unique) :
    cflBindingAllowed .multishot b = false := by
  cases b with | mk bm bg hd ce =>
  cases bm with | mk bu bl br =>
  cases hUniq
  cases bg with
  | zero => exact absurd rfl hLive
  | one | aff | rel | omega => cases bl <;> rfl

/-- `AbortiveOneShot` guarantees per-binding lexical `defer` discharge AND cleanup purity
    for every live `once`, grade-`1`, or grade-`Rel` binding (`ADR-013` Gap 3, §7.5). -/
theorem cfl_abortive_once_discharged {live : List LiveBinding}
    (hFrame : cflFrameAllowed .abortiveOneShot live = true)
    {b : LiveBinding} (hMem : b ∈ live) (hLive : b.grade ≠ .zero)
    (hLinear : b.mode.linearity = .once ∨ b.grade = .one ∨ b.grade = .rel) :
    b.hasLexicalDefer = true ∧ ∀ eff ∈ b.deferCleanupEffects, eff.cfl = .linearOneShot := by
  have hB : cflBindingAllowed .abortiveOneShot b = true :=
    (List.all_eq_true.mp hFrame) b hMem
  cases b with | mk bm bg hd ce =>
  cases bm with | mk bu bl br =>
  have hZeroFalse : (bg == .zero) = false := by
    cases bg with
    | zero => exact absurd rfl hLive
    | one | aff | rel | omega => rfl
  have hNeeds : ((bl == .once) || (bg == .one) || (bg == .rel)) = true := by
    rcases hLinear with h1 | h2 | h3
    · subst h1; simp
    · subst h2; simp
    · subst h3; simp
  simp [cflBindingAllowed, hZeroFalse, hNeeds] at hB
  rcases hB with ⟨hDefer, hClean⟩
  refine ⟨hDefer, ?_⟩
  intro eff hEff
  have hEq := (List.all_eq_true.mp hClean) eff hEff
  exact beq_iff_eq.mp hEq

/-- Cleanup purity rejects any `AbortiveOneShot` or `Multishot` effect inside a `defer` body. -/
theorem cfl_defer_rejects_non_linear_cleanup {effs : EffectRow} {eff : EffectLabel}
    (hMem : eff ∈ effs) (hNotLin : eff.cfl ≠ .linearOneShot) :
    cleanupPureOrLinear effs = false := by
  cases h : cleanupPureOrLinear effs with
  | false => rfl
  | true =>
    have hEq := beq_iff_eq.mp ((List.all_eq_true.mp h) eff hMem)
    exact absurd hEq hNotLin

end CoreQME.Effects
