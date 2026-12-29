import CoreQME.QTT

/-!
# Core-QME OxCaml 3-Axis Mode Lattice & Closure Capture Soundness

Formalizes `specs/core_qme_calculus.md` §3 (`ADR-001`, `ADR-013`):
- Orthogonal 3-axis product lattice:
  * Uniqueness (past): `unique ⊑ aliased`
  * Linearity (future): `many ⊑ once`
  * Locality (region): `global ⊑ local_`
- Lattice laws (reflexivity, antisymmetry, transitivity, join LUB, meet GLB).
- Forbidden strengthenings (`aliased ⋢ unique`, `once ⋢ many`, `local_ ⋢ global`).
- Lorenzen skew-semiring closure capture soundness:
  * `many` closure capture requires grade `0` or (`aliased`, `many`, grade `omega`) (`ADR-013`).
  * `global` closure capture forbids `local_` bindings.
-/

namespace CoreQME.Modes

open CoreQME.QTT

/-- Past aliasing exclusivity axis (`unique ⊑ aliased`). -/
inductive Uniqueness where
  | unique
  | aliased
  deriving DecidableEq, Repr

/-- Future consumption multiplicity axis (`many ⊑ once`). -/
inductive Linearity where
  | many
  | once
  deriving DecidableEq, Repr

/-- Escape-free lexical region locality axis (`global ⊑ local_`). -/
inductive Locality where
  | global
  | local_
  deriving DecidableEq, Repr

/-- Point in the 3-axis OxCaml mode product lattice. -/
structure Mode where
  uniqueness : Uniqueness
  linearity  : Linearity
  locality   : Locality
  deriving DecidableEq, Repr

namespace Uniqueness
def le : Uniqueness → Uniqueness → Bool
  | .unique, _        => true
  | .aliased, .aliased => true
  | .aliased, .unique  => false

def join : Uniqueness → Uniqueness → Uniqueness
  | .unique, .unique => .unique
  | _, _             => .aliased

def meet : Uniqueness → Uniqueness → Uniqueness
  | .aliased, .aliased => .aliased
  | _, _               => .unique
end Uniqueness

namespace Linearity
def le : Linearity → Linearity → Bool
  | .many, _     => true
  | .once, .once => true
  | .once, .many => false

def join : Linearity → Linearity → Linearity
  | .many, .many => .many
  | _, _         => .once

def meet : Linearity → Linearity → Linearity
  | .once, .once => .once
  | _, _         => .many
end Linearity

namespace Locality
def le : Locality → Locality → Bool
  | .global, _       => true
  | .local_, .local_ => true
  | .local_, .global => false

def join : Locality → Locality → Locality
  | .global, .global => .global
  | _, _             => .local_

def meet : Locality → Locality → Locality
  | .local_, .local_ => .local_
  | _, _             => .global
end Locality

namespace Mode

def globalShared : Mode := ⟨.aliased, .many, .global⟩
def uniqueGlobal : Mode := ⟨.unique, .many, .global⟩
def linearHandle : Mode := ⟨.unique, .once, .global⟩
def uniqueLocal  : Mode := ⟨.unique, .many, .local_⟩

/-- Pointwise submoding (`m1 ⊑ m2`, `T-SubMode`). -/
def le (m1 m2 : Mode) : Bool :=
  Uniqueness.le m1.uniqueness m2.uniqueness &&
  Linearity.le m1.linearity m2.linearity &&
  Locality.le m1.locality m2.locality

/-- Least upper bound (join / weakening merge across control-flow branches). -/
def join (m1 m2 : Mode) : Mode :=
  ⟨Uniqueness.join m1.uniqueness m2.uniqueness,
   Linearity.join m1.linearity m2.linearity,
   Locality.join m1.locality m2.locality⟩

/-- Greatest lower bound (meet / strongest combined requirement). -/
def meet (m1 m2 : Mode) : Mode :=
  ⟨Uniqueness.meet m1.uniqueness m2.uniqueness,
   Linearity.meet m1.linearity m2.linearity,
   Locality.meet m1.locality m2.locality⟩

/-! ### Partial Order & Bounded Lattice Laws -/

theorem le_refl (m : Mode) : le m m = true := by
  cases m with | mk u l r =>
    cases u <;> cases l <;> cases r <;> rfl

theorem le_antisymm {m1 m2 : Mode} (h1 : le m1 m2 = true) (h2 : le m2 m1 = true) : m1 = m2 := by
  cases m1 with | mk u1 l1 r1 =>
  cases m2 with | mk u2 l2 r2 =>
    cases u1 <;> cases u2 <;> cases l1 <;> cases l2 <;> cases r1 <;> cases r2 <;>
      first | rfl | (simp [le, Uniqueness.le, Linearity.le, Locality.le] at h1 h2)

theorem le_trans {m1 m2 m3 : Mode} (h1 : le m1 m2 = true) (h2 : le m2 m3 = true) :
    le m1 m3 = true := by
  cases m1 with | mk u1 l1 r1 =>
  cases m2 with | mk u2 l2 r2 =>
  cases m3 with | mk u3 l3 r3 =>
    cases u1 <;> cases u2 <;> cases u3 <;>
    cases l1 <;> cases l2 <;> cases l3 <;>
    cases r1 <;> cases r2 <;> cases r3 <;>
      first | rfl | (simp [le, Uniqueness.le, Linearity.le, Locality.le] at h1 h2)

theorem le_join_left (m1 m2 : Mode) : le m1 (join m1 m2) = true := by
  cases m1 with | mk u1 l1 r1 =>
  cases m2 with | mk u2 l2 r2 =>
    cases u1 <;> cases u2 <;> cases l1 <;> cases l2 <;> cases r1 <;> cases r2 <;> rfl

theorem le_join_right (m1 m2 : Mode) : le m2 (join m1 m2) = true := by
  cases m1 with | mk u1 l1 r1 =>
  cases m2 with | mk u2 l2 r2 =>
    cases u1 <;> cases u2 <;> cases l1 <;> cases l2 <;> cases r1 <;> cases r2 <;> rfl

theorem join_lub {m1 m2 upper : Mode}
    (h1 : le m1 upper = true) (h2 : le m2 upper = true) :
    le (join m1 m2) upper = true := by
  cases m1 with | mk u1 l1 r1 =>
  cases m2 with | mk u2 l2 r2 =>
  cases upper with | mk uu lu ru =>
    cases u1 <;> cases u2 <;> cases uu <;>
    cases l1 <;> cases l2 <;> cases lu <;>
    cases r1 <;> cases r2 <;> cases ru <;>
      first | rfl | (simp [le, Uniqueness.le, Linearity.le, Locality.le] at h1 h2)

theorem meet_le_left (m1 m2 : Mode) : le (meet m1 m2) m1 = true := by
  cases m1 with | mk u1 l1 r1 =>
  cases m2 with | mk u2 l2 r2 =>
    cases u1 <;> cases u2 <;> cases l1 <;> cases l2 <;> cases r1 <;> cases r2 <;> rfl

theorem meet_le_right (m1 m2 : Mode) : le (meet m1 m2) m2 = true := by
  cases m1 with | mk u1 l1 r1 =>
  cases m2 with | mk u2 l2 r2 =>
    cases u1 <;> cases u2 <;> cases l1 <;> cases l2 <;> cases r1 <;> cases r2 <;> rfl

theorem meet_glb {m1 m2 lower : Mode}
    (h1 : le lower m1 = true) (h2 : le lower m2 = true) :
    le lower (meet m1 m2) = true := by
  cases m1 with | mk u1 l1 r1 =>
  cases m2 with | mk u2 l2 r2 =>
  cases lower with | mk ul ll rl =>
    cases u1 <;> cases u2 <;> cases ul <;>
    cases l1 <;> cases l2 <;> cases ll <;>
    cases r1 <;> cases r2 <;> cases rl <;>
      first | rfl | (simp [le, Uniqueness.le, Linearity.le, Locality.le] at h1 h2)

/-! ### Forbidden Mode Strengthenings -/

theorem aliased_not_le_unique (l1 l2 : Linearity) (r1 r2 : Locality) :
    le ⟨.aliased, l1, r1⟩ ⟨.unique, l2, r2⟩ = false := by
  rfl

theorem once_not_le_many (u1 u2 : Uniqueness) (r1 r2 : Locality) :
    le ⟨u1, .once, r1⟩ ⟨u2, .many, r2⟩ = false := by
  cases u1 <;> cases u2 <;> rfl

theorem local_not_le_global (u1 u2 : Uniqueness) (l1 l2 : Linearity) :
    le ⟨u1, l1, .local_⟩ ⟨u2, l2, .global⟩ = false := by
  cases u1 <;> cases u2 <;> cases l1 <;> cases l2 <;> rfl

end Mode

/-! ### QTT Grade / Mode Coupling & Closure Capture Soundness (`ADR-013`) -/

/-- A `once` handle cannot be bound at unrestricted QTT grade (`Rel` or `omega`). -/
def gradeModeCoupled (g : Grade) (m : Mode) : Bool :=
  match m.linearity, g with
  | .once, .rel   => false
  | .once, .omega => false
  | _, _          => true

/-- Captured environment binding for a closure `fn[m_clo](x) => M`. -/
structure CapturedBinding where
  grade : Grade
  mode  : Mode
  deriving DecidableEq, Repr

/-- Lorenzen skew-semiring closure capture rule (`specs/core_qme_calculus.md` §3.1, `ADR-013`):
    - Erased grade `0` bindings are always capturable.
    - Inside a `many` closure, every non-zero captured binding MUST have
      `linearity = many`, `uniqueness = aliased`, and `grade = omega`.
    - Inside a `global` closure, every non-zero captured binding MUST have
      `locality = global`. -/
def captureAllowed (clo : Mode) (b : CapturedBinding) : Bool :=
  if b.grade == .zero then
    true
  else
    let manyOk :=
      if clo.linearity == .many then
        (b.mode.linearity == .many) &&
        (b.mode.uniqueness == .aliased) &&
        (b.grade == .omega)
      else
        true
    let globalOk :=
      if clo.locality == .global then
        b.mode.locality == .global
      else
        true
    manyOk && globalOk

def envCaptureAllowed (clo : Mode) (env : List CapturedBinding) : Bool :=
  env.all (captureAllowed clo)

/-- Soundness of `many` closure capture (`ADR-013` Gap 1):
    every non-zero binding captured by a `many` closure is guaranteed to be
    `aliased`, `many`, and QTT grade `omega`. -/
theorem many_closure_capture_sound {clo : Mode} {b : CapturedBinding}
    (hMany : clo.linearity = .many)
    (hOk : captureAllowed clo b = true)
    (hLive : b.grade ≠ .zero) :
    b.mode.linearity = .many ∧ b.mode.uniqueness = .aliased ∧ b.grade = .omega := by
  cases clo with | mk cu cl cr =>
  cases hMany
  cases b with | mk bg bm =>
  cases bm with | mk bu bl br =>
  cases bg <;> cases bu <;> cases bl <;> cases br <;> cases cr <;>
    first
    | exact ⟨rfl, rfl, rfl⟩
    | exact absurd rfl hLive
    | (simp [captureAllowed] at hOk)

/-- A `many` closure rejects any runtime non-`omega` QTT grade (`1`, `Aff`, `Rel`). -/
theorem many_closure_rejects_non_omega_runtime {clo : Mode} {b : CapturedBinding}
    (hMany : clo.linearity = .many)
    (hLive : b.grade ≠ .zero)
    (hNotOmega : b.grade ≠ .omega) :
    captureAllowed clo b = false := by
  cases clo with | mk cu cl cr =>
  cases hMany
  cases b with | mk bg bm =>
  cases bm with | mk bu bl br =>
  cases bg with
  | zero => exact absurd rfl hLive
  | omega => exact absurd rfl hNotOmega
  | one => cases bu <;> cases bl <;> cases br <;> cases cr <;> rfl
  | aff => cases bu <;> cases bl <;> cases br <;> cases cr <;> rfl
  | rel => cases bu <;> cases bl <;> cases br <;> cases cr <;> rfl

/-- A `many` closure rejects any live `once` handle regardless of grade or locality. -/
theorem many_closure_rejects_once {clo : Mode} {b : CapturedBinding}
    (hMany : clo.linearity = .many)
    (hLive : b.grade ≠ .zero)
    (hOnce : b.mode.linearity = .once) :
    captureAllowed clo b = false := by
  cases clo with | mk cu cl cr =>
  cases hMany
  cases b with | mk bg bm =>
  cases bm with | mk bu bl br =>
  cases hOnce
  cases bg with
  | zero => exact absurd rfl hLive
  | one | aff | rel | omega => cases bu <;> cases br <;> cases cr <;> rfl

/-- A `many` closure rejects any live `unique` reference regardless of grade or locality. -/
theorem many_closure_rejects_unique {clo : Mode} {b : CapturedBinding}
    (hMany : clo.linearity = .many)
    (hLive : b.grade ≠ .zero)
    (hUniq : b.mode.uniqueness = .unique) :
    captureAllowed clo b = false := by
  cases clo with | mk cu cl cr =>
  cases hMany
  cases b with | mk bg bm =>
  cases bm with | mk bu bl br =>
  cases hUniq
  cases bg with
  | zero => exact absurd rfl hLive
  | one | aff | rel | omega => cases bl <;> cases br <;> cases cr <;> rfl

/-- A `global` closure (or global return boundary) rejects any live `local_` reference. -/
theorem global_closure_rejects_local {clo : Mode} {b : CapturedBinding}
    (hGlob : clo.locality = .global)
    (hLive : b.grade ≠ .zero)
    (hLoc : b.mode.locality = .local_) :
    captureAllowed clo b = false := by
  cases clo with | mk cu cl cr =>
  cases hGlob
  cases b with | mk bg bm =>
  cases bm with | mk bu bl br =>
  cases hLoc
  cases bg with
  | zero => exact absurd rfl hLive
  | one | aff | rel | omega => cases cl <;> cases bu <;> cases bl <;> rfl

/-- Weakening a closure's target mode (`clo1 ⊑ clo2`) preserves capture admissibility. -/
theorem capture_monotone_in_closure_mode {clo1 clo2 : Mode} {b : CapturedBinding}
    (hLe : Mode.le clo1 clo2 = true)
    (hOk : captureAllowed clo1 b = true) :
    captureAllowed clo2 b = true := by
  cases clo1 with | mk u1 l1 r1 =>
  cases clo2 with | mk u2 l2 r2 =>
  cases b with | mk bg bm =>
  cases bm with | mk bu bl br =>
  cases u1 <;> cases u2 <;> cases l1 <;> cases l2 <;> cases r1 <;> cases r2 <;>
  cases bg <;> cases bu <;> cases bl <;> cases br <;>
    first | rfl | (simp [Mode.le, Uniqueness.le, Linearity.le, Locality.le, captureAllowed] at hLe hOk)

/-- Combined headline theorem (`specs/core_qme_calculus.md` §7.2). -/
theorem mode_lattice_and_capture_soundness :
    (∀ m, Mode.le m m = true) ∧
    (∀ m1 m2, Mode.le m1 m2 = true → Mode.le m2 m1 = true → m1 = m2) ∧
    (∀ m1 m2 m3, Mode.le m1 m2 = true → Mode.le m2 m3 = true → Mode.le m1 m3 = true) ∧
    (∀ clo b, clo.linearity = .many → captureAllowed clo b = true → b.grade ≠ .zero →
      b.mode.linearity = .many ∧ b.mode.uniqueness = .aliased ∧ b.grade = .omega) ∧
    (∀ clo b, clo.locality = .global → b.grade ≠ .zero → b.mode.locality = .local_ →
      captureAllowed clo b = false) := by
  refine ⟨Mode.le_refl, fun _ _ => Mode.le_antisymm, fun _ _ _ => Mode.le_trans,
          fun _ _ hM hO hL => many_closure_capture_sound hM hO hL,
          fun _ _ hG hL hLoc => global_closure_rejects_local hG hL hLoc⟩

end CoreQME.Modes
