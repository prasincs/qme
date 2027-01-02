import CoreQME.QTT
import CoreQME.Modes

/-!
# Core-QME Dependent Subtyping

Formalizes `specs/core_qme_calculus.md` §5.4 (`ADR-042`) for refinements, arrays, dependent pairs
and dependent functions:
- `subtyping_sound`: `Γ; Φ ⊢ A <: B` implies that every value of `A` is a value of `B`.
- `subtyping_refl` and `subtyping_trans`: the algorithm needs no rule for either.

Values are any structure with integers, arrays, pairs and a relation for running a function, so the
results do not depend on an evaluator. Solver queries are modelled as the entailments they decide.
Modes, grades and secrecy do not change which values a type has; they take part in the order only.
-/

namespace CoreQME.Subtyping

open CoreQME.QTT
open CoreQME.Modes

/-- `apply f a ζ r`: running `f` on `a` can perform the effects `ζ` and return `r`. -/
structure Model where
  Value : Type
  int   : Int → Value
  array : List Value → Value
  pair  : Value → Value → Value
  apply : Value → Value → List String → Value → Prop

variable (M : Model)

/-- Values of the variables in scope, innermost first (de Bruijn). -/
abbrev Env := Nat → M.Value

def Env.push (v : M.Value) (ρ : Env M) : Env M
  | 0     => v
  | i + 1 => ρ i

/-- What a pair field, parameter or result records besides its type. -/
structure Ann where
  mode   : Mode
  grade  : Grade
  secret : Bool

/-- `Nat`, `U8`, … are integers with a refinement (S-Num). -/
inductive Ty where
  | int   (φ : Env M → Int → Prop)
  | array (elem : Ty) (len : Env M → Int)
  | sigma (m : Ann) (A B : Ty)
  | pi    (m : Ann) (A : Ty) (ζ : List String) (r : Ann) (C : Ty)

variable {M}

/-- The values of a type. -/
def Ty.Has : Ty M → Env M → M.Value → Prop
  | .int φ,           ρ, v => ∃ n, v = M.int n ∧ φ ρ n
  | .array A len,     ρ, v => ∃ vs, v = M.array vs ∧ (vs.length : Int) = len ρ ∧ ∀ x ∈ vs, A.Has ρ x
  | .sigma _ A B,     ρ, v => ∃ a b, v = M.pair a b ∧ A.Has ρ a ∧ B.Has (Env.push M a ρ) b
  | .pi _ A ζ _ C,    ρ, f =>
      ∀ a, A.Has ρ a → ∀ e r, M.apply f a e r → e ⊆ ζ ∧ C.Has (Env.push M a ρ) r

/-- The facts in scope. -/
abbrev Facts (M : Model) := Env M → Prop

/-- `Γ, x:A; Φ`. -/
def Facts.extend (Φ : Facts M) (A : Ty M) : Facts M :=
  fun ρ => Φ (fun i => ρ (i + 1)) ∧ A.Has (fun i => ρ (i + 1)) (ρ 0)

/-- The sub-usaging order of §2.3, submoding, and `public ⊑ secret`. -/
structure Ann.Param (supply demand : Ann) : Prop where
  mode   : supply.mode.le demand.mode = true
  grade  : Grade.subUsage demand.grade supply.grade = true
  secret : supply.secret = true → demand.secret = true

structure Ann.Result (sub sup : Ann) : Prop where
  mode   : sub.mode.le sup.mode = true
  secret : sub.secret = true → sup.secret = true

/-- `Γ; Φ ⊢ A <: B`. -/
inductive Sub : Facts M → Ty M → Ty M → Prop where
  | refine {Φ φ ψ} (h : ∀ ρ n, Φ ρ → φ ρ n → ψ ρ n) : Sub Φ (.int φ) (.int ψ)
  | array {Φ A A' n n'} (hA : Sub Φ A A') (hn : ∀ ρ, Φ ρ → n ρ = n' ρ) :
      Sub Φ (.array A n) (.array A' n')
  | sigma {Φ m m' A A' B B'} (hm : Ann.Result m m') (hA : Sub Φ A A')
      (hB : Sub (Φ.extend A) B B') : Sub Φ (.sigma m A B) (.sigma m' A' B')
  | pi {Φ m m' A A' ζ ζ' r r' C C'} (hm : Ann.Param m' m) (hA : Sub Φ A' A) (hζ : ζ ⊆ ζ')
      (hr : Ann.Result r r') (hC : Sub (Φ.extend A') C C') :
      Sub Φ (.pi m A ζ r C) (.pi m' A' ζ' r' C')

theorem subtyping_sound {Φ : Facts M} {A B : Ty M} (h : Sub Φ A B) :
    ∀ ρ v, Φ ρ → A.Has ρ v → B.Has ρ v := by
  induction h with
  | refine h =>
    rintro ρ v hΦ ⟨n, rfl, hn⟩
    exact ⟨n, rfl, h ρ n hΦ hn⟩
  | array _ hn ih =>
    rintro ρ v hΦ ⟨vs, rfl, hlen, hvs⟩
    exact ⟨vs, rfl, hlen.trans (hn ρ hΦ), fun x hx => ih ρ x hΦ (hvs x hx)⟩
  | sigma _ _ _ ihA ihB =>
    rintro ρ v hΦ ⟨a, b, rfl, ha, hb⟩
    exact ⟨a, b, rfl, ihA ρ a hΦ ha, ihB _ b ⟨hΦ, ha⟩ hb⟩
  | pi _ _ hζ _ _ ihA ihC =>
    intro ρ f hΦ hf a ha e r hr
    obtain ⟨he, hC⟩ := hf a (ihA ρ a hΦ ha) e r hr
    exact ⟨fun x hx => hζ (he hx), ihC _ r ⟨hΦ, ha⟩ hC⟩

theorem subUsage_refl (q : Grade) : q.subUsage q = true := by cases q <;> rfl

theorem subUsage_trans {a b c : Grade} (h : a.subUsage b = true) (k : b.subUsage c = true) :
    a.subUsage c = true := by
  cases a <;> cases b <;> cases c <;> first | rfl | (simp [Grade.subUsage] at h k)

theorem Ann.Param.refl (m : Ann) : Ann.Param m m :=
  ⟨Mode.le_refl _, subUsage_refl _, id⟩

theorem Ann.Result.refl (m : Ann) : Ann.Result m m := ⟨Mode.le_refl _, id⟩

theorem Ann.Param.trans {a b c : Ann} (h : Ann.Param a b) (k : Ann.Param b c) : Ann.Param a c :=
  ⟨Mode.le_trans h.mode k.mode, subUsage_trans k.grade h.grade, k.secret ∘ h.secret⟩

theorem Ann.Result.trans {a b c : Ann} (h : Ann.Result a b) (k : Ann.Result b c) :
    Ann.Result a c :=
  ⟨Mode.le_trans h.mode k.mode, k.secret ∘ h.secret⟩

theorem subtyping_refl (A : Ty M) : ∀ Φ : Facts M, Sub Φ A A := by
  induction A with
  | int => exact fun _ => .refine fun _ _ _ h => h
  | array _ _ ih => exact fun Φ => .array (ih Φ) fun _ _ => rfl
  | sigma _ _ _ ihA ihB => exact fun Φ => .sigma (.refl _) (ihA Φ) (ihB _)
  | pi _ _ _ _ _ ihA ihC => exact fun Φ => .pi (.refl _) (ihA Φ) (fun _ h => h) (.refl _) (ihC _)

/-- More facts prove no less. -/
theorem Sub.weaken {Φ : Facts M} {A B : Ty M} (h : Sub Φ A B) :
    ∀ {Ψ : Facts M}, (∀ ρ, Ψ ρ → Φ ρ) → Sub Ψ A B := by
  induction h with
  | refine h => exact fun w => .refine fun ρ n hΨ => h ρ n (w ρ hΨ)
  | array _ hn ih => exact fun w => .array (ih w) fun ρ hΨ => hn ρ (w ρ hΨ)
  | sigma hm _ _ ihA ihB =>
    exact fun w => .sigma hm (ihA w) (ihB fun ρ h => ⟨w _ h.1, h.2⟩)
  | pi hm _ hζ hr _ ihA ihC =>
    exact fun w => .pi hm (ihA w) hζ hr (ihC fun ρ h => ⟨w _ h.1, h.2⟩)

/-- Assuming the smaller of two types for a variable proves no less. -/
theorem Sub.narrow {Φ : Facts M} {A A' B B' : Ty M} (hA : Sub Φ A A')
    (h : Sub (Φ.extend A') B B') : Sub (Φ.extend A) B B' :=
  h.weaken fun _ hρ => ⟨hρ.1, subtyping_sound hA _ _ hρ.1 hρ.2⟩

theorem subtyping_trans (B : Ty M) :
    ∀ {Φ : Facts M} {A C : Ty M}, Sub Φ A B → Sub Φ B C → Sub Φ A C := by
  induction B with
  | int =>
    intro Φ A C h k
    cases h with | refine h => cases k with | refine k =>
    exact .refine fun ρ n hΦ hn => k ρ n hΦ (h ρ n hΦ hn)
  | array _ _ ih =>
    intro Φ A C h k
    cases h with | array h hn => cases k with | array k kn =>
    exact .array (ih h k) fun ρ hΦ => (hn ρ hΦ).trans (kn ρ hΦ)
  | sigma _ _ _ ihA ihB =>
    intro Φ A C h k
    cases h with | sigma hm hA hB => cases k with | sigma km kA kB =>
    exact .sigma (hm.trans km) (ihA hA kA) (ihB hB (hA.narrow kB))
  | pi _ _ _ _ _ ihA ihC =>
    intro Φ A C h k
    cases h with | pi hm hA hζ hr hC => cases k with | pi km kA kζ kr kC =>
    exact .pi (km.trans hm) (ihA kA hA) (fun _ hx => kζ (hζ hx)) (hr.trans kr)
      (ihC (kA.narrow hC) kC)

/-- Parameters cannot be covariant: the identity returns at least 100 when given at least 100, but
not when given any integer. -/
theorem covariant_parameter_unsound :
    ∃ (M : Model) (A A' C : Ty M) (f : M.Value), Sub (fun _ => True) A A' ∧
      ∀ m r ρ, (Ty.pi m A [] r C).Has ρ f ∧ ¬ (Ty.pi m A' [] r C).Has ρ f := by
  let M : Model :=
    { Value := Int, int := id, array := fun _ => 0, pair := fun _ _ => 0
      apply := fun _ a e r => e = [] ∧ r = a }
  let big : Ty M := .int fun _ n => 100 ≤ n
  refine ⟨M, big, .int fun _ _ => True, big, (0 : Int), .refine fun _ _ _ _ => trivial, ?_⟩
  refine fun m r ρ => ⟨?_, fun h => ?_⟩
  · rintro a ha e _ ⟨rfl, rfl⟩
    exact ⟨List.Subset.refl _, ha⟩
  · obtain ⟨n, hn, h100⟩ := (h (1 : Int) ⟨1, rfl, trivial⟩ [] (1 : Int) ⟨rfl, rfl⟩).2
    have : (1 : Int) = n := hn
    omega

end CoreQME.Subtyping
