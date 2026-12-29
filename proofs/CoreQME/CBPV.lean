import CoreQME.QTT
import CoreQME.Effects

/-!
# Core-QME CBPV Fire Triangle Safety & Grade-0 (`Obs_0`) Non-Interference

Formalizes `specs/core_qme_calculus.md` §§1.1, 5, and 6 (`ADR-013` Gap 2):
- Universe hierarchy `Exec ≤ Prop_0 < Obs_0` with strict unidirectional flow.
- Value-restriction & `T-DependentIndex-Pure` / `T-DefEq-Pure` rejecting effectful
  computations, effectful `thunk(M)` (`ζ ≠ ∅`), and nested `Obs_0` subterms.
- CBPV Fire Triangle consistency (`¬ Nonempty (PropProof [] (false == true))` and
  `¬ Nonempty (PropProof [] bot)`) proved via a denotational soundness model.
- Grade-0 erasure pass `eraseGrade0` removing all `Obs_0`/`Prop_0`/`Grade.zero` nodes
  and commuting exactly with runtime evaluation (`evalExpr`).
-/

namespace CoreQME.CBPV

open CoreQME.QTT
open CoreQME.Effects

/-! ### Universe Stratification (`Exec ≤ Prop_0 < Obs_0`) -/

inductive Universe where
  | exec
  | prop0
  | obs0
  deriving DecidableEq, Repr

namespace Universe

def rank : Universe → Nat
  | .exec  => 0
  | .prop0 => 1
  | .obs0  => 2

def le (u1 u2 : Universe) : Bool :=
  decide (u1.rank ≤ u2.rank)

theorem le_refl (u : Universe) : le u u = true := by
  cases u <;> rfl

theorem le_antisymm {u1 u2 : Universe} (h1 : le u1 u2 = true) (h2 : le u2 u1 = true) : u1 = u2 := by
  cases u1 <;> cases u2 <;> first | rfl | (simp [le, rank] at h1 h2)

theorem le_trans {u1 u2 u3 : Universe} (h1 : le u1 u2 = true) (h2 : le u2 u3 = true) :
    le u1 u3 = true := by
  cases u1 <;> cases u2 <;> cases u3 <;> first | rfl | (simp [le, rank] at h1 h2)

theorem prop0_not_le_exec : le .prop0 .exec = false := rfl
theorem obs0_not_le_prop0 : le .obs0 .prop0 = false := rfl
theorem obs0_not_le_exec  : le .obs0 .exec = false  := rfl

end Universe

/-! ### Value Restriction & Nested Effectful-Thunk / `Obs_0` Isolation (`ADR-013` Gap 2) -/

inductive SurfaceTerm where
  | unit
  | boolLit (b : Bool)
  | natLit (n : Nat)
  | add (e1 e2 : SurfaceTerm)
  | thunk (effs : EffectRow) (body : SurfaceTerm)
  | perform (eff : EffectLabel) (arg : SurfaceTerm)
  | obsView (tag : Nat) (inspected : SurfaceTerm)
  | propBox (tag : Nat)
  deriving DecidableEq, Repr

def hasEffectfulSubterm : SurfaceTerm → Bool
  | .unit             => false
  | .boolLit _        => false
  | .natLit _         => false
  | .add e1 e2        => hasEffectfulSubterm e1 || hasEffectfulSubterm e2
  | .thunk effs body  => (!effs.isEmpty) || hasEffectfulSubterm body
  | .perform _ _      => true
  | .obsView _ e      => hasEffectfulSubterm e
  | .propBox _        => false

def hasObs0Subterm : SurfaceTerm → Bool
  | .unit             => false
  | .boolLit _        => false
  | .natLit _         => false
  | .add e1 e2        => hasObs0Subterm e1 || hasObs0Subterm e2
  | .thunk _ body     => hasObs0Subterm body
  | .perform _ arg    => hasObs0Subterm arg
  | .obsView _ _      => true
  | .propBox _        => false

/-- `T-DependentIndex-Pure` & `T-DefEq-Pure`: term is eligible to enter `Prop_0`
    dependent indices or definitional equality. -/
def prop0Eligible (u : Universe) (t : SurfaceTerm) : Bool :=
  (u != .obs0) && (!hasEffectfulSubterm t) && (!hasObs0Subterm t)

/-- Kernel proof isolation (`Obs_0 ⇸ Prop_0`, `specs/core_qme_calculus.md` §7.6):
    any term in `Obs_0` or containing a nested `Obs_0` subterm is rejected from `Prop_0`. -/
theorem obs0_proof_isolation (u : Universe) (t : SurfaceTerm)
    (hObs : u = .obs0 ∨ hasObs0Subterm t = true) :
    prop0Eligible u t = false := by
  unfold prop0Eligible
  rcases hObs with hu | hsub
  · subst hu; rfl
  · simp [hsub]

/-- Value-restriction soundness (`ADR-013` Gap 2): any effectful computation or
    `thunk(M)` with non-empty effect row is rejected from `Prop_0` indices and `defeq`. -/
theorem effectful_thunk_rejected_in_prop0 (u : Universe) (effs : EffectRow) (body : SurfaceTerm)
    (hNonEmpty : effs ≠ []) :
    prop0Eligible u (.thunk effs body) = false := by
  have hEmptyFalse : effs.isEmpty = false := by
    cases effs with
    | nil => exact absurd rfl hNonEmpty
    | cons _ _ => rfl
  simp [prop0Eligible, hasEffectfulSubterm, hEmptyFalse]

/-! ### CBPV Fire Triangle Consistency (`specs/core_qme_calculus.md` §5.3 & §7.7) -/

/-- Pure terminating CBPV value indices eligible inside `Prop_0` propositions.
    Effects (`perform`, `Multishot`, `AbortiveOneShot`) and `Obs_0` are syntactically
    excluded by the CBPV Fire Triangle stratification. -/
inductive PureIdx where
  | unit
  | boolLit (b : Bool)
  | natLit (n : Nat)
  | add (a b : PureIdx)
  deriving DecidableEq, Repr

/-- Semantic domain for pure CBPV value indices. -/
inductive IndexVal where
  | unit
  | bool (b : Bool)
  | nat (n : Nat)
  deriving DecidableEq, Repr

/-- Total, pure denotation of `PureIdx`. -/
def denoteIdx : PureIdx → IndexVal
  | .unit      => .unit
  | .boolLit b => .bool b
  | .natLit n  => .nat n
  | .add a b   =>
    match denoteIdx a, denoteIdx b with
    | .nat x, .nat y => .nat (x + y)
    | _, _           => .unit

/-- Pure `Prop_0` proposition AST (`specs/core_qme_calculus.md` §1.2). -/
inductive PropFormula where
  | top
  | bot
  | eq (a b : PureIdx)
  | leNat (a b : PureIdx)
  | and (p q : PropFormula)
  | or (p q : PropFormula)
  | not (p : PropFormula)
  | imp (p q : PropFormula)
  deriving DecidableEq, Repr

/-- Standard semantic interpretation of `Prop_0` formulas in Lean's `Prop`. -/
def denoteProp : PropFormula → Prop
  | .top       => True
  | .bot       => False
  | .eq a b    => denoteIdx a = denoteIdx b
  | .leNat a b =>
    match denoteIdx a, denoteIdx b with
    | .nat x, .nat y => x ≤ y
    | _, _           => False
  | .and p q   => denoteProp p ∧ denoteProp q
  | .or p q    => denoteProp p ∨ denoteProp q
  | .not p     => ¬ denoteProp p
  | .imp p q   => denoteProp p → denoteProp q

/-- Core-QME `Prop_0` kernel proof derivation judgment (`0Γ ⊢_pf p : φ`). -/
inductive PropProof : List PropFormula → PropFormula → Type where
  | hyp      : {Γ : List PropFormula} → {φ : PropFormula} → φ ∈ Γ → PropProof Γ φ
  | topIntro : {Γ : List PropFormula} → PropProof Γ .top
  | botElim  : {Γ : List PropFormula} → {φ : PropFormula} → PropProof Γ .bot → PropProof Γ φ
  | eqRefl   : {Γ : List PropFormula} → (a : PureIdx) → PropProof Γ (.eq a a)
  | eqSymm   : {Γ : List PropFormula} → {a b : PureIdx} →
               PropProof Γ (.eq a b) → PropProof Γ (.eq b a)
  | eqTrans  : {Γ : List PropFormula} → {a b c : PureIdx} →
               PropProof Γ (.eq a b) → PropProof Γ (.eq b c) → PropProof Γ (.eq a c)
  | addComm  : {Γ : List PropFormula} → (n m : Nat) →
               PropProof Γ (.eq (.add (.natLit n) (.natLit m)) (.add (.natLit m) (.natLit n)))
  | leRefl   : {Γ : List PropFormula} → (n : Nat) →
               PropProof Γ (.leNat (.natLit n) (.natLit n))
  | andIntro : {Γ : List PropFormula} → {p q : PropFormula} →
               PropProof Γ p → PropProof Γ q → PropProof Γ (.and p q)
  | andLeft  : {Γ : List PropFormula} → {p q : PropFormula} →
               PropProof Γ (.and p q) → PropProof Γ p
  | andRight : {Γ : List PropFormula} → {p q : PropFormula} →
               PropProof Γ (.and p q) → PropProof Γ q
  | orLeft   : {Γ : List PropFormula} → {p q : PropFormula} →
               PropProof Γ p → PropProof Γ (.or p q)
  | orRight  : {Γ : List PropFormula} → {p q : PropFormula} →
               PropProof Γ q → PropProof Γ (.or p q)
  | orElim   : {Γ : List PropFormula} → {p q r : PropFormula} →
               PropProof Γ (.or p q) → PropProof (p :: Γ) r → PropProof (q :: Γ) r →
               PropProof Γ r
  | impIntro : {Γ : List PropFormula} → {p q : PropFormula} →
               PropProof (p :: Γ) q → PropProof Γ (.imp p q)
  | impElim  : {Γ : List PropFormula} → {p q : PropFormula} →
               PropProof Γ (.imp p q) → PropProof Γ p → PropProof Γ q
  | notIntro : {Γ : List PropFormula} → {p : PropFormula} →
               PropProof (p :: Γ) .bot → PropProof Γ (.not p)
  | notElim  : {Γ : List PropFormula} → {p : PropFormula} →
               PropProof Γ (.not p) → PropProof Γ p → PropProof Γ .bot

/-- Semantic soundness of `Prop_0` derivations under the pure CBPV value model. -/
theorem propProof_sound {Γ : List PropFormula} {φ : PropFormula}
    (pf : PropProof Γ φ) (hCtx : ∀ ψ ∈ Γ, denoteProp ψ) : denoteProp φ := by
  induction pf with
  | hyp hMem => exact hCtx _ hMem
  | topIntro => trivial
  | botElim _ ih => exact False.elim (ih hCtx)
  | eqRefl _ => rfl
  | eqSymm _ ih => exact (ih hCtx).symm
  | eqTrans _ _ ih1 ih2 => exact (ih1 hCtx).trans (ih2 hCtx)
  | addComm n m =>
    simp only [denoteProp, denoteIdx, Nat.add_comm]
  | leRefl n =>
    simp only [denoteProp, denoteIdx]
    exact Nat.le_refl n
  | andIntro _ _ ih1 ih2 => exact ⟨ih1 hCtx, ih2 hCtx⟩
  | andLeft _ ih => exact (ih hCtx).1
  | andRight _ ih => exact (ih hCtx).2
  | orLeft _ ih => exact Or.inl (ih hCtx)
  | orRight _ ih => exact Or.inr (ih hCtx)
  | orElim _ _ _ ihOr ihL ihR =>
    cases ihOr hCtx with
    | inl hp =>
      exact ihL (fun ψ hMem => by
        cases hMem with
        | head => exact hp
        | tail _ hTail => exact hCtx ψ hTail)
    | inr hq =>
      exact ihR (fun ψ hMem => by
        cases hMem with
        | head => exact hq
        | tail _ hTail => exact hCtx ψ hTail)
  | impIntro _ ih =>
    intro hp
    exact ih (fun ψ hMem => by
      cases hMem with
      | head => exact hp
      | tail _ hTail => exact hCtx ψ hTail)
  | impElim _ _ ihImp ihP => exact ihImp hCtx (ihP hCtx)
  | notIntro _ ih =>
    intro hp
    exact ih (fun ψ hMem => by
      cases hMem with
      | head => exact hp
      | tail _ hTail => exact hCtx ψ hTail)
  | notElim _ _ ihNot ihP => exact ihNot hCtx (ihP hCtx)

/-- CBPV Fire Triangle Consistency (`specs/core_qme_calculus.md` §5.3 & §7.7):
    there is no closed `Prop_0` derivation of `false = true`. -/
theorem fire_triangle_consistency :
    ¬ Nonempty (PropProof [] (.eq (.boolLit false) (.boolLit true))) := by
  intro ⟨pf⟩
  have h := propProof_sound pf (fun _ hMem => by cases hMem)
  simp [denoteProp, denoteIdx] at h

/-- Corollary: there is no closed `Prop_0` derivation of `⊥`. -/
theorem fire_triangle_no_bot : ¬ Nonempty (PropProof [] .bot) := by
  intro ⟨pf⟩
  exact propProof_sound pf (fun _ hMem => by cases hMem)

/-! ### Grade-0 (`Obs_0` & `Prop_0`) Erasure Non-Interference -/

/-- Minimal executable CoreExpr AST matching `crates/qme-core/src/cbpv.rs`. -/
inductive CoreExpr where
  | unit
  | natLit (n : Nat)
  | boolLit (b : Bool)
  | var (name : String)
  | add (a b : CoreExpr)
  | letBind (name : String) (grade : Grade) (univ : Universe) (rhs body : CoreExpr)
  | seq (first second : CoreExpr)
  | obsView (tag : Nat) (inspected : CoreExpr)
  | propWitness (tag : Nat)
  deriving DecidableEq, Repr

inductive RuntimeVal where
  | unit
  | nat (n : Nat)
  | bool (b : Bool)
  deriving DecidableEq, Repr

/-- Grade-0 erasure pass `⌊ · ⌋_erase`: replaces every `Obs_0`, `Prop_0`, and
    `Grade.zero` binding with `CoreExpr.unit` prior to MIR lowering. -/
def eraseGrade0 : CoreExpr → CoreExpr
  | .unit            => .unit
  | .natLit n        => .natLit n
  | .boolLit b       => .boolLit b
  | .var x           => .var x
  | .add a b         => .add (eraseGrade0 a) (eraseGrade0 b)
  | .obsView _ _     => .unit
  | .propWitness _   => .unit
  | .letBind x g u rhs body =>
    if g.isErased || (u != .exec) then
      eraseGrade0 body
    else
      .letBind x g u (eraseGrade0 rhs) (eraseGrade0 body)
  | .seq a b =>
    let ea := eraseGrade0 a
    let eb := eraseGrade0 b
    match ea with
    | .unit => eb
    | _     => .seq ea eb

def containsGrade0 : CoreExpr → Bool
  | .unit          => false
  | .natLit _      => false
  | .boolLit _     => false
  | .var _         => false
  | .obsView _ _   => true
  | .propWitness _ => true
  | .add a b       => containsGrade0 a || containsGrade0 b
  | .seq a b       => containsGrade0 a || containsGrade0 b
  | .letBind _ g u rhs body =>
    g.isErased || (u != .exec) || containsGrade0 rhs || containsGrade0 body

/-- Pure big-step runtime evaluation where Grade-0 / non-`Exec` bindings are
    non-interfering and `Obs_0`/`Prop_0` nodes evaluate silently to `()`. -/
def evalExpr (env : String → Option RuntimeVal) : CoreExpr → Option RuntimeVal
  | .unit          => some .unit
  | .natLit n      => some (.nat n)
  | .boolLit b     => some (.bool b)
  | .var x         => env x
  | .obsView _ _   => some .unit
  | .propWitness _ => some .unit
  | .add a b =>
    match evalExpr env a, evalExpr env b with
    | some (.nat x), some (.nat y) => some (.nat (x + y))
    | _, _                         => none
  | .letBind x g u rhs body =>
    if g.isErased || (u != .exec) then
      evalExpr env body
    else
      match evalExpr env rhs with
      | some v => evalExpr (fun y => if y == x then some v else env y) body
      | none   => none
  | .seq a b =>
    match evalExpr env a with
    | some _ => evalExpr env b
    | none   => none

/-- `eraseGrade0` eliminates 100% of `Obs_0`, `Prop_0`, and `Grade.zero` nodes. -/
theorem eraseGrade0_removes_all (e : CoreExpr) :
    containsGrade0 (eraseGrade0 e) = false := by
  induction e with
  | unit => rfl
  | natLit _ => rfl
  | boolLit _ => rfl
  | var _ => rfl
  | obsView _ _ => rfl
  | propWitness _ => rfl
  | add a b iha ihb =>
    simp [eraseGrade0, containsGrade0, iha, ihb]
  | letBind x g u rhs body ihr ihb =>
    unfold eraseGrade0
    split
    · exact ihb
    · rename_i hNot
      have hCond : (g.isErased || (u != .exec)) = false := by
        cases hc : (g.isErased || (u != .exec)) with
        | false => rfl
        | true => exact absurd hc hNot
      simp [containsGrade0, hCond, ihr, ihb]
  | seq a b iha ihb =>
    unfold eraseGrade0
    dsimp only
    split
    · exact ihb
    · simp [containsGrade0, iha, ihb]

/-- Grade-0 `Obs_0` erasure non-interference (`specs/core_qme_calculus.md` §6.1 & §7.6):
    erasing all `Obs_0`, `Prop_0`, and Grade-0 bindings preserves runtime evaluation identically. -/
theorem obs0_runtime_erasure_commutes (e : CoreExpr) (env : String → Option RuntimeVal) :
    evalExpr env (eraseGrade0 e) = evalExpr env e := by
  induction e generalizing env with
  | unit => rfl
  | natLit _ => rfl
  | boolLit _ => rfl
  | var _ => rfl
  | obsView _ _ => rfl
  | propWitness _ => rfl
  | add a b iha ihb =>
    simp [eraseGrade0, evalExpr, iha, ihb]
  | letBind x g u rhs body ihr ihb =>
    simp only [eraseGrade0, evalExpr]
    split
    · exact ihb env
    · simp only [evalExpr]
      have hCond : (g.isErased || (u != .exec)) = false := by
        rename_i hNot
        cases hc : (g.isErased || (u != .exec)) with
        | false => rfl
        | true => exact absurd hc hNot
      simp only [hCond, Bool.false_eq_true, ↓reduceIte, ihr env]
      cases evalExpr env rhs with
      | none => rfl
      | some v => exact ihb (fun y => if y == x then some v else env y)
  | seq a b iha ihb =>
    unfold eraseGrade0
    dsimp only
    split
    · rename_i hUnit
      have hEvalA : evalExpr env a = some .unit := by
        rw [← iha env, hUnit]; rfl
      simp [evalExpr, hEvalA, ihb env]
    · simp only [evalExpr, iha env]
      cases evalExpr env a with
      | none => rfl
      | some _ => exact ihb env

end CoreQME.CBPV
