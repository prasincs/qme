import CoreQME.QTT
import CoreQME.Modes
import CoreQME.Effects
import CoreQME.CBPV

/-!
# Core-QME Minimal CBPV Calculus Metatheory

Formalizes `specs/core_qme_calculus.md` §§1, 5, 6, and 7:
- De Bruijn CBPV minimal calculus separating pure values (`Val`) and effectful
  computations (`Comp`), with QTT grades, 3-axis OxCaml modes (`T-SubMode`),
  monoidal effect rows, and `Obs_0` grade-0 views (`obsVal`, `eraseObs`).
- Simultaneous renaming and substitution lemmas (`typing_ren`, `typing_subst`).
- Small-step operational semantics (`Step`, `Steps`).
- Mechanized **Progress** (`progress`), **Preservation / Subject Reduction**
  (`preservation`), **Multi-Step Type Safety** (`type_safety`), and bidirectional
  **Grade-0 `Obs_0` Erasure Equivalence** (`obs0_erasure_equivalence`).
-/

namespace CoreQME.Metatheory

open CoreQME.QTT
open CoreQME.Modes
open CoreQME.Effects
open CoreQME.CBPV

/-! ### Types & Syntax (De Bruijn CBPV) -/

mutual
  inductive ValTy where
    | unit
    | bool
    | nat
    | thunk (c : CompTy)
    | fn (q : Grade) (m : Mode) (arg : ValTy) (res : CompTy)
    | obsView
    deriving DecidableEq, Repr

  inductive CompTy where
    | ret (ty : ValTy) (m : Mode) (eff : EffectRow)
    deriving DecidableEq, Repr
end

mutual
  inductive Val where
    | var (idx : Nat)
    | unit
    | bool (b : Bool)
    | nat (n : Nat)
    | thunk (body : Comp)
    | lam (q : Grade) (m : Mode) (arg : ValTy) (body : Comp)
    | obsVal (tag : Nat)
    deriving DecidableEq, Repr

  inductive Comp where
    | ret (v : Val)
    | letIn (q : Grade) (m : Mode) (m1 : Comp) (m2 : Comp)
    | force (v : Val)
    | app (v1 v2 : Val)
    | ifElse (cond : Val) (m1 m2 : Comp)
    | add (v1 v2 : Val)
    | perform (eff : EffectLabel) (v : Val)
    | eraseObs (obs : Val) (body : Comp)
    deriving DecidableEq, Repr
end

/-- Context entry recording value type, QTT grade, 3-axis mode, and universe. -/
structure Binding where
  ty    : ValTy
  grade : Grade
  mode  : Mode
  univ  : Universe
  deriving DecidableEq, Repr

abbrev Ctx := List Binding

/-! ### Simultaneous Renaming & Substitution -/

def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => ρ n + 1

mutual
  def renVal (ρ : Nat → Nat) : Val → Val
    | .var i           => .var (ρ i)
    | .unit            => .unit
    | .bool b          => .bool b
    | .nat n           => .nat n
    | .thunk body      => .thunk (renComp ρ body)
    | .lam q m a body  => .lam q m a (renComp (liftRen ρ) body)
    | .obsVal tag      => .obsVal tag

  def renComp (ρ : Nat → Nat) : Comp → Comp
    | .ret v           => .ret (renVal ρ v)
    | .letIn q m m1 m2 => .letIn q m (renComp ρ m1) (renComp (liftRen ρ) m2)
    | .force v         => .force (renVal ρ v)
    | .app v1 v2       => .app (renVal ρ v1) (renVal ρ v2)
    | .ifElse c m1 m2  => .ifElse (renVal ρ c) (renComp ρ m1) (renComp ρ m2)
    | .add v1 v2       => .add (renVal ρ v1) (renVal ρ v2)
    | .perform e v     => .perform e (renVal ρ v)
    | .eraseObs o b    => .eraseObs (renVal ρ o) (renComp ρ b)
end

def liftSub (σ : Nat → Val) : Nat → Val
  | 0     => .var 0
  | n + 1 => renVal Nat.succ (σ n)

def substZero (v : Val) : Nat → Val
  | 0     => v
  | n + 1 => .var n

mutual
  def substVal (σ : Nat → Val) : Val → Val
    | .var i           => σ i
    | .unit            => .unit
    | .bool b          => .bool b
    | .nat n           => .nat n
    | .thunk body      => .thunk (substComp σ body)
    | .lam q m a body  => .lam q m a (substComp (liftSub σ) body)
    | .obsVal tag      => .obsVal tag

  def substComp (σ : Nat → Val) : Comp → Comp
    | .ret v           => .ret (substVal σ v)
    | .letIn q m m1 m2 => .letIn q m (substComp σ m1) (substComp (liftSub σ) m2)
    | .force v         => .force (substVal σ v)
    | .app v1 v2       => .app (substVal σ v1) (substVal σ v2)
    | .ifElse c m1 m2  => .ifElse (substVal σ c) (substComp σ m1) (substComp σ m2)
    | .add v1 v2       => .add (substVal σ v1) (substVal σ v2)
    | .perform e v     => .perform e (substVal σ v)
    | .eraseObs o b    => .eraseObs (substVal σ o) (substComp σ b)
end

/-! ### Stratified CBPV Typing Judgment (`HasValType`, `HasCompType`) -/

/-- Effect row inclusion (`r1 ⊆ r2`). -/
def RowSub (r1 r2 : EffectRow) : Prop :=
  ∀ e, e ∈ r1 → e ∈ r2

theorem rowSub_refl (r : EffectRow) : RowSub r r := fun _ h => h

theorem rowSub_trans {r1 r2 r3 : EffectRow} (h1 : RowSub r1 r2) (h2 : RowSub r2 r3) :
    RowSub r1 r3 := fun e he => h2 e (h1 e he)

/-- Unified CBPV judgment target so `HasType` is a single inductive relation with
    standard structural induction. -/
inductive Judgment where
  | val (u : Universe) (v : Val) (a : ValTy) (m : Mode)
  | comp (c : Comp) (ty : CompTy)

def renJudgment (ρ : Nat → Nat) : Judgment → Judgment
  | .val u v a m => .val u (renVal ρ v) a m
  | .comp c ty   => .comp (renComp ρ c) ty

def substJudgment (σ : Nat → Val) : Judgment → Judgment
  | .val u v a m => .val u (substVal σ v) a m
  | .comp c ty   => .comp (substComp σ c) ty

inductive HasType : Ctx → Judgment → Prop where
  | tVar {Γ i b} :
      Γ[i]? = some b →
      HasType Γ (.val b.univ (.var i) b.ty b.mode)
  | tUnit {Γ m} :
      HasType Γ (.val .exec .unit .unit m)
  | tBool {Γ b m} :
      HasType Γ (.val .exec (.bool b) .bool m)
  | tNat {Γ n m} :
      HasType Γ (.val .exec (.nat n) .nat m)
  | tThunk {Γ body c m} :
      HasType Γ (.comp body c) →
      HasType Γ (.val .exec (.thunk body) (.thunk c) m)
  | tLam {Γ q mArg a body c mClo} :
      HasType (⟨a, q, mArg, .exec⟩ :: Γ) (.comp body c) →
      HasType Γ (.val .exec (.lam q mArg a body) (.fn q mArg a c) mClo)
  | tObsVal {Γ tag m} :
      HasType Γ (.val .obs0 (.obsVal tag) .obsView m)
  | tSubMode {Γ u v a m1 m2} :
      HasType Γ (.val u v a m1) →
      Mode.le m1 m2 = true →
      HasType Γ (.val u v a m2)
  | tRet {Γ v a m row} :
      HasType Γ (.val .exec v a m) →
      HasType Γ (.comp (.ret v) (.ret a m row))
  | tLet {Γ q m1Mode a1 m1 m2 a2 m2Mode row1 row2 row} :
      HasType Γ (.comp m1 (.ret a1 m1Mode row1)) →
      HasType (⟨a1, q, m1Mode, .exec⟩ :: Γ) (.comp m2 (.ret a2 m2Mode row2)) →
      RowSub row1 row →
      RowSub row2 row →
      HasType Γ (.comp (.letIn q m1Mode m1 m2) (.ret a2 m2Mode row))
  | tForce {Γ v a m row mThunk} :
      HasType Γ (.val .exec v (.thunk (.ret a m row)) mThunk) →
      HasType Γ (.comp (.force v) (.ret a m row))
  | tApp {Γ v1 v2 q mArg a c mFn} :
      HasType Γ (.val .exec v1 (.fn q mArg a c) mFn) →
      HasType Γ (.val .exec v2 a mArg) →
      HasType Γ (.comp (.app v1 v2) c)
  | tIf {Γ cond m1 m2 c mCond} :
      HasType Γ (.val .exec cond .bool mCond) →
      HasType Γ (.comp m1 c) →
      HasType Γ (.comp m2 c) →
      HasType Γ (.comp (.ifElse cond m1 m2) c)
  | tAdd {Γ v1 v2 m1 m2 mRes row} :
      HasType Γ (.val .exec v1 .nat m1) →
      HasType Γ (.val .exec v2 .nat m2) →
      HasType Γ (.comp (.add v1 v2) (.ret .nat mRes row))
  | tPerform {Γ eff v aArg mArg aRes mRes row} :
      eff ∈ row →
      HasType Γ (.val .exec v aArg mArg) →
      HasType Γ (.comp (.perform eff v) (.ret aRes mRes row))
  | tEraseObs {Γ obs mObs body c} :
      HasType Γ (.val .obs0 obs .obsView mObs) →
      HasType Γ (.comp body c) →
      HasType Γ (.comp (.eraseObs obs body) c)
  | tSubEff {Γ m a mode row1 row2} :
      HasType Γ (.comp m (.ret a mode row1)) →
      RowSub row1 row2 →
      HasType Γ (.comp m (.ret a mode row2))

abbrev HasValType (Γ : Ctx) (u : Universe) (v : Val) (a : ValTy) (m : Mode) : Prop :=
  HasType Γ (.val u v a m)

abbrev HasCompType (Γ : Ctx) (c : Comp) (ty : CompTy) : Prop :=
  HasType Γ (.comp c ty)

/-! ### Renaming & Substitution Typing Preservation -/

def RenOk (Γ Δ : Ctx) (ρ : Nat → Nat) : Prop :=
  ∀ i b, Γ[i]? = some b → Δ[ρ i]? = some b

theorem renOk_lift {Γ Δ : Ctx} {ρ : Nat → Nat} (b : Binding) (h : RenOk Γ Δ ρ) :
    RenOk (b :: Γ) (b :: Δ) (liftRen ρ) := by
  intro i b' hi
  cases i with
  | zero => exact hi
  | succ n => exact h n b' hi

theorem renOk_succ (b : Binding) (Γ : Ctx) : RenOk Γ (b :: Γ) Nat.succ := by
  intro i b' hi
  exact hi

theorem typing_ren {Γ Δ : Ctx} {j : Judgment} {ρ : Nat → Nat}
    (h : HasType Γ j) (hRen : RenOk Γ Δ ρ) :
    HasType Δ (renJudgment ρ j) := by
  induction h generalizing Δ ρ with
  | tVar hi => exact .tVar (hRen _ _ hi)
  | tUnit => exact .tUnit
  | tBool => exact .tBool
  | tNat => exact .tNat
  | tThunk _ ih => exact .tThunk (ih hRen)
  | tLam _ ih => exact .tLam (ih (renOk_lift _ hRen))
  | tObsVal => exact .tObsVal
  | tSubMode _ hle ih => exact .tSubMode (ih hRen) hle
  | tRet _ ih => exact .tRet (ih hRen)
  | tLet _ _ hs1 hs2 ih1 ih2 =>
    exact .tLet (ih1 hRen) (ih2 (renOk_lift _ hRen)) hs1 hs2
  | tForce _ ih => exact .tForce (ih hRen)
  | tApp _ _ ih1 ih2 => exact .tApp (ih1 hRen) (ih2 hRen)
  | tIf _ _ _ ihc ih1 ih2 => exact .tIf (ihc hRen) (ih1 hRen) (ih2 hRen)
  | tAdd _ _ ih1 ih2 => exact .tAdd (ih1 hRen) (ih2 hRen)
  | tPerform hMem _ ih => exact .tPerform hMem (ih hRen)
  | tEraseObs _ _ iho ihb => exact .tEraseObs (iho hRen) (ihb hRen)
  | tSubEff _ hs ih => exact .tSubEff (ih hRen) hs

def SubOk (Γ Δ : Ctx) (σ : Nat → Val) : Prop :=
  ∀ i b, Γ[i]? = some b → HasValType Δ b.univ (σ i) b.ty b.mode

theorem subOk_lift {Γ Δ : Ctx} {σ : Nat → Val} (b : Binding) (h : SubOk Γ Δ σ) :
    SubOk (b :: Γ) (b :: Δ) (liftSub σ) := by
  intro i b' hi
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero] at hi
    injection hi with hEq
    subst hEq
    exact .tVar (by simp)
  | succ n =>
    simp only [List.getElem?_cons_succ] at hi
    exact typing_ren (h n b' hi) (renOk_succ b Δ)

theorem subOk_substZero {Δ : Ctx} {b : Binding} {v : Val}
    (hv : HasValType Δ b.univ v b.ty b.mode) :
    SubOk (b :: Δ) Δ (substZero v) := by
  intro i b' hi
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero] at hi
    injection hi with hEq
    subst hEq
    exact hv
  | succ n =>
    simp only [List.getElem?_cons_succ] at hi
    exact .tVar hi

theorem typing_subst {Γ Δ : Ctx} {j : Judgment} {σ : Nat → Val}
    (h : HasType Γ j) (hSub : SubOk Γ Δ σ) :
    HasType Δ (substJudgment σ j) := by
  induction h generalizing Δ σ with
  | tVar hi => exact hSub _ _ hi
  | tUnit => exact .tUnit
  | tBool => exact .tBool
  | tNat => exact .tNat
  | tThunk _ ih => exact .tThunk (ih hSub)
  | tLam _ ih => exact .tLam (ih (subOk_lift _ hSub))
  | tObsVal => exact .tObsVal
  | tSubMode _ hle ih => exact .tSubMode (ih hSub) hle
  | tRet _ ih => exact .tRet (ih hSub)
  | tLet _ _ hs1 hs2 ih1 ih2 =>
    exact .tLet (ih1 hSub) (ih2 (subOk_lift _ hSub)) hs1 hs2
  | tForce _ ih => exact .tForce (ih hSub)
  | tApp _ _ ih1 ih2 => exact .tApp (ih1 hSub) (ih2 hSub)
  | tIf _ _ _ ihc ih1 ih2 => exact .tIf (ihc hSub) (ih1 hSub) (ih2 hSub)
  | tAdd _ _ ih1 ih2 => exact .tAdd (ih1 hSub) (ih2 hSub)
  | tPerform hMem _ ih => exact .tPerform hMem (ih hSub)
  | tEraseObs _ _ iho ihb => exact .tEraseObs (iho hSub) (ihb hSub)
  | tSubEff _ hs ih => exact .tSubEff (ih hSub) hs

/-! ### Canonical Forms & Inversion Lemmas (Closed Values) -/

private theorem canonical_bool {v : Val} {m : Mode}
    (h : HasValType [] .exec v .bool m) : ∃ b, v = .bool b := by
  change HasType [] (.val .exec v .bool m) at h
  generalize hG : ([] : Ctx) = Γ at h
  generalize hJ : Judgment.val .exec v .bool m = j at h
  induction h generalizing v m with
  | tVar hi => subst hG; simp at hi
  | tBool =>
    injection hJ with _ hv _ _
    exact ⟨_, hv⟩
  | tSubMode _ _ ih =>
    injection hJ with hu hv ht _
    subst hu; subst hv; subst ht
    exact ih hG rfl
  | tUnit | tNat | tThunk _ | tLam _ | tObsVal
  | tRet _ | tLet _ _ _ _ | tForce _ | tApp _ _ | tIf _ _ _
  | tAdd _ _ | tPerform _ _ | tEraseObs _ _ | tSubEff _ _ =>
    cases hJ

private theorem canonical_nat {v : Val} {m : Mode}
    (h : HasValType [] .exec v .nat m) : ∃ n, v = .nat n := by
  change HasType [] (.val .exec v .nat m) at h
  generalize hG : ([] : Ctx) = Γ at h
  generalize hJ : Judgment.val .exec v .nat m = j at h
  induction h generalizing v m with
  | tVar hi => subst hG; simp at hi
  | tNat =>
    injection hJ with _ hv _ _
    exact ⟨_, hv⟩
  | tSubMode _ _ ih =>
    injection hJ with hu hv ht _
    subst hu; subst hv; subst ht
    exact ih hG rfl
  | tUnit | tBool | tThunk _ | tLam _ | tObsVal
  | tRet _ | tLet _ _ _ _ | tForce _ | tApp _ _ | tIf _ _ _
  | tAdd _ _ | tPerform _ _ | tEraseObs _ _ | tSubEff _ _ =>
    cases hJ

private theorem canonical_thunk {v : Val} {c : CompTy} {m : Mode}
    (h : HasValType [] .exec v (.thunk c) m) :
    ∃ body, v = .thunk body ∧ HasCompType [] body c := by
  change HasType [] (.val .exec v (.thunk c) m) at h
  generalize hG : ([] : Ctx) = Γ at h
  generalize hJ : Judgment.val .exec v (.thunk c) m = j at h
  induction h generalizing v m with
  | tVar hi => subst hG; simp at hi
  | tThunk hc =>
    injection hJ with _ hv ht _
    injection ht with hEq
    subst hEq; subst hG
    exact ⟨_, hv, hc⟩
  | tSubMode _ _ ih =>
    injection hJ with hu hv ht _
    subst hu; subst hv; subst ht
    exact ih hG rfl
  | tUnit | tBool | tNat | tLam _ | tObsVal
  | tRet _ | tLet _ _ _ _ | tForce _ | tApp _ _ | tIf _ _ _
  | tAdd _ _ | tPerform _ _ | tEraseObs _ _ | tSubEff _ _ =>
    cases hJ

private theorem canonical_fn {v : Val} {q : Grade} {mArg : Mode} {a : ValTy} {c : CompTy} {m : Mode}
    (h : HasValType [] .exec v (.fn q mArg a c) m) :
    ∃ body, v = .lam q mArg a body ∧ HasCompType [⟨a, q, mArg, .exec⟩] body c := by
  change HasType [] (.val .exec v (.fn q mArg a c) m) at h
  generalize hG : ([] : Ctx) = Γ at h
  generalize hJ : Judgment.val .exec v (.fn q mArg a c) m = j at h
  induction h generalizing v m with
  | tVar hi => subst hG; simp at hi
  | tLam hc =>
    injection hJ with _ hv ht _
    injection ht with hq hm ha hEq
    subst hq; subst hm; subst ha; subst hEq; subst hG
    exact ⟨_, hv, hc⟩
  | tSubMode _ _ ih =>
    injection hJ with hu hv ht _
    subst hu; subst hv; subst ht
    exact ih hG rfl
  | tUnit | tBool | tNat | tThunk _ | tObsVal
  | tRet _ | tLet _ _ _ _ | tForce _ | tApp _ _ | tIf _ _ _
  | tAdd _ _ | tPerform _ _ | tEraseObs _ _ | tSubEff _ _ =>
    cases hJ

private theorem inv_ret {Γ : Ctx} {v : Val} {a : ValTy} {m : Mode} {row : EffectRow}
    (h : HasCompType Γ (.ret v) (.ret a m row)) :
    HasValType Γ .exec v a m := by
  change HasType Γ (.comp (.ret v) (.ret a m row)) at h
  generalize hJ : Judgment.comp (.ret v) (.ret a m row) = j at h
  induction h generalizing row with
  | tRet hv =>
    injection hJ with hM hC
    injection hM with hvEq
    injection hC with ha hm _
    subst hvEq; subst ha; subst hm
    exact hv
  | tSubEff _ _ ih =>
    injection hJ with hM hC
    injection hC with ha hm _
    subst hM; subst ha; subst hm
    exact ih rfl
  | tVar _ | tUnit | tBool | tNat | tThunk _ | tLam _ | tObsVal | tSubMode _ _
  | tLet _ _ _ _ | tForce _ | tApp _ _ | tIf _ _ _ | tAdd _ _ | tPerform _ _ | tEraseObs _ _ =>
    cases hJ

/-! ### Small-Step Operational Semantics (`Step`, `Steps`) -/

inductive Step : Comp → Comp → Prop where
  | letStep {q m m1 m1' m2} :
      Step m1 m1' →
      Step (.letIn q m m1 m2) (.letIn q m m1' m2)
  | letBeta {q m v body} :
      Step (.letIn q m (.ret v) body) (substComp (substZero v) body)
  | forceBeta {body} :
      Step (.force (.thunk body)) body
  | appBeta {q m a body v} :
      Step (.app (.lam q m a body) v) (substComp (substZero v) body)
  | ifTrue {m1 m2} :
      Step (.ifElse (.bool true) m1 m2) m1
  | ifFalse {m1 m2} :
      Step (.ifElse (.bool false) m1 m2) m2
  | addBeta {n1 n2} :
      Step (.add (.nat n1) (.nat n2)) (.ret (.nat (n1 + n2)))
  | eraseObsBeta {o body} :
      Step (.eraseObs o body) body

/-- Reflexive-transitive closure of `Step`. -/
inductive Steps : Comp → Comp → Prop where
  | refl (m : Comp) : Steps m m
  | tail {m1 m2 m3 : Comp} : Step m1 m2 → Steps m2 m3 → Steps m1 m3

theorem steps_single {m1 m2 : Comp} (h : Step m1 m2) : Steps m1 m2 :=
  .tail h (.refl m2)

theorem steps_trans {m1 m2 m3 : Comp} (h1 : Steps m1 m2) (h2 : Steps m2 m3) : Steps m1 m3 := by
  induction h1 with
  | refl _ => exact h2
  | tail hs _ ih => exact .tail hs (ih h2)

theorem steps_letCong {q m} {m1 m1' m2 : Comp} (h : Steps m1 m1') :
    Steps (.letIn q m m1 m2) (.letIn q m m1' m2) := by
  induction h with
  | refl _ => exact .refl _
  | tail hs _ ih => exact .tail (.letStep hs) ih

/-- Computation is performing an effect `eff` declared in `row` (possibly inside `letIn`). -/
inductive PerformInRow (row : EffectRow) : Comp → Prop where
  | here {eff v} : eff ∈ row → PerformInRow row (.perform eff v)
  | inLet {q m m1 m2} : PerformInRow row m1 → PerformInRow row (.letIn q m m1 m2)

theorem performInRow_weaken {row1 row2 : EffectRow} {m : Comp}
    (h : PerformInRow row1 m) (hSub : RowSub row1 row2) : PerformInRow row2 m := by
  induction h with
  | here hMem => exact .here (hSub _ hMem)
  | inLet _ ih => exact .inLet ih

/-! ### Progress, Preservation (Subject Reduction), & Type Safety -/

/-- Progress (`specs/core_qme_calculus.md` §7.3):
    every closed well-typed computation either is a `ret` value, takes a valid `Step`,
    or performs an algebraic effect declared in its effect row `row`. -/
theorem progress {m : Comp} {a : ValTy} {mode : Mode} {row : EffectRow}
    (h : HasCompType [] m (.ret a mode row)) :
    (∃ v, m = .ret v) ∨ (∃ m', Step m m') ∨ PerformInRow row m := by
  change HasType [] (.comp m (.ret a mode row)) at h
  generalize hG : ([] : Ctx) = Γ at h
  generalize hJ : Judgment.comp m (.ret a mode row) = j at h
  induction h generalizing m a mode row with
  | tRet _ =>
    injection hJ with hm _
    exact Or.inl ⟨_, hm⟩
  | tLet _ _ hs1 _ ih1 _ =>
    injection hJ with hm hc
    injection hc with _ _ hRowEq
    subst hm; subst hRowEq
    rcases ih1 hG rfl with ⟨v, rfl⟩ | ⟨m1', hStep⟩ | hPerf
    · exact Or.inr (Or.inl ⟨_, .letBeta⟩)
    · exact Or.inr (Or.inl ⟨_, .letStep hStep⟩)
    · exact Or.inr (Or.inr (.inLet (performInRow_weaken hPerf hs1)))
  | tForce hv =>
    injection hJ with hm _
    subst hm; subst hG
    rcases canonical_thunk hv with ⟨body, rfl, _⟩
    exact Or.inr (Or.inl ⟨body, .forceBeta⟩)
  | tApp h1 _ =>
    injection hJ with hm _
    subst hm; subst hG
    rcases canonical_fn h1 with ⟨body, rfl, _⟩
    exact Or.inr (Or.inl ⟨_, .appBeta⟩)
  | tIf hc _ _ _ _ _ =>
    injection hJ with hm _
    subst hm; subst hG
    rcases canonical_bool hc with ⟨b, rfl⟩
    cases b with
    | true => exact Or.inr (Or.inl ⟨_, .ifTrue⟩)
    | false => exact Or.inr (Or.inl ⟨_, .ifFalse⟩)
  | tAdd h1 h2 =>
    injection hJ with hm _
    subst hm; subst hG
    rcases canonical_nat h1 with ⟨n1, rfl⟩
    rcases canonical_nat h2 with ⟨n2, rfl⟩
    exact Or.inr (Or.inl ⟨_, .addBeta⟩)
  | tPerform hMem _ =>
    injection hJ with hm hc
    injection hc with _ _ hRowEq
    subst hm; subst hRowEq
    exact Or.inr (Or.inr (.here hMem))
  | tEraseObs _ _ _ _ =>
    injection hJ with hm _
    subst hm
    exact Or.inr (Or.inl ⟨_, .eraseObsBeta⟩)
  | tSubEff _ hSub ih =>
    injection hJ with hm hc
    injection hc with ha hmode hRowEq
    subst hm; subst ha; subst hmode; subst hRowEq
    rcases ih hG rfl with hRet | hStep | hPerf
    · exact Or.inl hRet
    · exact Or.inr (Or.inl hStep)
    · exact Or.inr (Or.inr (performInRow_weaken hPerf hSub))
  | tVar _ | tUnit | tBool | tNat | tThunk _ | tLam _ | tObsVal | tSubMode _ _ =>
    cases hJ

/-- Preservation / Subject Reduction (`specs/core_qme_calculus.md` §7.4):
    small-step evaluation preserves types, grades, modes, and effect rows. -/
theorem preservation {m m' : Comp} {c : CompTy}
    (hTy : HasCompType [] m c) (hStep : Step m m') :
    HasCompType [] m' c := by
  change HasType [] (.comp m c) at hTy
  generalize hG : ([] : Ctx) = Γ at hTy
  generalize hJ : Judgment.comp m c = j at hTy
  induction hTy generalizing m m' c with
  | tRet _ =>
    injection hJ with hm _
    subst hm
    cases hStep
  | tLet h1 h2 hs1 hs2 ih1 _ =>
    injection hJ with hm hc
    subst hm; subst hc
    cases hStep with
    | letStep hs =>
      exact .tLet (ih1 hs hG rfl) h2 hs1 hs2
    | letBeta =>
      subst hG
      have hv := inv_ret h1
      exact .tSubEff (typing_subst h2 (subOk_substZero hv)) hs2
  | tForce hv =>
    injection hJ with hm hc
    subst hm; subst hc; subst hG
    cases hStep with
    | forceBeta =>
      rcases canonical_thunk hv with ⟨body, hEq, hBody⟩
      injection hEq with hBodyEq
      subst hBodyEq
      exact hBody
  | tApp h1 h2 =>
    injection hJ with hm hc
    subst hm; subst hc; subst hG
    cases hStep with
    | appBeta =>
      rcases canonical_fn h1 with ⟨body, hEq, hBody⟩
      injection hEq with hq hm ha hBodyEq
      subst hq; subst hm; subst ha; subst hBodyEq
      exact typing_subst hBody (subOk_substZero h2)
  | tIf _ h1 h2 _ _ _ =>
    injection hJ with hm hc
    subst hm; subst hc
    cases hStep with
    | ifTrue => exact h1
    | ifFalse => exact h2
  | tAdd _ _ =>
    injection hJ with hm hc
    subst hm; subst hc
    cases hStep with
    | addBeta => exact .tRet .tNat
  | tPerform _ _ =>
    injection hJ with hm _
    subst hm
    cases hStep
  | tEraseObs _ hb _ _ =>
    injection hJ with hm hc
    subst hm; subst hc
    cases hStep with
    | eraseObsBeta => exact hb
  | tSubEff _ hSub ih =>
    injection hJ with hm hc
    subst hm; subst hc
    exact .tSubEff (ih hStep hG rfl) hSub
  | tVar _ | tUnit | tBool | tNat | tThunk _ | tLam _ | tObsVal | tSubMode _ _ =>
    cases hJ

/-- Multi-step Preservation. -/
theorem preservation_steps {m m' : Comp} {c : CompTy}
    (hTy : HasCompType [] m c) (hSteps : Steps m m') :
    HasCompType [] m' c := by
  induction hSteps with
  | refl _ => exact hTy
  | tail hs _ ih => exact ih (preservation hTy hs)

/-- Full Type Safety: well-typed closed programs never reach a stuck state. -/
theorem type_safety {m m' : Comp} {a : ValTy} {mode : Mode} {row : EffectRow}
    (hTy : HasCompType [] m (.ret a mode row)) (hSteps : Steps m m') :
    (∃ v, m' = .ret v) ∨ (∃ m'', Step m' m'') ∨ PerformInRow row m' :=
  progress (preservation_steps hTy hSteps)

/-! ### Grade-0 `Obs_0` Erasure Equivalence (`M ⇓ V ↔ ⌊M⌋ ⇓ ⌊V⌋`) -/

mutual
  def eraseVal : Val → Val
    | .var i           => .var i
    | .unit            => .unit
    | .bool b          => .bool b
    | .nat n           => .nat n
    | .thunk body      => .thunk (eraseComp body)
    | .lam q m a body  => .lam q m a (eraseComp body)
    | .obsVal _        => .unit

  def eraseComp : Comp → Comp
    | .ret v           => .ret (eraseVal v)
    | .letIn q m m1 m2 => .letIn q m (eraseComp m1) (eraseComp m2)
    | .force v         => .force (eraseVal v)
    | .app v1 v2       => .app (eraseVal v1) (eraseVal v2)
    | .ifElse c m1 m2  => .ifElse (eraseVal c) (eraseComp m1) (eraseComp m2)
    | .add v1 v2       => .add (eraseVal v1) (eraseVal v2)
    | .perform e v     => .perform e (eraseVal v)
    | .eraseObs _ b    => eraseComp b
end

mutual
  theorem eraseVal_ren (ρ : Nat → Nat) (v : Val) :
      eraseVal (renVal ρ v) = renVal ρ (eraseVal v) := by
    cases v with
    | var _ | unit | bool _ | nat _ | obsVal _ => rfl
    | thunk body => simp [renVal, eraseVal, eraseComp_ren]
    | lam q m a body => simp [renVal, eraseVal, eraseComp_ren]

  theorem eraseComp_ren (ρ : Nat → Nat) (c : Comp) :
      eraseComp (renComp ρ c) = renComp ρ (eraseComp c) := by
    cases c with
    | ret v => simp [renComp, eraseComp, eraseVal_ren]
    | letIn q m m1 m2 => simp [renComp, eraseComp, eraseComp_ren]
    | force v => simp [renComp, eraseComp, eraseVal_ren]
    | app v1 v2 => simp [renComp, eraseComp, eraseVal_ren]
    | ifElse c m1 m2 => simp [renComp, eraseComp, eraseVal_ren, eraseComp_ren]
    | add v1 v2 => simp [renComp, eraseComp, eraseVal_ren]
    | perform e v => simp [renComp, eraseComp, eraseVal_ren]
    | eraseObs o b => simp [renComp, eraseComp, eraseComp_ren]
end

private theorem liftSub_erase (σ : Nat → Val) :
    (fun i => eraseVal (liftSub σ i)) = liftSub (fun i => eraseVal (σ i)) := by
  funext i
  cases i with
  | zero => rfl
  | succ n => simp [liftSub, eraseVal_ren]

private theorem substZero_erase (v : Val) :
    (fun i => eraseVal (substZero v i)) = substZero (eraseVal v) := by
  funext i
  cases i <;> rfl

mutual
  theorem eraseVal_subst (σ : Nat → Val) (v : Val) :
      eraseVal (substVal σ v) = substVal (fun i => eraseVal (σ i)) (eraseVal v) := by
    cases v with
    | var _ | unit | bool _ | nat _ | obsVal _ => rfl
    | thunk body => simp [substVal, eraseVal, eraseComp_subst]
    | lam q m a body =>
      simp only [substVal, eraseVal, eraseComp_subst, liftSub_erase]

  theorem eraseComp_subst (σ : Nat → Val) (c : Comp) :
      eraseComp (substComp σ c) = substComp (fun i => eraseVal (σ i)) (eraseComp c) := by
    cases c with
    | ret v => simp [substComp, eraseComp, eraseVal_subst]
    | letIn q m m1 m2 =>
      simp only [substComp, eraseComp, eraseComp_subst, liftSub_erase]
    | force v => simp [substComp, eraseComp, eraseVal_subst]
    | app v1 v2 => simp [substComp, eraseComp, eraseVal_subst]
    | ifElse c m1 m2 => simp [substComp, eraseComp, eraseVal_subst, eraseComp_subst]
    | add v1 v2 => simp [substComp, eraseComp, eraseVal_subst]
    | perform e v => simp [substComp, eraseComp, eraseVal_subst]
    | eraseObs o b => simp [substComp, eraseComp, eraseComp_subst]
end

/-- Forward single-step simulation under `Obs_0` erasure. -/
theorem erasure_step_sim {m m' : Comp} (h : Step m m') :
    eraseComp m = eraseComp m' ∨ Step (eraseComp m) (eraseComp m') := by
  induction h with
  | letStep _ ih =>
    cases ih with
    | inl hEq => exact Or.inl (by simp [eraseComp, hEq])
    | inr hSt => exact Or.inr (.letStep hSt)
  | letBeta =>
    refine Or.inr ?_
    simp only [eraseComp, eraseComp_subst, substZero_erase]
    exact .letBeta
  | forceBeta =>
    exact Or.inr .forceBeta
  | appBeta =>
    refine Or.inr ?_
    simp only [eraseComp, eraseVal, eraseComp_subst, substZero_erase]
    exact .appBeta
  | ifTrue => exact Or.inr .ifTrue
  | ifFalse => exact Or.inr .ifFalse
  | addBeta => exact Or.inr .addBeta
  | eraseObsBeta => exact Or.inl rfl

/-- Forward multi-step simulation under `Obs_0` erasure. -/
theorem erasure_steps_sim {m m' : Comp} (h : Steps m m') :
    Steps (eraseComp m) (eraseComp m') := by
  induction h with
  | refl _ => exact .refl _
  | tail hs _ ih =>
    cases erasure_step_sim hs with
    | inl hEq => rw [hEq]; exact ih
    | inr hSt => exact .tail hSt ih

private theorem eraseVal_eq_bool {v : Val} {b : Bool} (h : eraseVal v = .bool b) :
    v = .bool b := by
  cases v <;> simp [eraseVal] at h
  subst h; rfl

private theorem eraseVal_eq_nat {v : Val} {n : Nat} (h : eraseVal v = .nat n) :
    v = .nat n := by
  cases v <;> simp [eraseVal] at h
  subst h; rfl

private theorem eraseVal_eq_thunk {v : Val} {bodyE : Comp} (h : eraseVal v = .thunk bodyE) :
    ∃ body, v = .thunk body ∧ eraseComp body = bodyE := by
  cases v <;> simp [eraseVal] at h
  exact ⟨_, rfl, h⟩

private theorem eraseVal_eq_lam {v : Val} {q : Grade} {m : Mode} {a : ValTy} {bodyE : Comp}
    (h : eraseVal v = .lam q m a bodyE) :
    ∃ body, v = .lam q m a body ∧ eraseComp body = bodyE := by
  cases v <;> simp [eraseVal] at h
  rcases h with ⟨hq, hm, ha, hb⟩
  subst hq; subst hm; subst ha
  exact ⟨_, rfl, hb⟩

private theorem eraseComp_eq_ret : ∀ (m : Comp) {ve : Val}, eraseComp m = .ret ve →
    ∃ v, Steps m (.ret v) ∧ eraseVal v = ve
  | .ret v, _, h => by
    injection h with hEq
    exact ⟨v, .refl _, hEq⟩
  | .eraseObs _ body, _, h => by
    rcases eraseComp_eq_ret body h with ⟨v, hSteps, hEq⟩
    exact ⟨v, .tail .eraseObsBeta hSteps, hEq⟩
  | .letIn _ _ _ _, _, h => by cases h
  | .force _, _, h => by cases h
  | .app _ _, _, h => by cases h
  | .ifElse _ _ _, _, h => by cases h
  | .add _ _, _, h => by cases h
  | .perform _ _, _, h => by cases h

/-- Backward single-step reflection: every step of `eraseComp m` is matched by
    a multi-step reduction of `m` (peeling any `eraseObs` wrappers). -/
theorem erasure_step_reflect : ∀ (m : Comp) {ne : Comp}, Step (eraseComp m) ne →
    ∃ m', Steps m m' ∧ eraseComp m' = ne
  | .ret _, _, h => by cases h
  | .perform _ _, _, h => by cases h
  | .eraseObs _ body, _, h => by
    rcases erasure_step_reflect body h with ⟨m', hSteps, hEq⟩
    exact ⟨m', .tail .eraseObsBeta hSteps, hEq⟩
  | .letIn q mode m1 m2, _, h => by
    generalize hLhs : eraseComp (.letIn q mode m1 m2) = lhs at h
    cases h with
    | letStep hs =>
      injection hLhs with hq hmode hm1 hm2
      subst hq; subst hmode; subst hm1; subst hm2
      rcases erasure_step_reflect m1 hs with ⟨m1', hSteps, hEq⟩
      exact ⟨.letIn q mode m1' m2, steps_letCong hSteps, by simp [eraseComp, hEq]⟩
    | letBeta =>
      injection hLhs with _ _ hRetEq hm2
      subst hm2
      rcases eraseComp_eq_ret m1 hRetEq with ⟨v, hSteps, hValEq⟩
      refine ⟨substComp (substZero v) m2,
              steps_trans (steps_letCong hSteps) (steps_single .letBeta), ?_⟩
      simp only [eraseComp_subst, substZero_erase, hValEq]
    | forceBeta | appBeta | ifTrue | ifFalse | addBeta | eraseObsBeta =>
      cases hLhs
  | .force v, _, h => by
    generalize hLhs : eraseComp (.force v) = lhs at h
    cases h with
    | forceBeta =>
      injection hLhs with hThunkEq
      rcases eraseVal_eq_thunk hThunkEq with ⟨body, rfl, hBodyEq⟩
      exact ⟨body, steps_single .forceBeta, hBodyEq⟩
    | letStep _ | letBeta | appBeta | ifTrue | ifFalse | addBeta | eraseObsBeta =>
      cases hLhs
  | .app v1 v2, _, h => by
    generalize hLhs : eraseComp (.app v1 v2) = lhs at h
    cases h with
    | appBeta =>
      injection hLhs with hLamEq hv2Eq
      subst hv2Eq
      rcases eraseVal_eq_lam hLamEq with ⟨body, rfl, hBodyEq⟩
      refine ⟨substComp (substZero v2) body, steps_single .appBeta, ?_⟩
      simp only [eraseComp_subst, substZero_erase, hBodyEq]
    | letStep _ | letBeta | forceBeta | ifTrue | ifFalse | addBeta | eraseObsBeta =>
      cases hLhs
  | .ifElse c m1 m2, _, h => by
    generalize hLhs : eraseComp (.ifElse c m1 m2) = lhs at h
    cases h with
    | ifTrue =>
      injection hLhs with hBoolEq hm1 hm2
      subst hm1; subst hm2
      have hC := eraseVal_eq_bool hBoolEq
      subst hC
      exact ⟨m1, steps_single .ifTrue, rfl⟩
    | ifFalse =>
      injection hLhs with hBoolEq hm1 hm2
      subst hm1; subst hm2
      have hC := eraseVal_eq_bool hBoolEq
      subst hC
      exact ⟨m2, steps_single .ifFalse, rfl⟩
    | letStep _ | letBeta | forceBeta | appBeta | addBeta | eraseObsBeta =>
      cases hLhs
  | .add v1 v2, _, h => by
    generalize hLhs : eraseComp (.add v1 v2) = lhs at h
    cases h with
    | addBeta =>
      injection hLhs with h1 h2
      have hv1 := eraseVal_eq_nat h1
      have hv2 := eraseVal_eq_nat h2
      subst hv1; subst hv2
      exact ⟨.ret (.nat (_ + _)), steps_single .addBeta, rfl⟩
    | letStep _ | letBeta | forceBeta | appBeta | ifTrue | ifFalse | eraseObsBeta =>
      cases hLhs

/-- Backward multi-step reflection. -/
theorem erasure_steps_reflect {m ne : Comp} (h : Steps (eraseComp m) ne) :
    ∃ m', Steps m m' ∧ eraseComp m' = ne := by
  generalize hE : eraseComp m = me at h
  induction h generalizing m with
  | refl _ => exact ⟨m, .refl m, hE⟩
  | tail hs _ ih =>
    rw [← hE] at hs
    rcases erasure_step_reflect m hs with ⟨m1, hSteps1, hEq1⟩
    rcases ih hEq1 with ⟨m2, hSteps2, hEq2⟩
    exact ⟨m2, steps_trans hSteps1 hSteps2, hEq2⟩

/-- Full Bidirectional Grade-0 `Obs_0` Erasure Equivalence (`specs/core_qme_calculus.md` §6.1):
    `m` evaluates to a value `v` with `⌊v⌋ = ve` iff `⌊m⌋` evaluates to `ve`. -/
theorem obs0_erasure_equivalence (m : Comp) (ve : Val) :
    (∃ v, Steps m (.ret v) ∧ eraseVal v = ve) ↔ Steps (eraseComp m) (.ret ve) := by
  constructor
  · rintro ⟨v, hSteps, rfl⟩
    exact erasure_steps_sim hSteps
  · intro hStepsE
    rcases erasure_steps_reflect hStepsE with ⟨m', hSteps1, hRetE⟩
    rcases eraseComp_eq_ret m' hRetE with ⟨v, hSteps2, hValEq⟩
    exact ⟨v, steps_trans hSteps1 hSteps2, hValEq⟩

end CoreQME.Metatheory
