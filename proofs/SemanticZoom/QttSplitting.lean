import CoreQME.QTT

/-!
# Real Quantitative Type Theory (QTT) Context-Splitting Preservation

Addresses the QTT grade-accounting gap in `CoreQME.Metatheory` additively (without
altering frozen Stage-B theorems):
- Graded typing judgment `QttHasType (Γ : List (Grade × Ty)) (e : QTerm) (A : Ty)` over
  Core-QME's exact 5-point semiring `CoreQME.QTT.Grade` (`{0, 1, Aff, Rel, omega}`).
- Genuine additive context splitting (`CtxSplit Γ Γ1 Γ2` via `CoreQME.QTT.Grade.add`),
  multiplicative grade scaling (`ctxScale q Γ` via `CoreQME.QTT.Grade.mul`), and
  sub-usaging (`CtxSub` via `CoreQME.QTT.Grade.subUsage`).
- Variable rule (`VarCtx`) enforcing grade `1` (or sub-usage supergrade `{1, Aff, Rel, omega}`)
  at the used slot and `0` (or droppable `{0, Aff, omega}`) everywhere else.
- Machine-checked theorems:
  * `qtt_weakening_zero`: Grade-0 context weakening at arbitrary depth.
  * `qtt_substitution_preserves_grades`: full QTT scaled-context substitution preservation
    using exact semiring distributivity & associativity.
  * Negative soundness counter-proofs: `qtt_no_grade_zero_use`, `qtt_no_linear_drop`,
    and `qtt_no_linear_duplication`.
-/

namespace SemanticZoom.QttSplitting

open CoreQME.QTT

/-! ### Types, De Bruijn Terms, and Graded Contexts -/

inductive Ty where
  | unit
  | nat
  | pair (a b : Ty)
  | fn (q : Grade) (arg res : Ty)
  deriving DecidableEq, Repr

inductive QTerm where
  | var (idx : Nat)
  | unit
  | nat (n : Nat)
  | pair (e1 e2 : QTerm)
  | lam (q : Grade) (arg : Ty) (body : QTerm)
  | app (e1 e2 : QTerm)
  | letIn (q : Grade) (e1 e2 : QTerm)
  deriving DecidableEq, Repr

abbrev QCtx := List (Grade × Ty)

/-! ### De Bruijn Shifting & Single-Variable Substitution -/

/-- Shifts all free variables `≥ cutoff` up by `1`. -/
def shift (cutoff : Nat) : QTerm → QTerm
  | .var i          => .var (if i < cutoff then i else i + 1)
  | .unit           => .unit
  | .nat n          => .nat n
  | .pair e1 e2     => .pair (shift cutoff e1) (shift cutoff e2)
  | .lam q a body   => .lam q a (shift (cutoff + 1) body)
  | .app e1 e2      => .app (shift cutoff e1) (shift cutoff e2)
  | .letIn q e1 e2  => .letIn q (shift cutoff e1) (shift (cutoff + 1) e2)

/-- Shifts all free variables up by `n` (iterated `shift 0`). -/
def shiftN : Nat → QTerm → QTerm
  | 0, e     => e
  | n + 1, e => shift 0 (shiftN n e)

/-- Substitutes `shiftN k v` for De Bruijn variable `k`, decrementing variables `> k` by `1`. -/
def substAt (k : Nat) (v : QTerm) : QTerm → QTerm
  | .var i =>
    if i < k then .var i
    else if i == k then shiftN k v
    else .var (i - 1)
  | .unit          => .unit
  | .nat n         => .nat n
  | .pair e1 e2    => .pair (substAt k v e1) (substAt k v e2)
  | .lam q a body  => .lam q a (substAt (k + 1) v body)
  | .app e1 e2     => .app (substAt k v e1) (substAt k v e2)
  | .letIn q e1 e2 => .letIn q (substAt k v e1) (substAt (k + 1) v e2)

/-- Top-level single-variable substitution for De Bruijn variable `0`. -/
def subst0 (v : QTerm) (e : QTerm) : QTerm :=
  substAt 0 v e

/-! ### Graded Context Operations (`ZeroCtx`, `CtxSplit`, `ctxScale`, `CtxSub`) -/

/-- Every binding in `Γ` has exact usage grade `0`. -/
inductive ZeroCtx : QCtx → Prop where
  | nil : ZeroCtx []
  | cons {A Γ} : ZeroCtx Γ → ZeroCtx ((.zero, A) :: Γ)

/-- Pointwise additive context splitting (`Γ = Γ1 + Γ2` using `CoreQME.QTT.Grade.add`). -/
inductive CtxSplit : QCtx → QCtx → QCtx → Prop where
  | nil : CtxSplit [] [] []
  | cons {g1 g2 A Γ Γ1 Γ2} :
      CtxSplit Γ Γ1 Γ2 →
      CtxSplit ((Grade.add g1 g2, A) :: Γ) ((g1, A) :: Γ1) ((g2, A) :: Γ2)

/-- Pointwise grade scaling (`q * Γ` using `CoreQME.QTT.Grade.mul`). -/
def ctxScale (q : Grade) (Γ : QCtx) : QCtx :=
  Γ.map (fun p => (Grade.mul q p.1, p.2))

/-- Pointwise sub-usaging (`Γ1 ≤ Γ2`, where `Γ2` supplies at least what `Γ1` demands). -/
inductive CtxSub : QCtx → QCtx → Prop where
  | nil : CtxSub [] []
  | cons {g1 g2 A Γ1 Γ2} :
      Grade.subUsage g1 g2 = true →
      CtxSub Γ1 Γ2 →
      CtxSub ((g1, A) :: Γ1) ((g2, A) :: Γ2)

/-- Exact variable lookup context: slot `idx` carries grade `1` and type `A`;
    every other slot carries grade `0`. Combined with `tSubCtx`, slot `idx` may be
    supplied by `{1, Aff, Rel, omega}` (never `0`) and all other slots by `{0, Aff, omega}`
    (never dropping `1` or `Rel`). -/
inductive VarCtx : QCtx → Nat → Ty → Prop where
  | here {A Γ} : ZeroCtx Γ → VarCtx ((.one, A) :: Γ) 0 A
  | there {i A B Γ} : VarCtx Γ i A → VarCtx ((.zero, B) :: Γ) (i + 1) A

/-! ### Graded Typing Judgment (`QttHasType`) -/

inductive QttHasType : QCtx → QTerm → Ty → Prop where
  | tVar {Γ i A} :
      VarCtx Γ i A →
      QttHasType Γ (.var i) A
  | tUnit {Γ} :
      ZeroCtx Γ →
      QttHasType Γ .unit .unit
  | tNat {Γ n} :
      ZeroCtx Γ →
      QttHasType Γ (.nat n) .nat
  | tPair {Γ Γ1 Γ2 e1 e2 A B} :
      CtxSplit Γ Γ1 Γ2 →
      QttHasType Γ1 e1 A →
      QttHasType Γ2 e2 B →
      QttHasType Γ (.pair e1 e2) (.pair A B)
  | tLam {Γ q A body B} :
      QttHasType ((q, A) :: Γ) body B →
      QttHasType Γ (.lam q A body) (.fn q A B)
  | tApp {Γ Γ1 Γ2 e1 e2 q A B} :
      CtxSplit Γ Γ1 (ctxScale q Γ2) →
      QttHasType Γ1 e1 (.fn q A B) →
      QttHasType Γ2 e2 A →
      QttHasType Γ (.app e1 e2) B
  | tLet {Γ Γ1 Γ2 q e1 e2 A B} :
      CtxSplit Γ (ctxScale q Γ1) Γ2 →
      QttHasType Γ1 e1 A →
      QttHasType ((q, A) :: Γ2) e2 B →
      QttHasType Γ (.letIn q e1 e2) B
  | tSubCtx {Γ1 Γ2 e A} :
      QttHasType Γ1 e A →
      CtxSub Γ1 Γ2 →
      QttHasType Γ2 e A

/-! ### Context Algebra Lemmas -/

private theorem ctxScale_nil (q : Grade) : ctxScale q [] = [] := rfl

private theorem ctxScale_cons (q g : Grade) (A : Ty) (Γ : QCtx) :
    ctxScale q ((g, A) :: Γ) = (Grade.mul q g, A) :: ctxScale q Γ := rfl

private theorem ctxScale_append (q : Grade) (Γ1 Γ2 : QCtx) :
    ctxScale q (Γ1 ++ Γ2) = ctxScale q Γ1 ++ ctxScale q Γ2 := by
  simp [ctxScale]

private theorem ctxScale_length (q : Grade) (Γ : QCtx) :
    (ctxScale q Γ).length = Γ.length := by
  simp [ctxScale]

private theorem ctxScale_zero (Γ : QCtx) : ZeroCtx (ctxScale .zero Γ) := by
  induction Γ with
  | nil => exact .nil
  | cons hd tl ih =>
    rcases hd with ⟨g, A⟩
    simp only [ctxScale_cons, Grade.zero_mul]
    exact .cons ih

private theorem ctxScale_one (Γ : QCtx) : ctxScale .one Γ = Γ := by
  induction Γ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨g, A⟩
    simp only [ctxScale_cons, Grade.one_mul, ih]

private theorem ctxScale_mul (q1 q2 : Grade) (Γ : QCtx) :
    ctxScale q1 (ctxScale q2 Γ) = ctxScale (Grade.mul q1 q2) Γ := by
  induction Γ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨g, A⟩
    simp only [ctxScale_cons, Grade.mul_assoc, ih]

private theorem ctxScale_split (q : Grade) {Γ Γ1 Γ2 : QCtx} (h : CtxSplit Γ Γ1 Γ2) :
    CtxSplit (ctxScale q Γ) (ctxScale q Γ1) (ctxScale q Γ2) := by
  induction h with
  | nil => exact .nil
  | cons _ ih =>
    simp only [ctxScale_cons, Grade.left_distrib]
    exact .cons ih

private theorem ctxScale_add (q1 q2 : Grade) (Γ : QCtx) :
    CtxSplit (ctxScale (Grade.add q1 q2) Γ) (ctxScale q1 Γ) (ctxScale q2 Γ) := by
  induction Γ with
  | nil => exact .nil
  | cons hd tl ih =>
    rcases hd with ⟨g, A⟩
    simp only [ctxScale_cons]
    have hDist : Grade.mul (Grade.add q1 q2) g = Grade.add (Grade.mul q1 g) (Grade.mul q2 g) := by
      rw [Grade.mul_comm, Grade.left_distrib, Grade.mul_comm g q1, Grade.mul_comm g q2]
    rw [hDist]
    exact .cons ih

private theorem zeroCtx_append {Γ1 Γ2 : QCtx} (h1 : ZeroCtx Γ1) (h2 : ZeroCtx Γ2) :
    ZeroCtx (Γ1 ++ Γ2) := by
  induction h1 with
  | nil => exact h2
  | cons _ ih => exact .cons ih

private theorem zeroCtx_split_append {Γ1 Γ2 : QCtx} (h : ZeroCtx (Γ1 ++ Γ2)) :
    ZeroCtx Γ1 ∧ ZeroCtx Γ2 := by
  induction Γ1 with
  | nil => exact ⟨.nil, h⟩
  | cons hd tl ih =>
    cases h with
    | cons hRest =>
      have ⟨h1, h2⟩ := ih hRest
      exact ⟨.cons h1, h2⟩

private theorem ctxSplit_append {ΓL ΓL1 ΓL2 ΓR ΓR1 ΓR2 : QCtx}
    (hL : CtxSplit ΓL ΓL1 ΓL2) (hR : CtxSplit ΓR ΓR1 ΓR2) :
    CtxSplit (ΓL ++ ΓR) (ΓL1 ++ ΓR1) (ΓL2 ++ ΓR2) := by
  induction hL with
  | nil => exact hR
  | cons _ ih => exact .cons ih

private theorem ctxSplit_lengths {Γ Γ1 Γ2 : QCtx} (h : CtxSplit Γ Γ1 Γ2) :
    Γ.length = Γ1.length ∧ Γ.length = Γ2.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ ih => exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩

private theorem ctxSplit_zero_left {Γ Γ1 Γ2 : QCtx}
    (h : CtxSplit Γ Γ1 Γ2) (hz : ZeroCtx Γ1) : Γ = Γ2 := by
  induction h with
  | nil => rfl
  | cons _ ih =>
    cases hz with
    | cons hz' =>
      simp only [Grade.zero_add]
      rw [ih hz']

private theorem ctxSplit_zero_right {Γ Γ1 Γ2 : QCtx}
    (h : CtxSplit Γ Γ1 Γ2) (hz : ZeroCtx Γ2) : Γ = Γ1 := by
  induction h with
  | nil => rfl
  | cons _ ih =>
    cases hz with
    | cons hz' =>
      simp only [Grade.add_zero]
      rw [ih hz']

private theorem ctxSplit_zero_both {Γ Γ1 Γ2 : QCtx}
    (h : CtxSplit Γ Γ1 Γ2) (hz1 : ZeroCtx Γ1) (hz2 : ZeroCtx Γ2) : ZeroCtx Γ := by
  rw [ctxSplit_zero_left h hz1]
  exact hz2

private theorem ctxSub_refl (Γ : QCtx) : CtxSub Γ Γ := by
  induction Γ with
  | nil => exact .nil
  | cons hd tl ih => exact .cons (Grade.subUsage_refl hd.1) ih

private theorem ctxSub_append {ΓL1 ΓL2 ΓR1 ΓR2 : QCtx}
    (hL : CtxSub ΓL1 ΓL2) (hR : CtxSub ΓR1 ΓR2) :
    CtxSub (ΓL1 ++ ΓR1) (ΓL2 ++ ΓR2) := by
  induction hL with
  | nil => exact hR
  | cons hSub _ ih => exact .cons hSub ih

private theorem ctxSub_scale {q1 q2 : Grade} (hq : Grade.subUsage q1 q2 = true) (Γ : QCtx) :
    CtxSub (ctxScale q1 Γ) (ctxScale q2 Γ) := by
  induction Γ with
  | nil => exact .nil
  | cons hd tl ih =>
    rcases hd with ⟨g, A⟩
    simp only [ctxScale_cons]
    exact .cons (Grade.mul_mono hq (Grade.subUsage_refl g)) ih

private theorem ctxSub_split_exists {Γ1 Γ2 Δ1 Δ2 Δ : QCtx}
    (hSub1 : CtxSub Γ1 Δ1) (hSub2 : CtxSub Γ2 Δ2) (hSplit : CtxSplit Δ Δ1 Δ2) :
    ∃ Γ, CtxSplit Γ Γ1 Γ2 ∧ CtxSub Γ Δ := by
  induction hSplit generalizing Γ1 Γ2 with
  | nil =>
    cases hSub1
    cases hSub2
    exact ⟨[], .nil, .nil⟩
  | cons _ ih =>
    cases hSub1 with
    | cons hs1 hSub1' =>
      cases hSub2 with
      | cons hs2 hSub2' =>
        obtain ⟨Γ', hSp', hSub'⟩ := ih hSub1' hSub2'
        exact ⟨_, .cons hSp', .cons (Grade.add_mono hs1 hs2) hSub'⟩

/-- Rearranges `Γ = (q1 + q2) * Γ1 + (Γ2_1 + Γ2_2)` into `Γ = (q1 * Γ1 + Γ2_1) + (q2 * Γ1 + Γ2_2)`. -/
private theorem ctxSplit_reassoc_pair {Γ Γ1 Γ2 Γ2a Γ2b : QCtx} {q1 q2 : Grade}
    (hMain : CtxSplit Γ (ctxScale (Grade.add q1 q2) Γ1) Γ2)
    (hSub : CtxSplit Γ2 Γ2a Γ2b) :
    ∃ Γa Γb,
      CtxSplit Γa (ctxScale q1 Γ1) Γ2a ∧
      CtxSplit Γb (ctxScale q2 Γ1) Γ2b ∧
      CtxSplit Γ Γa Γb := by
  induction hSub generalizing Γ Γ1 with
  | nil =>
    cases Γ1 with
    | nil =>
      cases hMain
      exact ⟨[], [], .nil, .nil, .nil⟩
    | cons _ _ => cases hMain
  | @cons g2a g2b A _ _ _ _ ih =>
    cases Γ1 with
    | nil => cases hMain
    | cons p tl1 =>
      rcases p with ⟨g, A1⟩
      simp only [ctxScale_cons] at hMain
      cases hMain with
      | cons hMain' =>
        obtain ⟨Γa', Γb', ha, hb, hab⟩ := ih hMain'
        refine ⟨(Grade.add (Grade.mul q1 g) g2a, A) :: Γa',
                (Grade.add (Grade.mul q2 g) g2b, A) :: Γb',
                .cons ha, .cons hb, ?_⟩
        have hEq :
            Grade.add (Grade.mul (Grade.add q1 q2) g) (Grade.add g2a g2b) =
            Grade.add (Grade.add (Grade.mul q1 g) g2a) (Grade.add (Grade.mul q2 g) g2b) := by
          have hDist :
              Grade.mul (Grade.add q1 q2) g = Grade.add (Grade.mul q1 g) (Grade.mul q2 g) := by
            rw [Grade.mul_comm, Grade.left_distrib, Grade.mul_comm g q1, Grade.mul_comm g q2]
          rw [hDist]
          rw [Grade.add_assoc, ← Grade.add_assoc (Grade.mul q2 g), Grade.add_comm (Grade.mul q2 g),
              Grade.add_assoc, ← Grade.add_assoc]
        rw [hEq]
        exact .cons hab

/-- Rearranges `Γ = (q1 + r * q2) * Γ1 + (Γ2a + r * Γ2b)` into
    `Γ = (q1 * Γ1 + Γ2a) + r * (q2 * Γ1 + Γ2b)`. -/
private theorem ctxSplit_reassoc_app {Γ Γ1 Γ2 Γ2a Γ2b : QCtx} {q1 q2 r : Grade}
    (hMain : CtxSplit Γ (ctxScale (Grade.add q1 (Grade.mul r q2)) Γ1) Γ2)
    (hSub : CtxSplit Γ2 Γ2a (ctxScale r Γ2b)) :
    ∃ Γa Γb,
      CtxSplit Γa (ctxScale q1 Γ1) Γ2a ∧
      CtxSplit Γb (ctxScale q2 Γ1) Γ2b ∧
      CtxSplit Γ Γa (ctxScale r Γb) := by
  induction Γ2b generalizing Γ Γ1 Γ2 Γ2a with
  | nil =>
    cases hSub
    cases Γ1 with
    | nil =>
      cases hMain
      exact ⟨[], [], .nil, .nil, .nil⟩
    | cons _ _ => cases hMain
  | cons pb tlb ih =>
    rcases pb with ⟨gb, Ab⟩
    simp only [ctxScale_cons] at hSub
    cases hSub with
    | @cons g2a _ _ _ _ _ hSub' =>
      cases Γ1 with
      | nil => cases hMain
      | cons p1 tl1 =>
        rcases p1 with ⟨g1, A1⟩
        simp only [ctxScale_cons] at hMain
        cases hMain with
        | cons hMain' =>
          obtain ⟨Γa', Γb', ha, hb, hab⟩ := ih hMain' hSub'
          refine ⟨(Grade.add (Grade.mul q1 g1) g2a, Ab) :: Γa',
                  (Grade.add (Grade.mul q2 g1) gb, Ab) :: Γb',
                  .cons ha, .cons hb, ?_⟩
          simp only [ctxScale_cons]
          have hEq :
              Grade.add (Grade.mul (Grade.add q1 (Grade.mul r q2)) g1)
                (Grade.add g2a (Grade.mul r gb)) =
              Grade.add (Grade.add (Grade.mul q1 g1) g2a)
                (Grade.mul r (Grade.add (Grade.mul q2 g1) gb)) := by
            have hDist1 :
                Grade.mul (Grade.add q1 (Grade.mul r q2)) g1 =
                Grade.add (Grade.mul q1 g1) (Grade.mul r (Grade.mul q2 g1)) := by
              rw [Grade.mul_comm, Grade.left_distrib, Grade.mul_comm g1 q1,
                  Grade.mul_comm g1 (Grade.mul r q2), Grade.mul_assoc]
            rw [hDist1, Grade.left_distrib]
            rw [Grade.add_assoc, ← Grade.add_assoc (Grade.mul r (Grade.mul q2 g1)),
                Grade.add_comm (Grade.mul r (Grade.mul q2 g1)), Grade.add_assoc, ← Grade.add_assoc]
          rw [hEq]
          exact .cons hab

/-- Rearranges `Γ = (r * q1 + q2) * Γ1 + (r * Γ2a + Γ2b)` into
    `Γ = r * (q1 * Γ1 + Γ2a) + (q2 * Γ1 + Γ2b)`. -/
private theorem ctxSplit_reassoc_let {Γ Γ1 Γ2 Γ2a Γ2b : QCtx} {q1 q2 r : Grade}
    (hMain : CtxSplit Γ (ctxScale (Grade.add (Grade.mul r q1) q2) Γ1) Γ2)
    (hSub : CtxSplit Γ2 (ctxScale r Γ2a) Γ2b) :
    ∃ Γa Γb,
      CtxSplit Γa (ctxScale q1 Γ1) Γ2a ∧
      CtxSplit Γb (ctxScale q2 Γ1) Γ2b ∧
      CtxSplit Γ (ctxScale r Γa) Γb := by
  induction Γ2a generalizing Γ Γ1 Γ2 Γ2b with
  | nil =>
    cases hSub
    cases Γ1 with
    | nil =>
      cases hMain
      exact ⟨[], [], .nil, .nil, .nil⟩
    | cons _ _ => cases hMain
  | cons pa tla ih =>
    rcases pa with ⟨ga, Aa⟩
    simp only [ctxScale_cons] at hSub
    cases hSub with
    | @cons _ g2b _ _ _ _ hSub' =>
      cases Γ1 with
      | nil => cases hMain
      | cons p1 tl1 =>
        rcases p1 with ⟨g1, A1⟩
        simp only [ctxScale_cons] at hMain
        cases hMain with
        | cons hMain' =>
          obtain ⟨Γa', Γb', ha, hb, hab⟩ := ih hMain' hSub'
          refine ⟨(Grade.add (Grade.mul q1 g1) ga, Aa) :: Γa',
                  (Grade.add (Grade.mul q2 g1) g2b, Aa) :: Γb',
                  .cons ha, .cons hb, ?_⟩
          simp only [ctxScale_cons]
          have hEq :
              Grade.add (Grade.mul (Grade.add (Grade.mul r q1) q2) g1)
                (Grade.add (Grade.mul r ga) g2b) =
              Grade.add (Grade.mul r (Grade.add (Grade.mul q1 g1) ga))
                (Grade.add (Grade.mul q2 g1) g2b) := by
            have hDist1 :
                Grade.mul (Grade.add (Grade.mul r q1) q2) g1 =
                Grade.add (Grade.mul r (Grade.mul q1 g1)) (Grade.mul q2 g1) := by
              rw [Grade.mul_comm, Grade.left_distrib, Grade.mul_comm g1 (Grade.mul r q1),
                  Grade.mul_assoc, Grade.mul_comm g1 q2]
            rw [hDist1, Grade.left_distrib]
            rw [Grade.add_assoc, ← Grade.add_assoc (Grade.mul q2 g1),
                Grade.add_comm (Grade.mul q2 g1), Grade.add_assoc, ← Grade.add_assoc]
          rw [hEq]
          exact .cons hab

/-! ### Decomposition of Split & Sub-Usage Across `ΓL ++ (q, A) :: ΓR` -/

private theorem ctxSplit_decompose_mid {ΓL ΓR Δ1 Δ2 : QCtx} {q : Grade} {A : Ty}
    (h : CtxSplit (ΓL ++ (q, A) :: ΓR) Δ1 Δ2) :
    ∃ ΓL1 ΓL2 q1 q2 ΓR1 ΓR2,
      Δ1 = ΓL1 ++ (q1, A) :: ΓR1 ∧
      Δ2 = ΓL2 ++ (q2, A) :: ΓR2 ∧
      ΓL1.length = ΓL.length ∧
      ΓL2.length = ΓL.length ∧
      q = Grade.add q1 q2 ∧
      CtxSplit ΓL ΓL1 ΓL2 ∧
      CtxSplit ΓR ΓR1 ΓR2 := by
  induction ΓL generalizing Δ1 Δ2 with
  | nil =>
    cases h with
    | cons hR =>
      exact ⟨[], [], _, _, _, _, rfl, rfl, rfl, rfl, rfl, .nil, hR⟩
  | cons hd tl ih =>
    cases h with
    | cons hTail =>
      obtain ⟨ΓL1, ΓL2, q1, q2, ΓR1, ΓR2, h1, h2, hl1, hl2, hq, hL, hR⟩ := ih hTail
      refine ⟨_ :: ΓL1, _ :: ΓL2, q1, q2, ΓR1, ΓR2,
              by simp [h1], by simp [h2],
              by simp [hl1], by simp [hl2], hq, .cons hL, hR⟩

private theorem ctxScale_decompose_mid {r : Grade} {ΓL2 ΓR2 Δ : QCtx} {q2s : Grade} {A : Ty}
    (hEq : ctxScale r Δ = ΓL2 ++ (q2s, A) :: ΓR2) :
    ∃ ΓL ΓR q2,
      Δ = ΓL ++ (q2, A) :: ΓR ∧
      ΓL.length = ΓL2.length ∧
      ΓL2 = ctxScale r ΓL ∧
      q2s = Grade.mul r q2 ∧
      ΓR2 = ctxScale r ΓR := by
  induction ΓL2 generalizing Δ with
  | nil =>
    cases Δ with
    | nil => cases hEq
    | cons p tl =>
      rcases p with ⟨g, B⟩
      simp only [ctxScale_cons, List.nil_append] at hEq
      injection hEq with hHead hTail
      injection hHead with hq hTy
      subst hTy
      exact ⟨[], tl, g, rfl, rfl, rfl, hq.symm, hTail.symm⟩
  | cons hd tl ih =>
    cases Δ with
    | nil => cases hEq
    | cons p tlΔ =>
      rcases p with ⟨g, B⟩
      simp only [ctxScale_cons, List.cons_append] at hEq
      injection hEq with hHead hTail
      obtain ⟨ΓL', ΓR', q2, hΔ, hLen, hL, hq, hR⟩ := ih hTail
      refine ⟨(g, B) :: ΓL', ΓR', q2, by simp [hΔ], by simp [hLen], ?_, hq, hR⟩
      simp [ctxScale_cons, hHead, hL]

private theorem ctxSub_decompose_mid {ΓL ΓR Δ : QCtx} {q : Grade} {A : Ty}
    (h : CtxSub Δ (ΓL ++ (q, A) :: ΓR)) :
    ∃ ΓL' ΓR' q',
      Δ = ΓL' ++ (q', A) :: ΓR' ∧
      ΓL'.length = ΓL.length ∧
      CtxSub ΓL' ΓL ∧
      Grade.subUsage q' q = true ∧
      CtxSub ΓR' ΓR := by
  induction ΓL generalizing Δ with
  | nil =>
    cases h with
    | cons hq hR =>
      exact ⟨[], _, _, rfl, rfl, .nil, hq, hR⟩
  | cons hd tl ih =>
    cases h with
    | cons hHd hTl =>
      obtain ⟨ΓL', ΓR', q', hΔ, hLen, hL, hq, hR⟩ := ih hTl
      exact ⟨_ :: ΓL', ΓR', q', by simp [hΔ], by simp [hLen], .cons hHd hL, hq, hR⟩

private theorem varCtx_insert_zero {ΓL ΓR : QCtx} {i : Nat} {A B : Ty}
    (h : VarCtx (ΓL ++ ΓR) i A) :
    VarCtx (ΓL ++ (.zero, B) :: ΓR) (if i < ΓL.length then i else i + 1) A := by
  induction ΓL generalizing i with
  | nil =>
    simp only [List.length_nil, Nat.not_lt_zero, ↓reduceIte, List.nil_append]
    exact .there h
  | cons hd tl ih =>
    cases h with
    | here hz =>
      simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceIte, List.cons_append]
      have ⟨hz1, hz2⟩ := zeroCtx_split_append hz
      exact .here (zeroCtx_append hz1 (.cons hz2))
    | @there k _ _ _ hTl =>
      simp only [List.length_cons, List.cons_append]
      have hRec := ih hTl
      by_cases hlt : k < tl.length
      · have hlt' : k + 1 < tl.length + 1 := Nat.succ_lt_succ hlt
        simp only [hlt, ↓reduceIte] at hRec
        simp only [hlt', ↓reduceIte]
        exact .there hRec
      · have hlt' : ¬ (k + 1 < tl.length + 1) := fun hc => hlt (Nat.lt_of_succ_lt_succ hc)
        simp only [hlt, ↓reduceIte] at hRec
        simp only [hlt', ↓reduceIte]
        exact .there hRec

private theorem ctxSplit_insert_zero {ΓL ΓL1 ΓL2 ΓR ΓR1 ΓR2 : QCtx} {B : Ty}
    (hL : CtxSplit ΓL ΓL1 ΓL2) (hR : CtxSplit ΓR ΓR1 ΓR2) :
    CtxSplit (ΓL ++ (.zero, B) :: ΓR)
             (ΓL1 ++ (.zero, B) :: ΓR1)
             (ΓL2 ++ (.zero, B) :: ΓR2) :=
  ctxSplit_append hL (CtxSplit.cons (g1 := .zero) (g2 := .zero) (A := B) hR)

private theorem ctxSplit_decompose_at {ΓL ΓR Δ1 Δ2 : QCtx}
    (h : CtxSplit (ΓL ++ ΓR) Δ1 Δ2) :
    ∃ ΓL1 ΓL2 ΓR1 ΓR2,
      Δ1 = ΓL1 ++ ΓR1 ∧
      Δ2 = ΓL2 ++ ΓR2 ∧
      ΓL1.length = ΓL.length ∧
      ΓL2.length = ΓL.length ∧
      CtxSplit ΓL ΓL1 ΓL2 ∧
      CtxSplit ΓR ΓR1 ΓR2 := by
  induction ΓL generalizing Δ1 Δ2 with
  | nil => exact ⟨[], [], Δ1, Δ2, rfl, rfl, rfl, rfl, .nil, h⟩
  | cons hd tl ih =>
    cases h with
    | cons hTl =>
      obtain ⟨ΓL1, ΓL2, ΓR1, ΓR2, h1, h2, hl1, hl2, hL, hR⟩ := ih hTl
      exact ⟨_ :: ΓL1, _ :: ΓL2, ΓR1, ΓR2, by simp [h1], by simp [h2],
             by simp [hl1], by simp [hl2], .cons hL, hR⟩

private theorem ctxScale_decompose_at {r : Grade} {ΓL2 ΓR2 Δ : QCtx}
    (hEq : ctxScale r Δ = ΓL2 ++ ΓR2) :
    ∃ ΓL ΓR,
      Δ = ΓL ++ ΓR ∧
      ΓL.length = ΓL2.length ∧
      ΓL2 = ctxScale r ΓL ∧
      ΓR2 = ctxScale r ΓR := by
  induction ΓL2 generalizing Δ with
  | nil => exact ⟨[], Δ, rfl, rfl, rfl, hEq.symm⟩
  | cons hd tl ih =>
    cases Δ with
    | nil => cases hEq
    | cons p tlΔ =>
      rcases p with ⟨g, B⟩
      simp only [ctxScale_cons, List.cons_append] at hEq
      injection hEq with hHd hTl
      obtain ⟨ΓL', ΓR', hΔ, hLen, hL, hR⟩ := ih hTl
      refine ⟨(g, B) :: ΓL', ΓR', by simp [hΔ], by simp [hLen], ?_, hR⟩
      simp [ctxScale_cons, hHd, hL]

private theorem ctxSub_decompose_at {ΓL ΓR Δ : QCtx}
    (h : CtxSub Δ (ΓL ++ ΓR)) :
    ∃ ΓL' ΓR',
      Δ = ΓL' ++ ΓR' ∧
      ΓL'.length = ΓL.length ∧
      CtxSub ΓL' ΓL ∧
      CtxSub ΓR' ΓR := by
  induction ΓL generalizing Δ with
  | nil => exact ⟨[], Δ, rfl, rfl, .nil, h⟩
  | cons hd tl ih =>
    cases h with
    | cons hHd hTl =>
      obtain ⟨ΓL', ΓR', hΔ, hLen, hL, hR⟩ := ih hTl
      exact ⟨_ :: ΓL', ΓR', by simp [hΔ], by simp [hLen], .cons hHd hL, hR⟩

/-! ### Grade-0 Weakening (`qtt_weakening_zero`) -/

/-- Generalized Grade-0 weakening: inserting `(.zero, W)` at arbitrary depth `ΓL.length`
    preserves `QttHasType` under `shift ΓL.length`. -/
theorem qtt_weakening_zero_at {ΓL ΓR : QCtx} {e : QTerm} {A W : Ty}
    (h : QttHasType (ΓL ++ ΓR) e A) :
    QttHasType (ΓL ++ (.zero, W) :: ΓR) (shift ΓL.length e) A := by
  generalize hCtx : ΓL ++ ΓR = Γ at h
  induction h generalizing ΓL ΓR with
  | tVar hv =>
    subst hCtx
    exact .tVar (varCtx_insert_zero hv)
  | tUnit hz =>
    subst hCtx
    have ⟨hz1, hz2⟩ := zeroCtx_split_append hz
    exact .tUnit (zeroCtx_append hz1 (.cons hz2))
  | tNat hz =>
    subst hCtx
    have ⟨hz1, hz2⟩ := zeroCtx_split_append hz
    exact .tNat (zeroCtx_append hz1 (.cons hz2))
  | tPair hSp _ _ ih1 ih2 =>
    subst hCtx
    obtain ⟨ΓL1, ΓL2, ΓR1, ΓR2, rfl, rfl, hl1, hl2, hL, hR⟩ := ctxSplit_decompose_at hSp
    have h1 := ih1 (ΓL := ΓL1) (ΓR := ΓR1) rfl
    have h2 := ih2 (ΓL := ΓL2) (ΓR := ΓR2) rfl
    rw [hl1] at h1
    rw [hl2] at h2
    exact .tPair (ctxSplit_insert_zero hL hR) h1 h2
  | tLam _ ih =>
    subst hCtx
    have hBody := ih (ΓL := (_, _) :: ΓL) (ΓR := ΓR) rfl
    exact .tLam hBody
  | @tApp _ _ _ _ _ r _ _ hSp _ _ ih1 ih2 =>
    subst hCtx
    obtain ⟨ΓL1, ΓL2s, ΓR1, ΓR2s, rfl, hScEq, hl1, hl2s, hL, hR⟩ := ctxSplit_decompose_at hSp
    obtain ⟨ΓL2, ΓR2, rfl, hl2, hEqL, hEqR⟩ := ctxScale_decompose_at hScEq
    have h1 := ih1 (ΓL := ΓL1) (ΓR := ΓR1) rfl
    have h2 := ih2 (ΓL := ΓL2) (ΓR := ΓR2) rfl
    rw [hl1] at h1
    rw [hl2, hl2s] at h2
    have hSp' :
        CtxSplit (ΓL ++ (.zero, W) :: ΓR)
                 (ΓL1 ++ (.zero, W) :: ΓR1)
                 (ctxScale r (ΓL2 ++ (.zero, W) :: ΓR2)) := by
      rw [ctxScale_append, ctxScale_cons, Grade.mul_zero, ← hEqL, ← hEqR]
      exact ctxSplit_insert_zero hL hR
    exact .tApp hSp' h1 h2
  | @tLet _ _ _ r _ _ _ _ hSp _ _ ih1 ih2 =>
    subst hCtx
    obtain ⟨ΓL1s, ΓL2, ΓR1s, ΓR2, hScEq, rfl, hl1s, hl2, hL, hR⟩ := ctxSplit_decompose_at hSp
    obtain ⟨ΓL1, ΓR1, rfl, hl1, hEqL, hEqR⟩ := ctxScale_decompose_at hScEq
    have h1 := ih1 (ΓL := ΓL1) (ΓR := ΓR1) rfl
    have h2 := ih2 (ΓL := (_, _) :: ΓL2) (ΓR := ΓR2) rfl
    rw [hl1, hl1s] at h1
    simp only [List.length_cons, hl2] at h2
    have hSp' :
        CtxSplit (ΓL ++ (.zero, W) :: ΓR)
                 (ctxScale r (ΓL1 ++ (.zero, W) :: ΓR1))
                 (ΓL2 ++ (.zero, W) :: ΓR2) := by
      rw [ctxScale_append, ctxScale_cons, Grade.mul_zero, ← hEqL, ← hEqR]
      exact ctxSplit_insert_zero hL hR
    exact .tLet hSp' h1 h2
  | tSubCtx _ hSub ih =>
    subst hCtx
    obtain ⟨ΓL', ΓR', rfl, hl', hSubL, hSubR⟩ := ctxSub_decompose_at hSub
    have hRec := ih (ΓL := ΓL') (ΓR := ΓR') rfl
    rw [hl'] at hRec
    exact .tSubCtx hRec (ctxSub_append hSubL (.cons (Grade.subUsage_refl .zero) hSubR))

/-- **Headline Theorem (`qtt_weakening_zero`):**
    Prepending an unused Grade-0 binding `(.zero, W)` preserves graded typing under `shift 0`. -/
theorem qtt_weakening_zero {Γ : QCtx} {e : QTerm} {A W : Ty}
    (h : QttHasType Γ e A) :
    QttHasType ((.zero, W) :: Γ) (shift 0 e) A :=
  qtt_weakening_zero_at (ΓL := []) (ΓR := Γ) h

/-- Repeated Grade-0 weakening prepending any `ZeroCtx` prefix `ΓL`. -/
private theorem qtt_weakening_zero_prefix {ΓL Γ : QCtx} {e : QTerm} {A : Ty}
    (hz : ZeroCtx ΓL) (h : QttHasType Γ e A) :
    QttHasType (ΓL ++ Γ) (shiftN ΓL.length e) A := by
  induction hz with
  | nil => exact h
  | cons _ ih =>
    simp only [List.length_cons, List.cons_append, shiftN]
    exact qtt_weakening_zero ih

/-! ### Variable-Context Decomposition for Substitution -/

private theorem varCtx_subst_cases {ΓL Γ2 : QCtx} {q : Grade} {A B : Ty} {i : Nat}
    (hv : VarCtx (ΓL ++ (q, A) :: Γ2) i B) :
    (i < ΓL.length ∧ q = .zero ∧ ZeroCtx Γ2 ∧
        ∀ Γ, ZeroCtx Γ → VarCtx (ΓL ++ Γ) i B) ∨
    (i = ΓL.length ∧ q = .one ∧ B = A ∧ ZeroCtx ΓL ∧ ZeroCtx Γ2) ∨
    (ΓL.length < i ∧ q = .zero ∧ ZeroCtx ΓL ∧ VarCtx (ΓL ++ Γ2) (i - 1) B) := by
  induction ΓL generalizing i with
  | nil =>
    cases hv with
    | here hz =>
      exact Or.inr (Or.inl ⟨rfl, rfl, rfl, .nil, hz⟩)
    | there hv2 =>
      exact Or.inr (Or.inr ⟨Nat.zero_lt_succ _, rfl, .nil, hv2⟩)
  | cons hd tl ih =>
    cases hv with
    | here hz =>
      have ⟨hzTl, hzRest⟩ := zeroCtx_split_append hz
      cases hzRest with
      | cons hz2 =>
        refine Or.inl ⟨Nat.zero_lt_succ _, rfl, hz2, ?_⟩
        intro Γ hzΓ
        exact .here (zeroCtx_append hzTl hzΓ)
    | @there k _ _ _ hvTl =>
      rcases ih hvTl with ⟨hlt, hq, hz2, hBuild⟩ | ⟨heq, hq, hBA, hzl, hz2⟩ | ⟨hgt, hq, hzl, hvApp⟩
      · refine Or.inl ⟨Nat.succ_lt_succ hlt, hq, hz2, ?_⟩
        intro Γ hzΓ
        exact .there (hBuild Γ hzΓ)
      · exact Or.inr (Or.inl ⟨by simp [heq], hq, hBA, .cons hzl, hz2⟩)
      · refine Or.inr (Or.inr ⟨Nat.succ_lt_succ hgt, hq, .cons hzl, ?_⟩)
        cases k with
        | zero => omega
        | succ m =>
          simp only [List.cons_append, Nat.succ_sub_one]
          exact .there hvApp

/-! ### Full Scaled-Context QTT Substitution Preservation -/

/-- Generalized QTT substitution at arbitrary De Bruijn depth `ΓL.length`. -/
theorem qtt_substitution_at {ΓL Γ Γ1 Γ2 : QCtx} {e v : QTerm} {q : Grade} {A B : Ty}
    (hBody : QttHasType (ΓL ++ (q, A) :: Γ2) e B)
    (hVal : QttHasType Γ1 v A)
    (hSplit : CtxSplit Γ (ctxScale q Γ1) Γ2) :
    QttHasType (ΓL ++ Γ) (substAt ΓL.length v e) B := by
  generalize hCtx : ΓL ++ (q, A) :: Γ2 = Γall at hBody
  induction hBody generalizing ΓL Γ Γ2 q with
  | @tVar _ idx _ hv =>
    subst hCtx
    rcases varCtx_subst_cases hv with
      ⟨hlt, hq, hz2, hBuild⟩ |
      ⟨heq, hq, hBA, hzl, hz2⟩ |
      ⟨hgt, hq, hzl, hvApp⟩
    · subst hq
      have hzΓ : ZeroCtx Γ := ctxSplit_zero_both hSplit (ctxScale_zero Γ1) hz2
      simp only [substAt, hlt, ↓reduceIte]
      exact .tVar (hBuild Γ hzΓ)
    · subst hq; subst hBA; subst heq
      rw [ctxScale_one] at hSplit
      have hΓEq : Γ = Γ1 := ctxSplit_zero_right hSplit hz2
      subst hΓEq
      simp only [substAt, Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true]
      exact qtt_weakening_zero_prefix hzl hVal
    · subst hq
      have hΓEq : Γ = Γ2 := ctxSplit_zero_left hSplit (ctxScale_zero Γ1)
      subst hΓEq
      have hNotLt : ¬ idx < ΓL.length := by omega
      have hNe : (idx == ΓL.length) = false := by
        simp only [beq_eq_false_iff_ne]
        omega
      simp only [substAt, hNotLt, ↓reduceIte, hNe]
      exact .tVar hvApp
  | tUnit hz =>
    subst hCtx
    have ⟨hzl, hzRest⟩ := zeroCtx_split_append hz
    cases hzRest with
    | cons hz2 =>
      have hzΓ : ZeroCtx Γ := ctxSplit_zero_both hSplit (ctxScale_zero Γ1) hz2
      exact .tUnit (zeroCtx_append hzl hzΓ)
  | tNat hz =>
    subst hCtx
    have ⟨hzl, hzRest⟩ := zeroCtx_split_append hz
    cases hzRest with
    | cons hz2 =>
      have hzΓ : ZeroCtx Γ := ctxSplit_zero_both hSplit (ctxScale_zero Γ1) hz2
      exact .tNat (zeroCtx_append hzl hzΓ)
  | tPair hSp _ _ ih1 ih2 =>
    subst hCtx
    obtain ⟨ΓL1, ΓL2, q1, q2, Γ2a, Γ2b, rfl, rfl, hl1, hl2, hq, hSpL, hSpR⟩ :=
      ctxSplit_decompose_mid hSp
    subst hq
    obtain ⟨Γa, Γb, ha, hb, hab⟩ := ctxSplit_reassoc_pair hSplit hSpR
    have h1 := ih1 ha rfl
    have h2 := ih2 hb rfl
    rw [hl1] at h1
    rw [hl2] at h2
    exact .tPair (ctxSplit_append hSpL hab) h1 h2
  | tLam _ ih =>
    subst hCtx
    have hRec := ih (ΓL := (_, _) :: ΓL) hSplit rfl
    exact .tLam hRec
  | @tApp _ _ _ _ _ r _ _ hSp _ _ ih1 ih2 =>
    subst hCtx
    obtain ⟨ΓL1, ΓL2s, q1, q2s, Γ2a, Γ2bs, rfl, hScEq, hl1, hl2s, hq, hSpL, hSpR⟩ :=
      ctxSplit_decompose_mid hSp
    obtain ⟨ΓL2, Γ2b, q2, rfl, hl2, hEqL, hq2s, hEqR⟩ := ctxScale_decompose_mid hScEq
    subst hq; subst hq2s; subst hEqL; subst hEqR
    obtain ⟨Γa, Γb, ha, hb, hab⟩ := ctxSplit_reassoc_app hSplit hSpR
    have h1 := ih1 ha rfl
    have h2 := ih2 hb rfl
    rw [hl1] at h1
    rw [hl2, hl2s] at h2
    have hSp' : CtxSplit (ΓL ++ Γ) (ΓL1 ++ Γa) (ctxScale r (ΓL2 ++ Γb)) := by
      rw [ctxScale_append]
      exact ctxSplit_append hSpL hab
    exact .tApp hSp' h1 h2
  | @tLet _ _ _ r _ _ _ _ hSp _ _ ih1 ih2 =>
    subst hCtx
    obtain ⟨ΓL1s, ΓL2, q1s, q2, Γ2as, Γ2b, hScEq, rfl, hl1s, hl2, hq, hSpL, hSpR⟩ :=
      ctxSplit_decompose_mid hSp
    obtain ⟨ΓL1, Γ2a, q1, rfl, hl1, hEqL, hq1s, hEqR⟩ := ctxScale_decompose_mid hScEq
    subst hq; subst hq1s; subst hEqL; subst hEqR
    obtain ⟨Γa, Γb, ha, hb, hab⟩ := ctxSplit_reassoc_let hSplit hSpR
    have h1 := ih1 ha rfl
    have h2 := ih2 (ΓL := (_, _) :: ΓL2) hb rfl
    rw [hl1, hl1s] at h1
    simp only [List.length_cons, hl2] at h2
    have hSp' : CtxSplit (ΓL ++ Γ) (ctxScale r (ΓL1 ++ Γa)) (ΓL2 ++ Γb) := by
      rw [ctxScale_append]
      exact ctxSplit_append hSpL hab
    exact .tLet hSp' h1 h2
  | tSubCtx _ hSub ih =>
    subst hCtx
    obtain ⟨ΓL', Γ2', q', rfl, hl', hSubL, hSubQ, hSubR⟩ := ctxSub_decompose_mid hSub
    obtain ⟨Γ', hSp', hSubΓ⟩ :=
      ctxSub_split_exists (ctxSub_scale hSubQ Γ1) hSubR hSplit
    have hRec := ih hSp' rfl
    rw [hl'] at hRec
    exact .tSubCtx hRec (ctxSub_append hSubL hSubΓ)

/-- **Headline Theorem (`qtt_substitution_preserves_grades`):**
    Substituting a term `v : A` typed under `Γ1` into a term `e : B` typed under
    `(q, A) :: Γ2` produces a well-typed term `subst0 v e : B` under the exact
    semiring-combined context `Γ = q * Γ1 + Γ2`. -/
theorem qtt_substitution_preserves_grades {Γ Γ1 Γ2 : QCtx} {e v : QTerm} {q : Grade} {A B : Ty}
    (hBody : QttHasType ((q, A) :: Γ2) e B)
    (hVal : QttHasType Γ1 v A)
    (hSplit : CtxSplit Γ (ctxScale q Γ1) Γ2) :
    QttHasType Γ (subst0 v e) B :=
  qtt_substitution_at (ΓL := []) hBody hVal hSplit

/-! ### Negative QTT Soundness Counter-Proofs (Non-Vacuity Guarantees) -/

private theorem inv_var0_grade {g : Grade} {A B : Ty}
    (h : QttHasType [(g, A)] (.var 0) B) :
    Grade.subUsage .one g = true := by
  generalize hG : [(g, A)] = Γ at h
  generalize hE : QTerm.var 0 = e at h
  induction h generalizing g with
  | tVar hv =>
    subst hG
    injection hE with hi
    subst hi
    cases hv
    rfl
  | tSubCtx _ hSub ih =>
    subst hG
    cases hSub with
    | cons hq hNil =>
      cases hNil
      exact Grade.subUsage_trans (ih rfl hE) hq
  | tUnit _ | tNat _ | tPair _ _ _ | tLam _ | tApp _ _ _ | tLet _ _ _ =>
    cases hE

private theorem inv_unit_grade {g : Grade} {A : Ty}
    (h : QttHasType [(g, A)] .unit .unit) :
    Grade.subUsage .zero g = true := by
  generalize hG : [(g, A)] = Γ at h
  generalize hE : QTerm.unit = e at h
  generalize hT : Ty.unit = T at h
  induction h generalizing g with
  | tUnit hz =>
    subst hG
    cases hz
    rfl
  | tSubCtx _ hSub ih =>
    subst hG
    cases hSub with
    | cons hq hNil =>
      cases hNil
      exact Grade.subUsage_trans (ih rfl hE hT) hq
  | tVar _ | tNat _ | tPair _ _ _ | tLam _ | tApp _ _ _ | tLet _ _ _ =>
    cases hE

private theorem inv_pair_var0_grade {g : Grade} {A B C : Ty}
    (h : QttHasType [(g, A)] (.pair (.var 0) (.var 0)) (.pair B C)) :
    Grade.subUsage .rel g = true := by
  generalize hG : [(g, A)] = Γ at h
  generalize hE : QTerm.pair (.var 0) (.var 0) = e at h
  generalize hT : Ty.pair B C = T at h
  induction h generalizing g with
  | tPair hSp h1 h2 =>
    subst hG
    injection hE with he1 he2
    injection hT with ht1 ht2
    subst he1; subst he2; subst ht1; subst ht2
    cases hSp with
    | cons hNil =>
      cases hNil
      have hSub1 := inv_var0_grade h1
      have hSub2 := inv_var0_grade h2
      exact Grade.add_mono hSub1 hSub2
  | tSubCtx _ hSub ih =>
    subst hG
    cases hSub with
    | cons hq hNil =>
      cases hNil
      exact Grade.subUsage_trans (ih rfl hE hT) hq
  | tVar _ | tUnit _ | tNat _ | tLam _ | tApp _ _ _ | tLet _ _ _ =>
    cases hE

/-- A Grade-0 (erased) variable CANNOT be used at runtime (`0` non-promotability). -/
theorem qtt_no_grade_zero_use (A : Ty) :
    ¬ QttHasType [(.zero, A)] (.var 0) A := by
  intro h
  have hSub := inv_var0_grade h
  have hImpossible := Grade.qtt_zero_non_promotable .one (by decide)
  rw [hImpossible] at hSub
  cases hSub

/-- A linear Grade-1 variable CANNOT be silently dropped (`drop_only_when_zero_allowed`). -/
theorem qtt_no_linear_drop (A : Ty) :
    ¬ QttHasType [(.one, A)] .unit .unit := by
  intro h
  have hSub := inv_unit_grade h
  cases hSub

/-- A linear Grade-1 variable CANNOT be duplicated into a pair `(x, x)` (`1 + 1 = Rel ≰ 1`). -/
theorem qtt_no_linear_duplication (A : Ty) :
    ¬ QttHasType [(.one, A)] (.pair (.var 0) (.var 0)) (.pair A A) := by
  intro h
  have hSub := inv_pair_var0_grade h
  cases hSub

end SemanticZoom.QttSplitting
