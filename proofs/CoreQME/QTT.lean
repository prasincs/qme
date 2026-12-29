/-!
# Core-QME QTT 5-Point Semiring `{0, 1, Aff, Rel, omega}`

Formalizes `specs/core_qme_calculus.md` §2 (`ADR-002`):
- Exact interval semantics over `Nat`:
  `0 = {0}`, `1 = {1}`, `Aff = {0, 1}`, `Rel = {n | 1 ≤ n}`, `omega = Nat`.
- Commutative semiring laws for `+` and `*`.
- Sub-usaging partial order (`demand ≤ supply ↔ [[demand]] ⊆ [[supply]]`).
- Non-promotability of Grade `0` (`d ≠ 0 → ¬(d ≤ 0)`).
-/

namespace CoreQME.QTT

/-- Usage grades in the Core-QME 5-point QTT semiring. -/
inductive Grade where
  | zero
  | one
  | aff
  | rel
  | omega
  deriving DecidableEq, Repr

namespace Grade

/-- Exact interval denotation `[[q]] ⊆ Nat` (`specs/core_qme_calculus.md` §2). -/
def contains : Grade → Nat → Prop
  | .zero, n  => n = 0
  | .one, n   => n = 1
  | .aff, n   => n = 0 ∨ n = 1
  | .rel, n   => 1 ≤ n
  | .omega, _ => True

/-- Semiring addition (`+`, context splitting / joining), matching §2.1 Cayley table. -/
def add : Grade → Grade → Grade
  | .zero, g      => g
  | g, .zero      => g
  | .one, _       => .rel
  | _, .one       => .rel
  | .rel, _       => .rel
  | _, .rel       => .rel
  | .aff, .aff    => .omega
  | .aff, .omega  => .omega
  | .omega, .aff  => .omega
  | .omega, .omega => .omega

/-- Semiring multiplication (`*`, grade scaling / substitution), matching §2.2 Cayley table. -/
def mul : Grade → Grade → Grade
  | .zero, _      => .zero
  | _, .zero      => .zero
  | .one, g       => g
  | g, .one       => g
  | .aff, .aff    => .aff
  | .aff, .rel    => .omega
  | .rel, .aff    => .omega
  | .rel, .rel    => .rel
  | .omega, _     => .omega
  | _, .omega     => .omega

/-- Sub-usaging partial order (`demand ≤ supply`, §2.3):
    `true` iff a context supplying `supply` satisfies a term demanding `demand`. -/
def subUsage (demand supply : Grade) : Bool :=
  match demand, supply with
  | .zero, .zero   => true
  | .zero, .aff    => true
  | .zero, .omega  => true
  | .one, .one     => true
  | .one, .aff     => true
  | .one, .rel     => true
  | .one, .omega   => true
  | .aff, .aff     => true
  | .aff, .omega   => true
  | .rel, .rel     => true
  | .rel, .omega   => true
  | .omega, .omega => true
  | _, _           => false

def isErased : Grade → Bool
  | .zero => true
  | _     => false

def isRuntime (g : Grade) : Bool := !g.isErased

/-! ### Commutative Semiring Laws -/

theorem zero_add (a : Grade) : add .zero a = a := by
  cases a <;> rfl

theorem add_zero (a : Grade) : add a .zero = a := by
  cases a <;> rfl

theorem add_comm (a b : Grade) : add a b = add b a := by
  cases a <;> cases b <;> rfl

theorem add_assoc (a b c : Grade) : add (add a b) c = add a (add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem one_mul (a : Grade) : mul .one a = a := by
  cases a <;> rfl

theorem mul_one (a : Grade) : mul a .one = a := by
  cases a <;> rfl

theorem zero_mul (a : Grade) : mul .zero a = .zero := by
  cases a <;> rfl

theorem mul_zero (a : Grade) : mul a .zero = .zero := by
  cases a <;> rfl

theorem mul_comm (a b : Grade) : mul a b = mul b a := by
  cases a <;> cases b <;> rfl

theorem mul_assoc (a b c : Grade) : mul (mul a b) c = mul a (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem left_distrib (a b c : Grade) : mul a (add b c) = add (mul a b) (mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem right_distrib (a b c : Grade) : mul (add a b) c = add (mul a c) (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Packaged commutative semiring laws (`specs/core_qme_calculus.md` §7.1). -/
theorem qtt_semiring_laws :
    (∀ a, add .zero a = a ∧ add a .zero = a) ∧
    (∀ a b, add a b = add b a) ∧
    (∀ a b c, add (add a b) c = add a (add b c)) ∧
    (∀ a, mul .one a = a ∧ mul a .one = a) ∧
    (∀ a, mul .zero a = .zero ∧ mul a .zero = .zero) ∧
    (∀ a b, mul a b = mul b a) ∧
    (∀ a b c, mul (mul a b) c = mul a (mul b c)) ∧
    (∀ a b c, mul a (add b c) = add (mul a b) (mul a c)) ∧
    (∀ a b c, mul (add a b) c = add (mul a c) (mul b c)) := by
  refine ⟨fun a => ⟨zero_add a, add_zero a⟩, add_comm, add_assoc,
          fun a => ⟨one_mul a, mul_one a⟩, fun a => ⟨zero_mul a, mul_zero a⟩,
          mul_comm, mul_assoc, left_distrib, right_distrib⟩

/-! ### Key ADR-002 Edge-Case Identities -/

theorem one_add_omega_eq_rel : add .one .omega = .rel := rfl
theorem aff_add_aff_eq_omega : add .aff .aff = .omega := rfl
theorem aff_mul_rel_eq_omega : mul .aff .rel = .omega := rfl

/-! ### Sub-Usage Partial Order & Interval Characterization -/

theorem subUsage_refl (a : Grade) : subUsage a a = true := by
  cases a <;> rfl

theorem subUsage_antisymm {a b : Grade}
    (h1 : subUsage a b = true) (h2 : subUsage b a = true) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [subUsage] at h1 h2)

theorem subUsage_trans {a b c : Grade}
    (h1 : subUsage a b = true) (h2 : subUsage b c = true) : subUsage a c = true := by
  cases a <;> cases b <;> cases c <;> first | rfl | (simp [subUsage] at h1 h2)

theorem add_mono {a1 a2 b1 b2 : Grade}
    (ha : subUsage a1 a2 = true) (hb : subUsage b1 b2 = true) :
    subUsage (add a1 b1) (add a2 b2) = true := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> first | rfl | (simp [subUsage] at ha hb)

theorem mul_mono {a1 a2 b1 b2 : Grade}
    (ha : subUsage a1 a2 = true) (hb : subUsage b1 b2 = true) :
    subUsage (mul a1 b1) (mul a2 b2) = true := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> first | rfl | (simp [subUsage] at ha hb)

/-- Exact equivalence between syntactic sub-usaging and interval subset `[[d]] ⊆ [[s]]`. -/
theorem subUsage_iff_interval_subset (d s : Grade) :
    subUsage d s = true ↔ ∀ n : Nat, d.contains n → s.contains n := by
  cases d <;> cases s <;> constructor <;> intro h
  · intro n hn; exact hn
  · rfl
  · simp [subUsage] at h
  · have h0 := h 0 rfl; cases h0
  · intro n hn; exact Or.inl hn
  · rfl
  · simp [subUsage] at h
  · have h0 := h 0 rfl; cases h0
  · intro _ _; trivial
  · rfl
  · simp [subUsage] at h
  · have h1 := h 1 rfl; cases h1
  · intro n hn; exact hn
  · rfl
  · intro n hn; exact Or.inr hn
  · rfl
  · intro n hn; subst hn; exact Nat.le_refl 1
  · rfl
  · intro _ _; trivial
  · rfl
  · simp [subUsage] at h
  · have h1 := h 1 (Or.inr rfl); cases h1
  · simp [subUsage] at h
  · have h0 := h 0 (Or.inl rfl); cases h0
  · intro n hn; exact hn
  · rfl
  · simp [subUsage] at h
  · have h0 := h 0 (Or.inl rfl); cases h0
  · intro _ _; trivial
  · rfl
  · simp [subUsage] at h
  · have h1 := h 1 (Nat.le_refl 1); cases h1
  · simp [subUsage] at h
  · have h2 := h 2 (Nat.le_succ 1); cases h2
  · simp [subUsage] at h
  · have h2 := h 2 (Nat.le_succ 1); cases h2 with
    | inl h0 => cases h0
    | inr h1 => cases h1
  · intro n hn; exact hn
  · rfl
  · intro _ _; trivial
  · rfl
  · simp [subUsage] at h
  · have h1 := h 1 trivial; cases h1
  · simp [subUsage] at h
  · have h0 := h 0 trivial; cases h0
  · simp [subUsage] at h
  · have h2 := h 2 trivial; cases h2 with
    | inl h0 => cases h0
    | inr h1 => cases h1
  · simp [subUsage] at h
  · have h0 := h 0 trivial; cases h0
  · intro _ _; trivial
  · rfl

/-- Soundness of `+` with respect to concrete usage counts over `Nat`. -/
theorem add_sound_interval {g1 g2 : Grade} {n1 n2 : Nat}
    (h1 : g1.contains n1) (h2 : g2.contains n2) :
    (add g1 g2).contains (n1 + n2) := by
  cases g1 <;> cases g2 <;> simp [contains, add] at h1 h2 ⊢ <;> omega

/-- Soundness of `*` with respect to concrete usage counts over `Nat`. -/
theorem mul_sound_interval {g1 g2 : Grade} {n1 n2 : Nat}
    (h1 : g1.contains n1) (h2 : g2.contains n2) :
    (mul g1 g2).contains (n1 * n2) := by
  cases g1 <;> cases g2 <;> simp [contains, mul] at h1 h2 ⊢
  · subst h1; simp
  · subst h1; simp
  · subst h1; simp
  · subst h1; simp
  · subst h1; simp
  · subst h2; simp
  · subst h1; subst h2; rfl
  · subst h1; simpa using h2
  · subst h1; simpa using h2
  · subst h2; simp
  · subst h2; simpa using h1
  · cases h1 with
    | inl h1 => subst h1; simp
    | inr h1 => subst h1; simpa using h2
  · subst h2; simp
  · subst h2; simpa using h1
  · exact Nat.mul_pos h1 h2
  · subst h2; simp

/-! ### Non-Promotability of Grade `0` (Erasure Invariant) -/

/-- Grade `0` supply can NEVER satisfy any runtime demand (`{1, Aff, Rel, omega}`). -/
theorem qtt_zero_non_promotable (d : Grade) (hd : d ≠ .zero) :
    subUsage d .zero = false := by
  cases d with
  | zero => exact absurd rfl hd
  | one => rfl
  | aff => rfl
  | rel => rfl
  | omega => rfl

/-- Dropping (`demand = 0`) is permitted iff supply is `0`, `Aff`, or `omega` (never `1` or `Rel`). -/
theorem drop_only_when_zero_allowed (s : Grade) :
    subUsage .zero s = true ↔ (s = .zero ∨ s = .aff ∨ s = .omega) := by
  cases s <;> simp [subUsage]

end Grade
end CoreQME.QTT
