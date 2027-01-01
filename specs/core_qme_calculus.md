# Core-QME Formal Calculus Specification

> **Status:** FROZEN — Stage A (Human-Approved after `/grill-me` Audit & `ADR-013` Hardening)
> **Authority:** Synthesizes `@docs/research_baseline.md` with `@docs/decisions.md` (`ADR-001`–`ADR-015`) and `@specs/axiom_whitelist.toml`.
> **Freeze Policy (`ADR-005`):** Locked by `specs/SHA256SUMS`. Do **NOT** modify without an approved `/plan` artifact.

---

## 1. Minimal Rust-Like CBPV Surface & Core AST Grammar

Core-QME enforces **Call-By-Push-Value (CBPV)** syntactic stratification to uphold Pédrot & Tabareau's **Fire Triangle** soundness theorem: dependent types, indices, and kernel proof terms range strictly over pure terminating CBPV values (`Val`) and grade-0 proof terms (`Prop_0`), never over effectful computations (`Comp`) or observational views (`Obs_0`).

### 1.1 Universes & Stratification

$$
\mathcal{U} ::= \text{Exec} \mid \text{Prop}_0 \mid \text{Obs}_0
\qquad\text{with strict ordering}\qquad
\text{Exec} \sqsubseteq \text{Prop}_0 \sqsubset \text{Obs}_0
$$

- $\text{Exec}$: Runtime executable types and values (grades $q \in \{1, \text{Aff}, \text{Rel}, \omega\}$; erased if bound at grade $0$).
- $\text{Prop}_0$: Compile-time types, dependent indices, refinement propositions, and kernel proofs (QTT grade $0$; erased before MIR lowering).
- $\text{Obs}_0$: Grade-0 observational visualizations (`View : Obs_0`, `@[view_for(T)]`, `#probe(e)`, `#diagram[...]`). Strictly isolated from both runtime control flow ($\text{Obs}_0 \not\to \text{Exec}_{\ge 1}$) and kernel proofs/definitional equality ($\text{Obs}_0 \not\to \text{Prop}_0$).

### 1.2 Core Syntax (BNF)

```ebnf
(* QTT Grades & OxCaml 3-Axis Modes (ADR-001, ADR-002) *)
Grade q ::= 0 | 1 | Aff | Rel | omega
Uniq  u ::= unique | aliased
Lin   l ::= once | many
Loc   r ::= local | global
Mode  m ::= (u, l, r)

(* Control-Flow Linearity & Effect Rows *)
Cfl   c ::= LinearOneShot | AbortiveOneShot | Multishot
Eff   E ::= EffName(c) | [E]                       (* absolute modal effect *)
Row   ζ ::= ∅ | E | ρ | ζ₁ ⊙ ζ₂                    (* monoidal effect row *)

(* Types: Value Types (A, B) vs. Computation Types (C, D) *)
ValTy  A, B ::= Unit | Bool | Nat | Int | Seq<A>
              | (x :^q A @ m) ->[ζ] C              (* graded modal dependent function *)
              | Σ(x :^q A @ m). B                  (* dependent pair; x is pure value *)
              | { x : A | φ(x) }                   (* refinement type; φ : Prop_0 *)
              | U_m[ζ] C                           (* CBPV thunk at mode m & row ζ *)
              | Cap<E>                             (* lexical capability handle *)
              | Handle<R> @ (u, once, r)           (* linear systems resource handle *)
              | View                               (* in Obs_0 only *)

CompTy C, D ::= F A @ m ! ζ                        (* CBPV returner producing A @ m with effects ζ *)
              | (x :^q A @ m) -> C                 (* CBPV computation abstraction *)

(* Pure Terminating CBPV Values (eligible for type indices when in Exec/Prop_0) *)
Val    V, W ::= x | () | true | false | n
              | (V₁, V₂) | thunk(M)
              | fn[m](x :^q A) => M
              | box_prop(φ)                        (* Prop_0 proof witness *)

(* Pure Total Prop_0 Index & Specification Expressions *)
Prop   φ, ψ ::= V₁ == V₂ | V₁ <= V₂ | φ ∧ ψ | φ ∨ ψ | ¬φ | ∀(x:A). φ | ∃(x:A). φ

(* Effectful Computations (FORBIDDEN in type indices and definitional equality) *)
Comp   M, N ::= return V
              | let x :^q A @ m = M in N
              | force V
              | V W
              | if V then M₁ else M₂
              | match V { pat_i => M_i }
              | region r { M }                     (* local region scope *)
              | defer M_clean in M_body            (* lexical abortive discharge *)
              | provide cap : Cap<E> = H in M      (* lexical capability handler *)
              | perform cap.op(V)                  (* capability-directed effect op *)
              | resume(k, V)                       (* typed continuation resumption *)
              | assert_refinement(φ, witness)      (* Tier-1 SMT / kernel obligation *)
              | erase_obs(O)                       (* Grade-0 Obs_0 statement -> () *)

(* Grade-0 Observational Views (Obs_0 ONLY) *)
Obs    O    ::= #probe(M)                          (* evaluated under Tasks.Deterministic *)
              | #diagram[spec_nodes_edges]
              | view_for(T, V)                     (* @[view_for(T)] projection *)
```

Minimal Rust-like surface syntax (M1–M2) desugars strictly into this core grammar; macros, trait coherence, and general higher-kinded typeclasses are explicitly excluded from the M0–M2 core calculus.

---

## 2. QTT 5-Point Semiring `{0, 1, Aff, Rel, omega}` (`ADR-002`)

Every context binding carries a usage grade $q \in Q = \{0, 1, \text{Aff}, \text{Rel}, \omega\}$ with **exact interval semantics over $\mathbb{N}$**:

$$
\llbracket 0 \rrbracket = \{0\},\quad
\llbracket 1 \rrbracket = \{1\},\quad
\llbracket \text{Aff} \rrbracket = \{0, 1\},\quad
\llbracket \text{Rel} \rrbracket = \mathbb{N}_{\ge 1},\quad
\llbracket \omega \rrbracket = \mathbb{N}.
$$

Equivalently, each grade is represented uniquely by $(\text{can\_be\_zero}, \text{max\_count}) \in \mathbb{B} \times \{0, 1, \infty\}$ with $0=(\top,0)$, $1=(\bot,1)$, $\text{Aff}=(\top,1)$, $\text{Rel}=(\bot,\infty)$, $\omega=(\top,\infty)$. Decidable grade equality separates `0` from all runtime grades $\{1, \text{Aff}, \text{Rel}, \omega\}$.

### 2.1 Addition Cayley Table (`+`, Context Splitting / Joining)

Identity element: `0`. Commutative and associative.

| `+` | `0` | `1` | `Aff` | `Rel` | `omega` |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **`0`** | `0` | `1` | `Aff` | `Rel` | `omega` |
| **`1`** | `1` | `Rel` | `Rel` | `Rel` | `Rel` |
| **`Aff`** | `Aff` | `Rel` | `omega` | `Rel` | `omega` |
| **`Rel`** | `Rel` | `Rel` | `Rel` | `Rel` | `Rel` |
| **`omega`** | `omega` | `Rel` | `omega` | `Rel` | `omega` |

Key property: `1 + omega = Rel` and `Aff + Rel = Rel` (preserving at-least-once relevance), while `Aff + Aff = omega`.

### 2.2 Multiplication Cayley Table (`*`, Grade Scaling / Substitution)

Identity element: `1`. Annihilator: `0`. Commutative, associative, and distributes over `+`: $a \cdot (b + c) = a \cdot b + a \cdot c$.

| `*` | `0` | `1` | `Aff` | `Rel` | `omega` |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **`0`** | `0` | `0` | `0` | `0` | `0` |
| **`1`** | `0` | `1` | `Aff` | `Rel` | `omega` |
| **`Aff`** | `0` | `Aff` | `Aff` | `omega` | `omega` |
| **`Rel`** | `0` | `Rel` | `omega` | `Rel` | `omega` |
| **`omega`** | `0` | `omega` | `omega` | `omega` | `omega` |

Key property: `Aff * Rel = omega` and `0 * q = 0` for all $q \in Q$.

### 2.3 Sub-Usaging Partial Order (`demand <= supply`)

Direction is **explicitly fixed**: a context supplying grade $s$ satisfies a term demanding grade $d$ iff $d \le s \iff \llbracket d \rrbracket \subseteq \llbracket s \rrbracket$.

| `demand \ supply` | `0` | `1` | `Aff` | `Rel` | `omega` |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **`0`** | **T** | F | **T** | F | **T** |
| **`1`** | F | **T** | **T** | **T** | **T** |
| **`Aff`** | F | F | **T** | F | **T** |
| **`Rel`** | F | F | F | **T** | **T** |
| **`omega`** | F | F | F | F | **T** |

**Non-Promotability of Grade `0` (Erasure Invariant):**
For every runtime demand $d \in \{1, \text{Aff}, \text{Rel}, \omega\}$, $d \le 0$ is **FALSE**. A `0`-grade supply (type, proof, ghost state, or `Obs_0` view) can NEVER satisfy any runtime demand. Dropping is permitted only when $0 \le s$, i.e., $s \in \{0, \text{Aff}, \omega\}$ (never for `1` or `Rel`).

### 2.4 Coupling QTT Grades with OxCaml Modes

- **QTT grade $q$** governs *syntactic binder multiplicity* across context splits ($\Gamma_1 + \Gamma_2$).
- **OxCaml `once`/`many`** governs *future consumption of values and closures*: a `once` handle MUST be bound at QTT grade `1` (non-droppable linear resource, e.g., `Sender`, `Receiver`, `Fd`, `Task`) or `Aff` (droppable one-shot value only when explicitly marked affine). Promoting a `once` handle to `Rel` or `omega` is statically forbidden.
- **OxCaml `unique`/`aliased`** governs *past aliasing exclusivity* independently of future multiplicity: a `unique` buffer may be mutated in place and reused via Perceus frame-limited drop-guided reuse, or safely weakened to `aliased` when shared.

---

## 3. OxCaml 3-Axis Mode Lattice & Skew-Semiring Capture Rules (`ADR-001`)

For M0–M2, a mode $m = (u, l, r)$ inhabits the product of three orthogonal axes (thread-safety axes `uncontended`..`contended` and `portable`/`nonportable` are explicitly reserved post-M3 per `ADR-001`):

| Axis | Strongest (Producer) | Weakest (Consumer) | Submoding Order (`m₁ ⊑ m₂`) | Semantics |
| :--- | :--- | :--- | :--- | :--- |
| **Uniqueness** (past) | `unique` | `aliased` | `unique ⊑ aliased` | Sole live reference; authorizes in-place destructive update & Perceus reuse |
| **Linearity** (future) | `many` | `once` | `many ⊑ once` | `once` forbids future duplication or silent abandonment |
| **Locality** (region) | `global` | `local` | `global ⊑ local` | `local` values cannot escape their lexical `region r { ... }` scope |

Product submoding is pointwise: $(u_1, l_1, r_1) \sqsubseteq (u_2, l_2, r_2) \iff u_1 \sqsubseteq u_2 \land l_1 \sqsubseteq l_2 \land r_1 \sqsubseteq r_2$.

- **Join ($\sqcup$, weakening / branch merge):**
  `unique ⊔ aliased = aliased`, `many ⊔ once = once`, `global ⊔ local = local`.
- **Meet ($\sqcap$, strongest requirement):**
  `unique ⊓ aliased = unique`, `many ⊓ once = many`, `global ⊓ local = global`.
- **Mode Weakening Rule (`T-SubMode`):** If $\Gamma \vdash V : A @ m_1$ and $m_1 \sqsubseteq m_2$, then $\Gamma \vdash V : A @ m_2$.
  - `unique -> aliased` is admissible (borrowing/sharing). `aliased -> unique` is **FORBIDDEN**.
  - `many -> once` is admissible. `once -> many` is **FORBIDDEN**.
  - `global -> local` is admissible. `local -> global` is **FORBIDDEN**.

### 3.1 Skew-Semiring Closure Capture & Region-Escape Rules

Following Lorenzen (*Modes as Skew-Semirings*, 2026), forming a closure `fn[m_clo](x) => M` over free environment $\Gamma_{\text{free}}$ enforces:

1. **Multi-Use Closure Capture (`m_clo.lin == many`):** Every live captured binding $y :^{q_y} A_y @ (u_y, l_y, r_y) \in \Gamma_{\text{free}}$ with $q_y \ne 0$ MUST satisfy:
   - $l_y = \text{many}$ (cannot capture a `once` handle inside a `many` closure),
   - $u_y = \text{aliased}$ (cannot capture a `unique` reference inside a `many` closure without first weakening to `aliased`, because invoking the closure twice would alias `unique`), AND
   - $q_y = \omega$ (cannot capture a grade `1`, `Aff`, or `Rel` binding inside a `many` closure, because invoking the closure `0` or $\ge 2$ times violates QTT multiplicity — symmetric with `Multishot` in §4.3).
2. **Global Closure & Data-Structure Escape (`m_clo.loc == global`):** Every non-zero captured binding $y \in \Gamma_{\text{free}}$ MUST satisfy $r_y = \text{global}$. Similarly, `region r { M }` requires the return type $A @ (u, l, r_{\text{out}})$ to satisfy $r_{\text{out}} = \text{global}$, statically preventing any `local` reference from escaping `r` without `'a` lifetime syntax.
3. **Eta-Expansion vs. Eta-Reduction:** Mode-preserving eta-expansion ($v \leadsto \text{fn}(z) \Rightarrow v(z)$) is sound, whereas arbitrary eta-reduction on closures that upgraded mode via capture boundaries is **NOT** generally admissible in definitional equality.

---

## 4. Unified Monoidal Effect Rows, Modal Lexical Handlers, & Control-Flow Linearity ($F^\circ_{\text{eff}}$)

### 4.1 Monoidal Effect Rows

Extensible effect rows obey Morris & McKinna's monoidal row-splitting judgment:

$$
\zeta_1 \odot \zeta_2 \sim \zeta_3
$$

subject to commutativity, associativity, empty identity ($\emptyset \odot \zeta \sim \zeta$), and label disjointness when splitting capabilities across sub-computations. Unhandled modal effects `[E]` travel in types as first-class modal obligations without requiring explicit effect-polymorphism boilerplate for the single-effect-variable case, permitting effectful closures inside data structures.

### 4.2 Modal Lexical Capability Handlers & Colorless Async

Effects are performed strictly through lexically bound capabilities (`provide cap : Cap<E> = H in M` / `perform cap.op(V)`), eliminating ambient `Fs`/`Net` leakage and supporting **colorless async**: asynchronous I/O and cooperative fiber scheduling (`Yield`, `Send`, `Recv`) are modeled as `LinearOneShot` or `AbortiveOneShot` modal lexical effects rather than colored `async`/`await` functions.

### 4.3 Three-Way Control-Flow Linearity ($F^\circ_{\text{eff}}$)

Every effect operation `E.op` declares an explicit control-flow linearity class $c \in \{\text{LinearOneShot}, \text{AbortiveOneShot}, \text{Multishot}\}$. When `perform cap.op(V)` executes with live continuation frame $\Delta_{\text{live}}$ (all non-zero bindings remaining live in the delimited continuation up to the matching `provide` handler):

| Control-Flow Class (`c`) | Resumption Count | Allowed Live Bindings in $\Delta_{\text{live}}$ | Required Side Condition |
| :--- | :--- | :--- | :--- |
| **`LinearOneShot`** | Exactly `1` | May capture `unique`, `once`, `local`, and nested `LinearOneShot` continuations | Handler MUST resume `k` linearly (grade `1`) on every path |
| **`AbortiveOneShot`** | `0` or `1` (e.g., `Fail`, task cancellation) | May capture `unique` (auto-reclaimed) and `many`/`Aff`; **`once` handles & linear/relevant grades FORBIDDEN unless individually lexically discharged** | Every individual live `once` (or grade `1`/`Rel`) binding $y \in \Delta_{\text{live}}$ MUST be covered by its own explicit per-binding `defer y => M_clean` lexical handler (no coarse scope-wide blanket bypass), AND every `M_clean` body MUST be restricted to pure ($\zeta = \emptyset$) or `LinearOneShot` effects (forbidding `AbortiveOneShot` and `Multishot` inside cleanup so discharge is guaranteed to complete linearly) |
| **`Multishot`** | `0`, `1`, or `>= 2` (e.g., `Choice`, backtracking) | **ZERO live `once` bindings, ZERO live `unique` bindings, AND ZERO live non-$\omega$ QTT bindings** (including any captured nested one-shot continuation `k`) | $\forall (y :^q A @ (u,l,r)) \in \Delta_{\text{live}}.\ q = 0 \lor (u = \text{aliased} \land l = \text{many} \land q = \omega)$ |

**Static Rejection Rule (`E-CFL-Violation`):** Performing a `Multishot` operation while ANY `once` handle, `unique` buffer, non-erased non-$\omega$ QTT binder ($q \in \{1, \text{Aff}, \text{Rel}\}$), or live one-shot continuation is in scope—performing an `AbortiveOneShot` operation with any individually un-discharged `once` handle or linear/relevant binder—or performing an `AbortiveOneShot`/`Multishot` effect inside a `defer` cleanup body—is a hard static type error.

---

## 5. CBPV Fire Triangle Safety & Typing Rules

To block Pédrot & Tabareau's Fire Triangle contradiction ($\vdash \star : \text{false} = \text{true} \to \bot$):

### 5.1 Core Judgment Forms

1. **Pure Value Typing:** $\Gamma \vdash_{\text{val}} V : A @ m \in \mathcal{U}$ (pure, terminating, effect-free).
2. **Prop-0 Formation & Proof Typing:** $0\Gamma \vdash_{\text{prop}} \varphi : \text{Prop}_0$ and $0\Gamma \vdash_{\text{pf}} p : \varphi$.
3. **Effectful Computation Typing:** $\Gamma \vdash_{\text{comp}} M : F A @ m ! \zeta$.
4. **Observational View Typing:** $0\Gamma \vdash_{\text{obs}} O : \text{View} \in \text{Obs}_0$.

### 5.2 Key Typing Restrictions

- **`T-DependentIndex-Pure`:** In $\Sigma(x :^q A @ m). B$, $(x :^q A @ m) \to[\zeta] C$, $\{x : A \mid \varphi(x)\}$, Event-B `witness`/`invariant` expressions, and dependent elimination `match V return x. P(x)`, the scrutinee/index $V$ MUST be derivable under $\Gamma \vdash_{\text{val}} V : A @ m \in \mathcal{U}$ with $\mathcal{U} \in \{\text{Exec}, \text{Prop}_0\}$ AND **strictly free of effectful `thunk(M)` / `fn(x) => M` bodies ($\zeta \neq \emptyset$) and free of any nested `Obs_0` subterms**. Effectful thunks and `Obs_0` views are banned from entering dependent types or `Prop_0` indices even when syntactically wrapped in `thunk(...)` or `fn(...)`.
- **`T-DefEq-Pure`:** Definitional equality $0\Gamma \vdash V_1 \equiv V_2 : A$ is defined strictly over pure terminating `Val` and `Prop_0` terms with empty effect row ($\zeta = \emptyset$) and zero `Obs_0` subterms. No `perform`, `provide`, `force` of effectful thunks, congruence/eta reduction under effectful or `Obs_0`-containing `thunk(M)`/`fn(x) => M`, or `Obs_0` construct may reduce or compare inside type conversion.
- **`T-Refinement-Kernel`:** Discharging `assert_refinement(φ, witness)` via `qme-smt` (`oxiz`) requires a `ProofCert` verified by `qme_smt::kernel::verify_certificate` (`ADR-007`); unchecked solver `Unsat` results are never admitted into `Prop_0`.
- **`T-Sub`:** If $\Gamma \vdash_{\text{val}} V : A$ and $\Gamma; \Phi \vdash \text{self}(V, A) <: B$ (§5.4), then $\Gamma \vdash_{\text{val}} V : B$. Here $\text{self}(V, A) = \{x : A \mid x = V\}$ for an integer $V$, and a literal is checked component by component, each against its own value.
- **`T-Join`:** Branches and array elements have type $B$ if each has a type that is a subtype of $B$. $B$ is the expected type or, when there is none, the common type with differing refinements and lengths dropped.
- **`T-Clause`:** A handler clause `op(x : A') -> R'` implements `op(x : A) -> R` if $A <: A'$, covering mode, grade and secrecy as `S-Pi` does. For `LinearOneShot`, $R' = R$, because `resume` accepts what `perform` returns.

### 5.3 Fire Triangle Safety Theorem (M1 Mechanization Obligation)

> **Theorem (CBPV Fire Triangle Consistency):** Under the core typing rules with arbitrary declared algebraic effects $\zeta$ (including `Multishot` nondeterminism and `AbortiveOneShot` failure) and arbitrary `Obs_0` visualization constructs, there is no closed derivation $\emptyset \vdash_{\text{pf}} p : (\text{false} = \text{true})$ and no closed derivation $\emptyset \vdash_{\text{pf}} p : \bot$.

### 5.4 Dependent Subtyping ($\Gamma; \Phi \vdash A <: B$)

$\Phi$ holds the facts in scope. The judgment is algorithmic: recursion on the two types, with `QF_LIA` queries ($\models$) only at the leaves. `T-SubMode` (§3) is unchanged and supplies $m \sqsubseteq m'$.

```text
S-Refine     Γ; Φ ⊢ A <: B     Γ, x:A; Φ, φ ⊨ ψ
             ──────────────────────────────────────────
             Γ; Φ ⊢ {x:A | φ} <: {x:B | ψ}                       (a missing φ or ψ is `true`)

S-Num        Nat = {v:Int | 0 ≤ v},  U8 = {v:Int | 0 ≤ v < 2⁸},  U32, U64 and Usize likewise.
             I64 is the default representation of Int, and each is a subtype of the other.

S-Sigma      Γ; Φ ⊢ A <: A'    m ⊑ m'    Γ, x:A; Φ ⊢ B <: B'
             ──────────────────────────────────────────
             Γ; Φ ⊢ Σ(x:A@m). B <: Σ(x:A'@m'). B'

S-Pi         Γ; Φ ⊢ A' <: A    m' ⊑ m    q ≤ q'    Γ, x:A'; Φ ⊢ C <: C'    ζ ⊆ ζ'    n ⊑ n'
             ──────────────────────────────────────────────────────────────────
             Γ; Φ ⊢ ((x :^q A@m) →[ζ] C) @ n <: ((x :^q' A'@m') →[ζ'] C') @ n'

S-Thunk      Γ; Φ ⊢ C <: C'    ζ ⊆ ζ'    m ⊑ m'        ⟹   U_m[ζ] C <: U_m'[ζ'] C'      (also Lazy)
S-Ret        Γ; Φ ⊢ A <: A'    m ⊑ m'    ζ ⊆ ζ'        ⟹   F A@m ! ζ <: F A'@m' ! ζ'
S-Array      Γ; Φ ⊢ A <: A'    m ⊑ m'    Φ ⊨ n = n'    ⟹   Array<A@m, n> <: Array<A'@m', n'>
S-Data       D<Aᵢ@mᵢ> <: D<A'ᵢ@m'ᵢ> by the variance of each parameter in D's fields; the type names must match
S-Cap        Cap<E> <: Cap<E> only
S-Secret     A <: secret A, covariantly in every component; never the reverse
```

**Side conditions**

- Every $\models$ needs a certificate accepted by `verify_certificate` (`T-Refinement-Kernel`). Unknown, timeout and non-linear all mean *reject*.
- $q \le q'$ is the order of §2.3: what the function demands must fit what its new type supplies.
- **Lengths.** `Array<A>` is an array of some length, and so is `Array<A, n>` when `n` names nothing in scope. Any array may be used where "some length" is expected. An array of some length may not be used where a length is known.
- **Arrays are covariant only because passing a `unique` array consumes it:** nobody can read it at the narrower type after a write at the wider one. A mutable borrow that returned the array would need an invariant rule.
- There is no rule for reflexivity or transitivity; both are admissible.

> **Theorem (`subtyping_sound`):** If $\Gamma; \Phi \vdash A <: B$, then under every assignment that satisfies $\Phi$, every value of $A$ is a value of $B$. Mechanized with `subtyping_refl` and `subtyping_trans` in `proofs/CoreQME/Subtyping.lean` for refinements, arrays, pairs and functions.

---

## 6. Grade-0 Observational Universe Isolation (`Obs_0`) & `InfoTree` Contract

### 6.1 Non-Interference Laws ($\text{Exec} \sqsubseteq \text{Prop}_0 \sqsubset \text{Obs}_0$)

1. **Runtime Erasure Non-Interference ($\text{Obs}_0 \not\to \text{Exec}_{\ge 1}$):**
   - No computation with runtime grade $q \in \{1, \text{Aff}, \text{Rel}, \omega\}$ may inspect, match on, or branch on any term of type `View : Obs_0`.
   - The erasure pass $\lfloor \cdot \rfloor_{\text{erase}}$ replaces every grade-0 binder argument and every `erase_obs(O)` / `obs { ... }` term with unit `()` **prior to MIR lowering**, guaranteeing `0` bytes of runtime/binary overhead.
   - **Erasure Commutation Theorem (M1):** For all well-typed closed programs $M$, $M \Downarrow V \iff \lfloor M \rfloor_{\text{erase}} \Downarrow \lfloor V \rfloor_{\text{erase}}$.
2. **Kernel Proof Isolation ($\text{Obs}_0 \not\to \text{Prop}_0$):**
   - No `Prop_0` proposition, dependent type index, definitional equality, Event-B `witness`/`invariant`, or kernel proof term may reference any `Obs_0` term.
   - Eliminates metaprogram/widget-to-kernel forgery (Lean 4.32.1 attack class).

### 6.2 Content-Addressed `InfoTree`, Deterministic Probes, & Hygienic `TextEdit`s

- **Content-Addressed `InfoTree` (`crates/qme-salsa`):** Every `InfoTree` node storing types, QTT grades, 3-axis modes, `[E]` effect rows, control-flow linearity tags, and SMT telemetry is keyed by `DefinitionHash = SHA-256(normalized enclosing definition)`. Editing an unrelated declaration yields **0 spurious widget reloads**.
- **Deterministic Live Probes (`Tasks.Deterministic`):** `#probe(M)` executes strictly inside `provide { std.tasks.Tasks.Deterministic }`, capturing immutable observational snapshots at pinned invocations without perturbing runtime memory or nondeterministic scheduling.
- **Hygienic `TextEdit` Discipline:** Interactive UI operations in `qme-viz` NEVER mutate live program state or inject unchecked kernel terms. Every user manipulation emits a syntactic `TextEdit { file, start_byte, end_byte, replacement }` that MUST pass full re-elaboration and kernel checking.

---

## 7. M1 Lean 4 Metatheory Obligations & Gate 2 Doppio Guardrails

All core metatheory theorems are mechanized in `proofs/CoreQME/` (with shared lemmas in `proofs/Lib/`) using Lean 4 (`leanprover/lean4:v4.37.0`, locally nameless or de Bruijn binders) and exported via `lake env leanexport`:

1. `qtt_semiring_laws` & `qtt_zero_non_promotable`
2. `mode_lattice_and_capture_soundness`
3. `progress` (closed well-typed `M` is a return value, takes a step, or performs a declared effect)
4. `preservation` (reduction preserves types, QTT grades, 3-axis modes, and effect rows)
5. `cfl_no_multishot_linear_or_unique` & `cfl_abortive_once_discharged`
6. `obs0_runtime_erasure_commutes` & `obs0_proof_isolation`
7. `fire_triangle_consistency` ($\neg \exists p,\ \emptyset \vdash_{\text{pf}} p : \text{false} = \text{true}$)
8. `subtyping_sound` (§5.4; additive, outside the frozen Stage B challenge)

**Gate 2 Enforcement Cross-Reference (`@specs/axiom_whitelist.toml`, `ADR-004`, `ADR-013`):**
- Zero `sorry`, `sorryAx`, `Admitted`, `admit`, `assume`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `@[implemented_by`, `@[extern`, Lean `unsafe`, or custom `axiom`; `#print axioms` $\subseteq \{\text{propext}, \text{Quot.sound}, \text{Classical.choice}\}$.
- Guardrail 1: Non-empty `leanexport` stderr = REJECT; reject empty exported `.ndjson`; verify `benchmarks/frozen/challenge.ndjson` SHA-256 against `specs/SHA256SUMS` before running `lake comparator --paranoid` / `con-ron --compare`.
- Guardrail 2: `doppio` exit `0` = accept; exit `1` = hard reject; exit `2`/`3` = route to `con-ron`/`con-leche` fallback or `--work-gib` retry (never discard valid proofs).
- Guardrail 3: Auto-route to `con-ron`/`con-leche` on non-x86-64 hosts; enforce `doppio` in x86-64 Linux CI/sandbox gates.
- Guardrail 4: Pin `sha256(doppio)` (`ad803a392c206e5ace44983dac0fac5e2b6b59371b280e47b41e69c58fa17bfa`) and require `/proc/self/status` `TracerPid == 0`.
