# Core-QME Verified Semantic Zoom Contract

> **Status:** FROZEN — Stage A (Human-Approved after `/grill-me` Audit & `ADR-013` Hardening)
> **Authority:** Synthesizes `@docs/research_baseline.md` Pillar 2 with `@docs/decisions.md` (`ADR-003`, `ADR-005`, `ADR-009`, `ADR-013`) and `@specs/core_qme_calculus.md`.
> **Freeze Policy (`ADR-005`):** Locked by `specs/SHA256SUMS`. Do **NOT** modify without an approved `/plan` artifact.

---

## 1. Layer Hierarchy & Refinement Judgment

Verified Semantic Zoom structures verified Core-QME modules as a machine-checked stepwise refinement chain:

$$
L_0 \sqsubseteq_{\mathcal{T}_{01}, \kappa_{01}} L_1 \sqsubseteq_{\mathcal{T}_{12}, \kappa_{12}} L_2 \sqsubseteq_{\mathcal{T}_{23}, \kappa_{23}} L_3
$$

| Layer | Role | Concrete Artifacts & Semantics |
| :--- | :--- | :--- |
| **`L0`** | Concrete Reuse / Low-Level Code | In-place Perceus drop-guided reuse, unboxed indexing with bounds checks eliminated via verified dependent contracts |
| **`L1`** | Safe Mode Implementation | `unique` buffer ownership, `once` linear protocol handles (`Sender`/`Receiver`), explicit `defer`/cancellation discharge |
| **`L2`** | Effect-Collapsed Protocol | Deterministic cooperative `Yield`/`Send`/`Recv` Interaction Tree (ITree) protocol collapsing private scheduler/state handlers |
| **`L3`** | Pure Human-Auditable Spec | Compact (~20-line) pure mathematical functional specification over immutable structures (`Seq<T>`) |

Each single zoom edge is a machine-checked refinement judgment:

$$
\vdash M_{\text{low}} \sqsubseteq_{\mathcal{T}, \kappa}^{I, W} M_{\text{high}}
$$

where:
- $I(\sigma_{\text{low}}, \sigma_{\text{high}})$ is the **Event-B gluing invariant** linking concrete and abstract states,
- $W$ is the set of **explicit Event-B `witness x := expr` instantiations** discharging existential state/event obligations,
- $\mathcal{T}$ is the **edge-local relational effect theory** governing any collapsed private `provide` capability (with context-local handler exclusion), and
- $\kappa \in \{\text{TI}, \text{TS}, \text{LIVE}\}$ is the **explicit machine-checked liveness badge**.

### 1.1 Two-Tier Zoom: Inferred `Obs_0` Debug Zoom vs. Opt-In `Prop_0` Verified Zoom (`ADR-012`)

1. **Inferred Debug Zoom (`Obs_0`, zero annotation required):** For any `.qme` function, `qme-core` / `qme-viz` automatically synthesizes a multi-level debug projection (Full Impl → Resource/Effect Skeleton → Caller Summary) from static QTT, 3-axis mode, effect, `defer`, and `decreases` information. Inferred projections live strictly in `Obs_0`, carry an explicit **`AUTO [TI | TS]`** label, and can NEVER claim `VERIFIED` or flow into `Prop_0` proofs.
2. **Explicit Verified Semantic Zoom (`Prop_0`, opt-in for high-leverage primitives):** Machine-checked `zoom L_low <=[BADGE] L_high { ... }` contracts parse `invariant` and `witness` terms as **first-class `Prop_0` AST expressions** (never opaque strings) verified pure (`ζ = ∅`) and free of `Obs_0` subterms before Lean 4 / Doppio discharge.

---

## 2. Explicit Liveness Badges ($\kappa$) & Anti-Divergence-Laundering Law

Every zoom edge MUST declare and prove one of three ordered liveness badges:

$$
\text{TI} < \text{TS} < \text{LIVE}
$$

| Badge | Name | Required Machine-Checked Proof Obligation | Auditor Interpretation |
| :--- | :--- | :--- | :--- |
| **`TI`** | Termination-Insensitive | Safety-only contextual refinement (silent divergence trivially refines any spec) | **WARNING:** Safety only; infinite loops or deadlocks are NOT ruled out. Rendered prominently as a warning in `qme-viz` and `walkthrough.md`. |
| **`TS`** | Termination-Sensitive | Well-founded `decreases` termination measure on all loops/recursions OR coinductive ITree weak bisimulation up-to-taus (`eutt`, where silent `Tau` spin NEVER equates to `Ret v`) | Terminating executions match; non-termination cannot masquerade as a terminating spec. |
| **`LIVE`** | Fair-Scheduler Liveness | `TS` on sequential steps PLUS fair-scheduler progress via Simuliris-style simulation or Lion-style **ghost event logs + acceptance/fulfillment contracts** | Starvation-free concurrent/cooperative progress under any fair scheduler. |

### 2.1 Badge Composition Table (Meet Law: $\kappa_{\text{comp}} = \kappa_1 \sqcap \kappa_2$)

Composing $M_0 \sqsubseteq_{\kappa_1} M_1$ and $M_1 \sqsubseteq_{\kappa_2} M_2$ produces badge $\kappa_1 \sqcap \kappa_2 = \min(\kappa_1, \kappa_2)$:

| `meet (⊓)` | `TI` | `TS` | `LIVE` |
| :--- | :---: | :---: | :---: |
| **`TI`** | `TI` | `TI` | `TI` |
| **`TS`** | `TI` | `TS` | `TS` |
| **`LIVE`** | `TI` | `TS` | `LIVE` |

**No Divergence Laundering Rule (`Z-No-Launder`):**
1. Claiming a composite badge $\kappa_{\text{claim}} > \bigsqcap_i \kappa_i$ is **statically rejected**. In particular, a chain containing ANY `TI` edge can NEVER claim `TS` or `LIVE`.
2. Dropping or omitting a liveness badge on any zoom edge is **forbidden** (`explicit_liveness_badge_coverage = 100%`).
3. Promoting a `TS` sequential lower edge (e.g., `L0 ⊑_{TS} L1`, where every low-level operation terminates in bounded steps without yielding) into a `LIVE` cooperative upper chain (`L1 ⊑_{LIVE} L2 ⊑_{LIVE} L3`) is admissible **only** via the strict **Lower-Prefix Sequential-Termination-Preserves-Fair-Liveness Lemma** (`ts_lifts_under_live`, `ADR-013`):
   - Zero `TI` edges exist anywhere in the chain,
   - At least one `LIVE` edge exists in the chain,
   - Every `TS` edge sits in a **strict lower prefix before all `LIVE` edges** (an upper `TS` edge *above* a `LIVE` edge can NEVER be lifted to `LIVE`), AND
   - Every lifted `TS` edge satisfies `sequential_bounded_steps == true` AND **collapses/hides zero effects** (preserving all scheduling events 1-to-1).

---

## 3. Event-B Gluing Invariants & Explicit Witness Obligations

To avoid SMT quantifier-trigger stalls and opaque existential proofs:

1. **Gluing Invariant Preservation (`Z-Glue`):** Every concrete transition $\sigma_{\text{low}} \xrightarrow{e} \sigma'_{\text{low}}$ preserves the first-class parsed `Prop_0` gluing invariant $I(\sigma_{\text{low}}, \sigma_{\text{high}})$ for some abstract transition $\sigma_{\text{high}} \xrightarrow{\hat{e}} \sigma'_{\text{high}}$ (or stuttering step if internal, with strict `decreases` measure for `TS`/`LIVE`).
2. **Mandatory Explicit Pure Witnesses (`Z-Witness`):** Every existential obligation $\exists x : A.\ P(x)$ in a gluing invariant or post-state refinement MUST supply an explicit first-class parsed pure CBPV value term `witness x := expr` (checked in `Prop_0` with $\zeta = \emptyset$ and zero `Obs_0` subterms — never an opaque string literal) **before** delegating arithmetic/relational discharge to Lean tactics or `qme-smt` (`oxiz` + Rust proof kernel). Missing, effectful, or `Obs_0`-tainted witnesses are rejected statically.

---

## 4. Asymmetric Mode Collapse Law (`unique` vs. `once`)

Core-QME's OxCaml past/future mode duality dictates an asymmetric abstraction boundary across zoom levels:

| Mode Axis | Collapse Permission Across $M_{\text{low}} \sqsubseteq M_{\text{high}}$ | Formal Side Condition |
| :--- | :--- | :--- |
| **`unique` (Past Exclusivity)** | **Collapses freely to pure immutable values** | An Event-B gluing invariant $I$ may relate an in-place mutated `unique` buffer (with Perceus reuse) to a pure mathematical `Seq<T>` in $M_{\text{high}}$ whenever observable I/O traces coincide. |
| **`once` (Future Linearity)** | **MUST remain invariant (Linearity Preservation Invariant)** | A `once` handle exposed by $M_{\text{low}}$ MUST remain `once` in $M_{\text{high}}$ — **UNLESS** the collapsing layer introduces a verified lexical scope (`defer` / structured-concurrency join) proving exact linear consumption across **every normal AND abortive path** under $F^\circ_{\text{eff}}$. |

**Rejection Rule (`Z-Once-Preservation`):** Silently collapsing an un-discharged `once` handle into `many` or erasing a `once` protocol obligation across a zoom edge is a hard kernel error.

---

## 5. Lexical Effect Collapse, Handler Exclusion, & Transitive Vertical Composition (`ADR-009`)

### 5.1 Context-Local Handler Exclusion

An internal algebraic effect $E_{\text{priv}}$ (e.g., private `Arena`, `State`, or cooperative `Yield` scheduler) whose capability is created inside a lexical `provide cap : Cap<E_priv> = H in M` scope may collapse into a pure or coarser-effect overlay $M_{\text{high}}$ iff:

1. **Lexical Invisibility (Biernacki Secrecy):** `cap` does not escape the `provide` scope in the return value, heap, or captured closures.
2. **Blaze Context-Local Handler Exclusion (`Z-CtxLocal`):** No enclosing evaluation context $K_l, K_r$ outside the module can install a handler intercepting operations performed on `cap` under theory $\mathcal{T}$.
3. **External Effect Preservation (`Z-ExtEff`):** Any unhandled modal effect `[E_ext]` present in $M_{\text{low}}$'s public signature MUST remain present in $M_{\text{high}}$'s signature (or be explicitly coarsened via a verified effect adapter); silent erasure of `[E_ext]` is forbidden.

### 5.2 Transitive Vertical Composition (Avoiding Blaze Step-Indexed Non-Transitivity)

Because Blaze (POPL 2026) proves that raw step-indexed relational effect theories $\mathcal{T}_1, \mathcal{T}_2$ are **not directly transitive**, Core-QME strictly separates per-edge reasoning from vertical chain composition:

1. **Per-Edge Discharge:** Blaze-style relational separation / context-local handler exclusion lemmas are applied strictly to establish an individual edge's **closed/ITree/CCR behavioral refinement** $M_i \sqsubseteq_{\text{beh}, \kappa_i} M_{i+1}$.
2. **Transitive Vertical Chain:** Vertical composition across $L_0 \sqsubseteq L_1 \sqsubseteq L_2 \sqsubseteq L_3$ composes **CCR / ITree behavioral refinements** (which ARE strictly transitive!) with badge composition $\kappa_{01} \sqcap \kappa_{12} \sqcap \kappa_{23}$ (and `ts_lifts_under_live` where applicable).

---

## 6. Wrapper Elimination Theorem (WET)

Following CCR 2.0, open modules carry assume/assert resource and capability wrappers $\langle S \vdash_\alpha M \rangle$ supporting both **horizontal composition** (mutually recursive modules) and **vertical composition** ($L_0 \sqsubseteq L_1 \sqsubseteq L_2 \sqsubseteq L_3$).

> **Theorem (Wrapper Elimination Theorem — WET):** Given a closed linked program $P = M_1 \oplus \dots \oplus M_n$ whose open module refinements $\langle S_i \vdash M_i \rangle \sqsubseteq_{\kappa_i} \langle S_i \vdash A_i \rangle$ satisfy all Event-B gluing invariants, Asymmetric Mode Collapse, and context-local handler exclusion obligations with composite badge $\kappa = \bigsqcap_i \kappa_i$, stripping all condition wrappers yields closed whole-program behavioral refinement:
> $$ \llbracket M_1 \oplus \dots \oplus M_n \rrbracket \sqsubseteq_{\text{beh}, \kappa} \llbracket A_1 \oplus \dots \oplus A_n \rrbracket. $$

Every closed benchmark target MUST discharge the WET closure check in Gate 2 before claiming verified zoom completion.

---

## 7. Self-Contained Lean 4 Kernel Contract (`proofs/SemanticZoom/`, `ADR-009`)

Core-QME mechanizes Semantic Zoom inside a **self-contained lightweight Lean 4 kernel** under `proofs/SemanticZoom/` (zero Rocq/Iris dependencies; verified via `leanexport` + `doppio` + comparator under `{propext, Quot.sound, Classical.choice}`):

- `proofs/SemanticZoom/ITree.lean` — Coinductive/guarded trace & Interaction Tree semantics (`Ret`, `Tau`, `Vis`) + termination-sensitive weak bisimulation (`eutt`).
- `proofs/SemanticZoom/Badge.lean` — Liveness badge lattice (`TI < TS < LIVE`), meet composition law, `no_divergence_laundering`, and `ts_lifts_under_live`.
- `proofs/SemanticZoom/ModeCollapse.lean` — Asymmetric Mode Collapse soundness (`unique` collapse; `once` preservation / lexical discharge).
- `proofs/SemanticZoom/HandlerCollapse.lean` — Lexical `provide` secrecy & context-local handler exclusion lemma.
- `proofs/SemanticZoom/CCR.lean` — Module wrappers, horizontal/vertical behavioral transitivity, and `wrapper_elimination_theorem` (WET).
- `proofs/SemanticZoom/FairLiveness.lean` — Lion-style ghost event log + fair-scheduler acceptance/fulfillment progress rules for `LIVE`.

---

## 8. M3 Case Study Contract: 4-Layer Cooperative Colorless-Async Bounded Channel (`ADR-003`)

Targeting `@specs/async_channel_l3.md` (`examples/async_channel/`):

| Edge | Source → Target | Key Gluing Invariant & Witness | Mode & Effect Transformation | Required Badge |
| :--- | :--- | :--- | :--- | :---: |
| **`E01`** | `L0` (Perceus reuse + unboxed ring array, bounds checks eliminated) $\sqsubseteq$ `L1` (Safe mode ring buffer) | Ring indices `(head, len)` map identically; explicit index witnesses prove `idx < cap` via `qme-smt` + kernel check | Preserves `unique` ring & `once` `Sender`/`Receiver` | **`≥ TS`** (bounded O(1) operations; `TI` forbidden!) |
| **`E12`** | `L1` (Safe mode impl) $\sqsubseteq$ `L2` (Cooperative `Yield`/`Send`/`Recv` ITree protocol) | Gluing invariant maps `unique` ring buffer `(arr, head, len)` to pure `Seq<T>` with explicit slice witness | **`unique` collapses to pure `Seq<T>`**; **`once` `Sender`/`Receiver` preserved** (zero leaks on abortive cancellation via lexical `defer`) | **`LIVE`** |
| **`E23`** | `L2` (ITree protocol + private cooperative scheduler) $\sqsubseteq$ `L3` (`@specs/async_channel_l3.md` ~20-line pure FIFO `Seq<T>`) | Private `provide Yield` scheduler collapses via context-local handler exclusion + Lion fair-scheduler ghost event log | Internal `Yield` collapsed; `once` handles preserved in L3 interface | **`LIVE`** |
| **Composite** | `L0` $\sqsubseteq$ `L3` | Transitive CCR/ITree composition + `ts_lifts_under_live` + WET closure + `L0 LOC / L3 LOC >= 10x` | Full closed-program behavioral refinement + `artifacts/viz/channel_zoom.html` | **`LIVE`** |
