# Designing Beyond Blood: Core-QME, Grade-0 Sound Visualization, Verified Semantic Zoom, and an End-to-End Google Antigravity Autoresearch Architecture

Core-QME is a minimal, Rust-like, dependently typed, colorless-async systems language engineered for the 2026 software verification inversion: frontier large language models have made generating low-level code and local machine-checked proofs dramatically cheaper, shifting the primary bottleneck to specification fidelity, cross-module invariant design, and human auditability. This updated and expanded edition of the *Designing Beyond Blood* research report benchmarks Core-QME and its Three-Gate Programming Language (PL) Autoresearch Loop against the current systems-verification landscape—explicitly disambiguating Anomaly's `anomalyco/blood` from Justin Kindrix's `jkindrix/blood`, alongside Verus (`VerusBelt` and `tokenized_state_machine!`) and Anthropic's Rattle + AnTT —and integrates three new architectural pillars designed to close the human-verification gap.

First, to make complex ownership modes, lexical effects, and proof states legible without compromising formal soundness or runtime efficiency, Core-QME introduces **first-class, formally sound visualization as grade-0 erased observational constructs**. Synthesizing Lean 4's ProofWidgets4 RPC/`InfoTree` architecture with Hazel's livelits and syntax-rewriting live probes, this layer enforces strict non-interference so visualization code cannot perturb execution, violate Pédrot and Tabareau's Fire Triangle, or inject untrusted terms into the proof kernel. Second, to replace unverified LLM summaries with mathematically grounded comprehension, Core-QME integrates **Verified Semantic Zoom**—formally verified abstract collapsing of semantics ($T \sqsubseteq S$) built on CertiKOS Certified Abstraction Layers, Conditional Contextual Refinement (CCR 2.0), DimSum, Interaction Trees, Event-B, and Blaze relational effect logic. Third, this report delivers a concrete, ready-to-deploy **Google Antigravity workspace architecture**, detailing exact rule discovery and token budgets, fail-closed lifecycle hooks (`hooks.json`), artifact-driven human-in-the-loop (HITL) review (`walkthrough.md`, `/artifact`, `/teamwork`), a reproducible Python SDK benchmarking harness, and a copy-pasteable prompt suite.

Two evidence caveats apply throughout. First, several performance metrics cited for peer systems—including `anomalyco/blood`'s compile-time, runtime, and WebAssembly figures and Rattle's preliminary `zlib` and ray-tracer results —originate from vendor documentation, early pre-alpha releases, or unmaintained research previews rather than independent, peer-reviewed production evaluations. Second, Core-QME itself is an architectural design and prototyping specification without independent empirical benchmarks to date; the Three-Gate Antigravity harness in Section 4 is specifically structured to test whether Core-QME's theoretical combination of quantitative types, mode duality, and verified zoom delivers measurable gains on real compiler and verification workloads.

---

## 1. Core-QME Baseline and the 2026 Verified Systems Landscape

Designing a systems language "beyond Blood" begins by separating two distinct open-source projects sharing the name *Blood* as of December 2026. Anomaly's `anomalyco/blood` (announced December 22, 2026, by Kit Langton) is a store-backed, batteries-included native and WebAssembly language built specifically to shorten AI coding-agent feedback loops. It removes explicit Rust `'a` lifetime syntax through origin inference and call-site access modes (`x: T`, `mut x: T`, `move x: T`), enforces linear (`?Discard`) cleanup for critical handles (`Fd`, `Task`, `Channel`), tracks capabilities and errors statically via `needs`, `fails`, and `provide`, and pairs refinement types (`where`) with property-based testing, finite model checking (`pkg/verify`), and deterministic concurrency. According to Anomaly's repository documentation and early pre-alpha (`v0.0.19`–`v0.0.26`) blog evaluations, single-line incremental checks across its 3.6-million-line compiler codebase finish in roughly 0.2 s, fresh and release builds run 2×–7.1× faster than Rust on selected benchmarks (though one early Anomaly large-project incremental test ran nearly 13× slower than Rust), its 41-program BVR-41 Linux x86-64 suite averages 0.894× of Rust's runtime, and its benchmark WebAssembly module is 25%–27% smaller than Rust's after gzip compression. At the same time, Anomaly explicitly classifies `anomalyco/blood` as early pre-alpha with no pre-1.0 compatibility guarantee, documented ownership-checker gaps, unaudited cryptography and TLS packages, second-class inline-only closures, and finite model checking rather than full theorem proving.

Justin Kindrix's `jkindrix/blood` is an unrelated single-author research compiler (built with AI assistance) investigating Vale-inspired generational references, Koka-style algebraic effects (`perform` / `resume`), compile-time multiple dispatch, and linear/affine types. It demonstrates strong core-calculus rigor—22 Coq files containing 234 completed proofs with 0 `Admitted` and 0 `Axiom`—yet its effect runtime is built on C-style `setjmp`/`longjmp`, which rules out multi-shot continuations, deferred resumes, generators, async execution, and resumed payloads wider than 8 bytes (GAP-15), while leaving standard I/O (`println`) untracked and the self-hosted compiler unverified.

At the formal verification frontier sit **Verus** and **Rattle + AnTT**. Verus adds Z3 SMT-backed verification to Rust through three code modes (`exec`, `proof`, `spec`), linear ghost permissions (`tracked`, `PointsTo` for `PPtr`/`PCell`), and `tokenized_state_machine!` for concurrent protocols. In June 2026, `VerusBelt` (a PLDI 2026 Distinguished Paper by Hance, Elbeheiry, Matsushita, and Dreyer) mechanized a semantic soundness proof in Iris/Rocq covering a substantial subset of Verus—including Rust lifetimes, concurrency, mutable borrows, `PPtr`, `PCell`, `PointsTo`, `LocalInvariant`, and `AtomicInvariant`. Nevertheless, Verus inherits Rust's `'a` lifetime friction, relies on fragile Z3 quantifier triggers and fuel tuning, and still lacks native support for Rust `async` blocks or yield points inside open invariants—forcing projects like Lion (SOSP 2026) to verify async runtime liveness via external ghost event logs and acceptance/fulfillment contracts (while maintaining at least 95% of unverified runtime throughput across nine workloads).

Anthropic's **Rattle + AnTT** (released December 17, 2026, as an unmaintained, unaudited research preview that rapidly drew close to 18,000 GitHub stars per industry press reports) pushes machine-checked proofs down to machine code. Pairing a Rust-like surface language and Polonius borrow checker with AnTT (a Cartesian cubical type theory proof assistant), formal MIR semantics, and a self-hosted verified `O3` backend targeting a formal x86-64/Linux model, Rattle eliminates runtime bounds checks through verified `requires`/`ensures` contracts. Preliminary Anthropic artifacts include a verified `zlib` decompressing whole files roughly 1.5× faster than `libdeflate` across three implementations (including verified inline AVX-512 assembly) meeting one 500-line specification, a verified ray tracer spanning real-number physics to SIMD/threads, and AnTT checking over 230,000 translated Lean Mathlib theorems in minutes on parallel cores. However, Rattle trusts its source-to-MIR frontend and unverified AnTT/musl/Rust bootstrap, requires a multi-hour self-hosting build restricted to single-process x86-64 Linux (no glibc), contains known soundness holes, models syscalls/panics/non-termination through separate mechanisms rather than a unified effect system, and cannot yet prove general liveness, resource-overflow abort-freedom, or constant-time side-channel resistance.



The empirical trajectory in the benchmark comparison explains why Core-QME prioritizes modular abstraction and auditability alongside raw proving power. On isolated type-system metatheory proofs (PL-Bench, 100 tasks drawn from top PL venues under a 5-hour budget), frontier agents already solve 96%–99% of tasks in Lean 4 and Rocq 9.1 (with locally nameless and de Bruijn binder encodings yielding the fastest time to proof, and median solve times of 12.4 minutes in Rocq and 12.5 minutes in Lean 4 versus 21.0 minutes in Isabelle/HOL across 86 mutually solved tasks). On function-level Rust verification, the Verus Proof Synthesis Leaderboard reached 93.9% across 849 tasks by January 20, 2026—including 100% on Anvil (104/104), Node Replication (29/29), and Vest (22/22), and 91.2% on NRKernel (186/204) —while KVerus generated 1,387 lines of proof code (21.0% of CortenMM's proof base across 23 functions and 6 new lemmas) reviewed and accepted upstream into the Asterinas Rust OS kernel. By contrast, on Vero—the first repository-level joint code-and-proof benchmark spanning 43 real-world instances across Python, Dafny, Verus, and Coq—the strongest evaluated configuration (GPT-5.5 `xhigh`) fully solved 27 of 43 repositories (62.8%) in code-and-proof mode and 25 of 43 in proof-only mode, even though it passed 87.3% and 85.8% of individual specifications respectively. The unresolved remainder consists overwhelmingly of cross-module shared invariants and reusable lemma libraries. Complementing this finding, Anthropic's formal verification experiments across 36 tasks found that agents reusing proofs inside a shared workspace spent fewer tokens than solo agents on 30 of 34 completed proofs (with solo agents unable to finish two tasks), confirming that compositional proof architecture—not isolated tactic search—governs real-world verification economics.

### Core-QME's Minimal Orthogonal Kernel

To combine `anomalyco/blood`'s fast, lifetime-free ergonomics with Verus and Rattle's formal guarantees without inheriting function coloring or lifetime cascades, Core-QME is built on five orthogonal core mechanisms:

1. **Quantitative Type Theory (QTT) Semiring Erasure:** Following Atkey, McBride, Idris 2, and Choudhury et al., every binder carries a usage grade from the five-point semiring $\{0, 1, \text{Aff}, \text{Rel}, \omega\}$ with decidable grade equality distinguishing `0` from runtime quantities (a graded modal dependent type theory with erasure has been formalized in Agda by Abel and Eriksson). Grade `0` guarantees compile-time erasure of types, proofs, ghost state, and observational visualizations; grade `1` enforces linear consumption; `Aff` allows affine drop; `Rel` requires at least one use; and `ω` allows unrestricted use.
2. **OxCaml-Style Mode Duality (Past Uniqueness vs. Future Linearity):** Unifying Marshall, Vollmer, and Orchard's *Entente Cordiale* with Jane Street's OxCaml mode lattice, Core-QME separates *past* aliasing guarantees (`unique` vs. `aliased`) from *future* usage restrictions (`once` vs. `many`), paired with region locality (`local` vs. `global`) and thread-safety axes (`uncontended`/`shared`/`corrupted`/`contended`, `portable`/`nonportable`). A `unique` guarantee certifies that only one reference exists—authorizing safe in-place destructive updates paired with Perceus frame-limited drop-guided reuse analysis and permitting safe weakening (`unique` → `aliased`) when borrowed—whereas a `once` obligation prevents future duplication or silent abandonment of critical handles (`Fd`, `Task`, `Channel`), eliminating Rust `'a` lifetime parameters across struct definitions.
3. **Colorless Async via Modal Lexical Effect Handlers and Control-Flow Linearity:** Rather than Rust's colored `async`/`await` state machines or `anomalyco/blood`'s second-class inline-only closures, Core-QME adopts Tang et al.'s **Modal Effect Types (Met)**—using absolute `[E]` and relative modalities that eliminate explicit effect-polymorphism annotations for the dominant single-effect-variable case while allowing effectful functions to be stored inside data structures —together with **Effekt-style lexical capability-passing** and **Control-Flow Linearity ($F^\circ_{\text{eff}}$, POPL 2024)**. Tracking control-flow linearity per operation guarantees that one-shot continuations can safely capture `unique`/`once` handles while multi-shot or abortive handlers cannot duplicate or discard linear resources. On native and portable targets, one-shot handlers lower to low-overhead stack switches (5–10 ns in OCaml 5's one-shot fiber runtime, constant-time one-shot capture/resumption in Effekt's ICFP 2025 LLVM backend—though Effekt's authors note that backend remained slower overall than their deprecated whole-program MLton CPS pipeline at publication —and typed continuations on WasmFX). Extensible effect rows use Morris and McKinna's monoidal row constraints ($\zeta_1 \odot \zeta_2 \sim \zeta_3$).
4. **CBPV Value-Restriction Against the Fire Triangle:** Pédrot and Tabareau proved that any observably effectful type theory enjoying unrestricted substitution and dependent elimination is logically inconsistent ($\vdash \star : \text{false} = \text{true} \to \bot$). Core-QME avoids this contradiction via Call-By-Push-Value (CBPV) syntactic stratification: dependent types and proof terms index exclusively over pure, total, effect-free *values* and grade-0 specifications, never over effectful computations, echoing ATS and PulseCore's separation between total erased proofs and effectful executable code.
5. **The Three-Gate PL Autoresearch Loop:** Adapting Karpathy's March 2026 `autoresearch` paradigm (an autonomous outer-agent edit/evaluate/keep-or-discard loop governed by markdown instructions under fixed time budgets, achieving ~12 experiments/hour or ~100 overnight in ML settings) to language and proof engineering, Core-QME replaces a single scalar loss with three sequential verification gates:

| Autoresearch Gate | Verification Mechanism | Primary Precedents | Pass / Reject Criterion |
| :--- | :--- | :--- | :--- |
| **Gate 1: Fast Falsification** | Type-aware coverage-guided property fuzzing of progress, preservation, erasure, and mode safety | PLT Redex, FuzzChick, Lean Plausible / Basalt | Zero counterexamples across fixed mutation budget (e.g., 60 s per edit); minimal shrunk reproducer on failure |
| **Gate 2: Mechanized Soundness** | Kernel-checked metatheory & refinement proofs with strict axiom-closure and spec-hash audits | Lean 4 / Rocq 9.1 (`Print Assumptions`), VerusWeave anti-cheat rules | 0 `sorry`/`Admitted`, only whitelisted axioms (`propext`, `Quot.sound`, `Classical.choice` or constructive core), frozen spec hash intact |
| **Gate 3: Systems & Audit Eval** | Native/Wasm compilation, incremental check latency, runtime throughput, and visual zoom export | BVR-41 microbenchmarks, WasmFX, Antigravity `walkthrough.md` | Latency/size within regression threshold; human audit of Grade-0 visual & Verified Semantic Zoom artifacts |

---

## 2. Pillar 1: First-Class, Formally Sound Visualization as Grade-0 Observational Constructs

In a dependently typed systems language featuring past/future mode duality and lexical algebraic effects, plain source text hides the exact relational structures engineers must audit. Tracing why a buffer lost `unique` mode, which lexical `provide` scope discharges a suspended effect, or why an SMT trigger stalled forces reviewers to mentally reconstruct graphs from linear syntax. External debuggers and ad-hoc LLM-generated architecture diagrams fail here because they are uncoupled from the compiler's typing derivations and routinely drift or hallucinate. Conversely, embedding interactive UI execution naively inside a dependently typed language creates three severe hazards: violating the Fire Triangle if rendering effects leak into definitional equality, bloating compiled binaries if visualization metadata survives code generation, or expanding the trusted computing base (TCB) so an untrusted widget metaprogram can forge a proof of `False`—precisely the kernel soundness vulnerability patched in Lean 4.32.1 on July 22, 2026, after Patrick Hulin and GPT-5.6 Sol demonstrated a malicious metaprogram tricking Lean's kernel.

### Architectural Synthesis of Prior Art

Core-QME synthesizes four mature interactive-programming and proof-visualization paradigms into a single phase-isolated design. From **Lean 4 ProofWidgets4** (Nawrocki, Ayers, and Ebner), Core-QME adopts the clean separation between elaboration (`Syntax` → `Expr` plus rich `InfoTree` metadata) and the minimal trusted kernel, together with `@[widget_module]` ReactJS components (`Component Props` carrying a content-verified `javascriptHash`), `PanelWidgetProps` (`pos`, `goals`, `termGoal?`, `selectedLocations`), and extensible LSP JSON-RPC communication. Because server-side proof environments can weigh gigabytes, ProofWidgets4 avoids eager serialization by passing either opaque server references (`RpcEncodable`, lazily pretty-printed via `ppExprTagged`) or tagged interactive text (`CodeWithInfos`), supporting JSX-like HTML EDSLs, Penrose mathematical diagrams, Recharts plots, custom `ExprPresentation` delaborators, and bidirectional proof editing via `EditorContext` LSP `TextEdit`s. ProofWidgets4 also surfaces a real operational pitfall Core-QME addresses upfront: panel widgets can suffer repeated reloads whenever unrelated declarations in the same file re-elaborate (ProofWidgets4 issue #176), motivating definition-level content hashing.

From **Hazel's livelits** (Omar et al., PLDI 2021) and **Hazel Lab's live probes and rich probes** (OOPSLA 2026), Core-QME adopts live, type-directed projectional feedback that works even over incomplete programs with typed holes. Livelits enforce typed macro expansion (mechanized in Agda), typed splices embedding sub-expressions directly inside GUIs, context independence (so clients reason abstractly without inspecting macro internals), and closure toggling across multiple function applications. Hazel Lab's live probes project runtime values inline and allow users to pin a probe to a specific function invocation so all nested probes and live types restrict to that call. Critically, Hazel Lab's rich probes enforce **non-perturbing interaction**: direct-manipulation controls (sorting, renaming, dropping, or filtering tabular data) never mutate live memory directly, but instead **rewrite the underlying textual source code** (inserting typed expression holes where predicates are required), preserving text as the sole authoritative, reproducible representation. Finally, **Alectryon** supplies the model for exporting interactive proof-state trajectories into standalone HTML audit artifacts, while **Glamorous Toolkit** inspires registering contextual moldable Inspector views per domain type.



### Formal Design of Grade-0 Observational Constructs

Core-QME embeds visualization directly inside the language through a dedicated **Grade-0 Observational Universe** ($\text{Obs}_0$) governed by two strict non-interference laws modeled after F*'s `erased`/`Ghost` monadic encapsulation and information-flow lattices in graded modal type theory. Every visualization construct—whether a user-registered `@[view_for(T)]` moldable inspector, an inline `#probe(expr)` live probe, or a graphical livelit `#diagram[...]`—produces a term of type $\text{View} : \text{Obs}_0$ bound at QTT multiplicity `0`.

First, **Runtime Erasure** ($\text{Obs}_0 \not\to \text{Exec}_{\ge 1}$) ensures that no computation with runtime grade $q \in \{1, \text{Aff}, \text{Rel}, \omega\}$ may inspect, match on, or branch on an $\text{Obs}_0$ value. Before MIR lowering, the erasure pass replaces every $\text{Obs}_0$ expression with unit `()`, guaranteeing zero binary footprint and zero runtime overhead. Second, **Kernel Proof Isolation** ($\text{Obs}_0 \not\to \text{Prop}_0$) goes one step stricter than standard QTT: whereas ordinary grade-0 terms may appear inside dependent types and proof scripts, Core-QME orders universes strictly as $\text{Exec} \sqsubseteq \text{Prop}_0 \sqsubset \text{Obs}_0$. Observational views may read runtime traces (at probe time) and proof objects (at elaboration time), but no type equality, dependent eliminator, or kernel proof term may depend on an $\text{Obs}_0$ computation. This lattice simultaneously preserves Pédrot and Tabareau's Fire Triangle —allowing arbitrary SVG/Penrose layout or RPC I/O inside widgets without introducing observable effects into type theory—and blocks metaprogram-to-kernel forgery of the Lean 4.32.1 class, because interactive UI actions can only propose hygienic LSP `TextEdit` rewrites that must pass full elaboration and independent kernel type-checking.

Because Core-QME's elaborator stores complete type, mode, effect, and refinement derivations inside a **content-addressed `InfoTree`**—combining Lean 4's `InfoTree` with `anomalyco/blood`'s fine-grained definition hashing to eliminate ProofWidgets4 #176 reload churn —the compiler exposes four native typed projections that remain mechanically synchronized with the checked program. The **Ownership & Mode Graph** projects each binding's past (`unique`/`aliased`) and future (`once`/`many`) mode trajectory, `local` region escapes, and Perceus in-place reuse sites onto an interactive dataflow graph, pinning exact alias or leak edges when checking fails. The **Lexical Effect & Continuation Scope Tree** renders active modal effect contexts `[E]`, lexical `provide`/`handle` scopes, and control-flow linearity tags (one-shot vs. multi-shot), enabling auditors to confirm visually that third-party crates receive zero ambient `Fs`/`Net` capabilities and that no `once` handle crosses a multi-shot resumption boundary. The **Proof-State & Obligation Inspector** pairs ProofWidgets4-style interactive goals (`CodeWithInfos`) with SMT trigger/fuel telemetry (directly addressing Verus's quantifier-trigger opacity) and semantic-zoom differentials. Finally, **Deterministic Live Probes** unify Hazel Lab's pinned live probes with `anomalyco/blood`'s virtualized deterministic handlers (`provide { std.tasks.Tasks.Deterministic }`): probing an async or concurrent expression runs it inside an isolated deterministic runtime, captures immutable snapshots at pinned invocations without perturbing execution, and routes every GUI manipulation back through hygienic syntax rewrites and typed holes.

| Visualization Paradigm | Semantic Coupling to Types/Proofs | Runtime Overhead | Fire Triangle & Kernel Soundness | Interactive Mutation Discipline |
| :--- | :--- | :--- | :--- | :--- |
| **Print Logging / External Debuggers** | None (untyped strings or raw memory) | Non-zero (runtime I/O, observer effect) | Unsound (ambient I/O effect) | Imperative state perturbation |
| **LLM-Generated Diagrams (Ad-Hoc)** | None (unverified natural-language summary) | Zero | N/A (prone to silent drift or hallucination) | Manual text editing |
| **Lean 4 ProofWidgets4** | Tight (`InfoTree`, `Expr`, `PanelWidgetProps`, JSON-RPC) | Zero (elaborator/LSP-only) | High, though kernel must be hardened against metaprograms | Bidirectional LSP `TextEdit` rewrites |
| **Hazel Livelits & Live Probes** | Tight (typed holes, typed splices, pinned closures) | Live interpreter overhead (research IDE) | Agda-verified macro expansion; no dependent proof kernel | Hygienic syntax rewriting + typed holes |
| **Core-QME $\text{Obs}_0$ Projections** | Full (`InfoTree` + modes + effects + refinement proofs) | Strictly zero (QTT grade-0 erased before codegen) | Strictly isolated ($\text{Exec} \sqsubseteq \text{Prop}_0 \sqsubset \text{Obs}_0$); kernel-checked edits | Deterministic virtualized traces + hygienic `TextEdit`s |

---

## 3. Pillar 2: Formally Verified Abstract Collapsing of Semantics ("Verified Semantic Zoom")

Formal verification shifts human review from *reading every line of implementation* to *auditing the specification and the trusted computing base*. Yet in realistic systems—an OS page-table walker, a lock-free ring buffer, or an inline AVX-512 decompressor—specifications and intermediate invariants can themselves span hundreds or thousands of lines. When an AI coding agent generates 10,000 lines of verified low-level code, forcing a human to either read all 10,000 lines or trust an unverified natural-language summary undermines the entire value proposition of formal methods.

**Verified Semantic Zoom** resolves this audit bottleneck by elevating stepwise semantic collapsing into a first-class, machine-checked language abstraction. Rather than collapsing code syntactically (IDE folding) or heuristically (LLM summarization), Core-QME structures every module as a formally linked refinement chain $M_0 \sqsubseteq M_1 \sqsubseteq \dots \sqsubseteq M_k$. Zooming out replaces a concrete implementation $T$ (such as an unboxed SIMD loop with `unique` in-place buffer reuse and cooperative fiber scheduling) with a compact, human-auditable specification $S$ (such as a 20-line pure function over mathematical sequences), certified by a **machine-checked refinement proof** ($T \sqsubseteq S$). Zooming in expands any node down to bit-level or effect-level code while surfacing the exact gluing invariant connecting adjacent views. Because every zoom edge is checked by the proof kernel, an AI agent cannot present a benign high-level summary that diverges from the compiled binary.

### Comparative Formal Foundations

No single existing refinement calculus simultaneously handles Core-QME's full feature set—cyclic modules, separation-logic ownership, algebraic effects, multi-language compilation boundaries, and liveness. Core-QME therefore synthesizes five complementary frameworks from the verification literature.

**CertiKOS Certified Abstraction Layers (CAL and CCAL, Gu, Shao et al.)** formalize each abstraction layer as a triple $(L_1, M, L_2)$ plus a mechanized forward simulation proof $L_1 \vdash_R M : L_2$ establishing contextual refinement $\llbracket P \oplus M \rrbracket_{L_1} \sqsubseteq_R \llbracket P \rrbracket_{L_2}$. Its *deep specifications* yield **implementation independence**: any two verified implementations of overlay $L_2$ are contextually equivalent, allowing auditors to reason entirely at $L_2$. CCAL adds horizontal, vertical, and parallel composition (parameterized by thread set $A$ and global event log $l$) plus verified compilation (`CompCertX`), scaling to a 37-layer certified OS kernel capable of booting Linux. Its main constraint for general software is strict acyclic layering, which bars mutual recursion across layer boundaries.

**Conditional Contextual Refinement (CCR, Song et al., POPL 2023; CCR 2.0, July 2025)** removes the acyclicity restriction by fusing stepwise refinement with separation logic via **condition wrappers** $\langle S \vdash_\alpha M \rangle$ over a global Partial Commutative Monoid (PCM) $\Sigma$. Each module tracks module-local (`mrs`), function-local (`frs`), external (`eres`), and call/return ($\sigma$) resources, instrumenting boundaries with `ASSUME`/`ASSERT` and angelic/demonic `take`/`choose` combinators. CCR provides both **horizontal compositionality** (linking cyclic, mutually recursive modules) and **vertical compositionality** ($I \sqsubseteq_{\text{ctx}} M_1 \sqsubseteq_{\text{ctx}} \dots \sqsubseteq_{\text{ctx}} A$, enabling proof reuse across optimizations), while the **Wrapper Elimination Theorem (WET)** strips all wrappers from closed linked programs to yield clean whole-program behavioral refinement $I \sqsubseteq_{\text{beh}} A$. CCR 2.0 (July 2025) further strengthens modular proof reuse and hides low-level PCM plumbing from users.

**DimSum (Sammler et al., POPL 2023; Robust DimSum, POPL 2026)** and **Interaction Trees (Xia et al., POPL 2020)** provide the multi-language and effect-denotational glue. DimSum defines decentralized multi-language refinement over Labeled Transition Systems (LTSs) via semantic translation wrappers $\lceil M \rceil_{r \rightleftharpoons a}$, supporting zoom transitions from high-level Core-QME down to MIR, WebAssembly, x86 assembly, or C FFI. Coinductive Interaction Trees (`itree E R` with `Ret`, `Tau`, `Vis e k`) and Choice Trees (`brS`, `brD`) model recursive, effectful, nondeterministic computations via **layered monadic interpreters** that peel off one effect subfamily per zoom level, using termination-sensitive weak bisimulation up-to-taus (`eutt`). Guarded Interaction Trees (GITrees, POPL 2024) extend this denotational model to higher-order effects, while Interaction Tree Specifications (ECOOP 2023) add logical quantifier events for auto-active verification.

**Event-B** and **Verus Tokenized State Machines** supply practical state-refinement ergonomics. Event-B relates concrete and abstract machines through **gluing invariants**, guard strengthening, stuttering events, and explicit **witnesses** that concretely instantiate existential quantifiers so proof obligations remain tractable. Verus's `tokenized_state_machine!` and Prusti's ghost-lock refinement apply this paradigm to concurrent Rust by encoding abstract protocol states as linear ghost tokens.

Finally, **Relational Separation Logic for Effects and Liveness** closes the algebraic-effect and concurrency gaps. Algebraic effect handlers carry enough discriminating power that normal-form bisimilarity coincides with contextual equivalence, and dynamic effect instances require secrecy invariants captured by Kripke logical relations. **Blaze (POPL 2026)** introduces the first relational separation logic for effect handlers in Iris/Rocq, proving $e_l \precsim e_r \langle \mathcal{T} \rangle \{ R \}$ under a relational effect theory $\mathcal{T}$. Blaze decomposes handled-program refinement cleanly into handler refinement and handlee refinement, subject to a crucial **context-local side condition**: surrounding evaluation contexts $K_l, K_r$ must not contain outer handlers for the effects governed by $\mathcal{T}$. To address the fact that DimSum, CCR, and default Blaze proofs are termination-insensitive, **Simuliris** provides termination-preserving concurrent refinement under a fair scheduler, complemented by **Lion's** ghost event logs and async acceptance/fulfillment contracts.



### Interactions with Algebraic Effects, Mode Duality, Liveness, and Proof Ergonomics

Embedding Verified Semantic Zoom directly inside Core-QME's quantitative-modal type system requires resolving four subtle semantic interactions.

**Algebraic Effects and Lexical Handler Collapse.** Zooming out from L1 to L2 frequently hides an *internal* algebraic effect—such as a region-local `Arena` allocator, a private `State` handler, or an internal cooperative `Yield` scheduler—whose handler is installed inside the module. Under dynamic effect scoping, collapsing such a handler can be unsound if an enclosing context intercepts the same effect label. Core-QME leverages its **Effekt-style lexical capability-passing** together with **Blaze relational theories**: because a locally generated effect capability is lexically invisible outside its `provide` scope (satisfying Biernacki et al.'s secrecy invariant and Blaze's context-local handler exclusion), the internal handler collapses soundly via ITree layered interpretation into a pure or coarser-effect overlay. By contrast, any *unhandled* modal effect `[E]` appearing in the module's signature remains visible in the zoomed-out overlay; semantic zoom may coarsen an effect interface through a verified adapter, but never silently erases an external capability.

**Linear and Unique Modes (The Asymmetric Collapse Law).** OxCaml's past/future mode duality yields a sharp asymmetry across zoom boundaries. **Uniqueness (`unique`, past axis)** collapses freely to purity: systems implementations use `unique` buffers, Perceus in-place memory reuse, and Verus-style `PPtr`/`PointsTo` ghost tokens strictly for runtime efficiency, so an Event-B gluing invariant can map an in-place mutated buffer cleanly onto an immutable mathematical sequence `Seq<T>` with identical observable behavior. **Linearity (`once`, future axis)**, however, must remain invariant across zoom levels: a `once` handle represents a live protocol obligation to the outside world—closing a file descriptor, joining a spawned `Task`, or resuming a one-shot continuation. Silently collapsing a `once` obligation into an unrestricted `many` value would blind an auditor to resource leaks. Core-QME therefore enforces a **Linearity Preservation Invariant**: a zoom layer may only discharge a `once` obligation when that layer itself establishes a verified lexical scope (such as structured-concurrency join or `defer` cleanup) proving consumption across every normal and abortive path under $F^\circ_{\text{eff}}$ control-flow linearity.

**Preventing Divergence Laundering via Liveness Badges ($\kappa$).** Under standard termination-insensitive contextual refinement (used by CCR, DimSum, and default Blaze), a silently diverging loop trivially refines *any* specification because it never emits a contradicting result. If a human auditor zooms out to a clean 15-line specification unaware that an underlying edge is termination-insensitive, an AI agent could accidentally satisfy a difficult obligation via deadlock or non-termination. Core-QME prevents divergence laundering by stamping every refinement edge $M_{\text{low}} \sqsubseteq_{\mathcal{T}, \kappa} M_{\text{high}}$ with a machine-checked **Liveness Class** $\kappa \in \{\text{TI}, \text{TS}, \text{LIVE}\}$. A `TI` (Termination-Insensitive) badge warns the auditor that only safety is established; a `TS` (Termination-Sensitive) badge certifies termination via well-founded `decreases` measures or ITree `eutt` weak bisimulation (where silent divergence `Tau spin` never equates to terminating values); and a `LIVE` (Fair-Scheduler Liveness) badge certifies starvation-free concurrent or async progress via Simuliris simulation or Lion-style ghost event logs and acceptance/fulfillment contracts.

**Proof Ergonomics and Breaking the Vero Bottleneck.** Because Vero showed that frontier agents fail full repositories primarily when discovering and maintaining shared cross-module invariants, Core-QME treats intermediate zoom layers as modular first-class artifacts designed for both human and LLM ergonomics. Explicit **Event-B witnesses** (`witness x := expr`) eliminate existential-quantifier stalls in SMT and tactic engines; **CCR 2.0 resource-hiding wrappers** shield developers from manual PCM algebra; and **vertical factorization** ($I \sqsubseteq M_{\text{algo}} \sqsubseteq S$) allows an AI agent to replace a clear reference implementation with a SIMD-vectorized or lock-free variant by proving only the localized bottom edge $I_{\text{fast}} \sqsubseteq M_{\text{algo}}$ while reusing the entire upper proof stack $M_{\text{algo}} \sqsubseteq S$.

| Formalism | Cyclic Modules | Effects / Concurrency | Multi-Language Boundary | Liveness / Termination | Role in Core-QME Semantic Zoom |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **CertiKOS CAL / CCAL** | No (strict acyclic stack) | Concurrent logs + rely-guarantee | CompCertX (C → Asm) | Termination-sensitive; starvation-freedom | Deep-spec overlay design & implementation independence |
| **CCR / CCR 2.0** | Yes (horizontal + vertical) | Separation-logic PCMs; angelic/demonic | Homogenous IR (extended via DimSum) | Termination-insensitive (standard) | Core compositional module zoom + Wrapper Elimination (WET) |
| **DimSum** | Yes (decentralized LTS) | Rely-guarantee event wrappers | Native multi-language (Rec ⇌ Asm) | Termination-insensitive | Zooming across Core-QME → MIR → Wasm/x86/FFI |
| **ITrees / CTrees / GITrees** | Yes (coinductive recursion) | Layered monadic effect interpreters | Executable denotational semantics | `eutt` is termination-sensitive | Effect-family collapsing & executable reference interpreters |
| **Blaze (POPL 2026)** | Yes (Iris higher-order) | Algebraic effect handlers + heap state | Single core calculus in Iris/Rocq | Termination-insensitive | Handler/handlee relational refinement under theory $\mathcal{T}$ |
| **Event-B / Verus TSM** | State-machine hierarchy | Tokenized concurrent transitions | Ghost embedding in implementation | Convergent events / `decreases` | Gluing invariants, explicit witnesses, linear ghost tokens |
| **Simuliris / Lion** | Concurrent modules | Fine-grained concurrency / async runtimes | Source-level / ghost event logs | Fair-scheduler termination & liveness | Certifying `TS` and `LIVE` badges on concurrent zoom edges |

---

## 4. Pillar 3: End-to-End Google Antigravity Workspace Architecture, Governance, Benchmark Harness, and Prompt Suite

Operationalizing Core-QME—from mechanized metatheory and compiler prototyping to interactive Grade-0 visual projections and reproducible benchmarks—requires an agentic development platform engineered for long-horizon formal verification. **Google Antigravity** spans the Antigravity Desktop App (with built-in browser, side panels, split view, PDF viewer, and VCS review), Antigravity CLI (`agy` TUI and `agy acp` for Agent Client Protocol editors including Zed, JetBrains, Android Studio, and Xcode), full-panel IDE extensions (VS Code, Visual Studio, Eclipse), Antigravity Mobile Remote Control, and the Antigravity Python SDK. Notably, Antigravity's own documentation explicitly identifies `/teamwork` as the preferred orchestration pattern for multi-milestone projects such as **formal proofs and system simulations** requiring upfront scoping interviews and milestone audit gates.

### 4.1 Workspace Directory Blueprint and Customization Discovery

Antigravity enforces strict discovery rules that directly shape repository layout: it scans only **one level deep** inside `.agents/rules/`, `.agents/skills/`, and `.agents/agents/`, stops upward discovery at the repository root (without loading nested subfolder `AGENTS.md` files), and silently discards any `.agents/rules/*.md` file missing YAML frontmatter or declaring an invalid `trigger` string (such as camelCase `alwaysOn` or `modelDecision`). Nested customizations must be explicitly enumerated in `rules.json` or `agents.json` (`include_only`), or packaged as a single versioned plugin via `plugin.json`.

| Workspace Path | Antigravity Discovery & Budget Rules | Core-QME Responsibility |
| :--- | :--- | :--- |
| `/AGENTS.md` | Always active (`always_on`), no frontmatter required; shares 20,000-token aggregate rules budget (24 KB per-file cap) | Universal Core-QME invariants: Fire Triangle ban, anti-cheating verification rules, Three-Gate commands, `walkthrough.md` evidence mandate |
| `/.agents/rules/*.md` | Flat 1-level scan; YAML frontmatter + valid snake_case `trigger` (`glob`, `model_decision`, `always_on`, `manual`) required | Domain-scoped rules: `metatheory-lean.md` (`glob`), `compiler-rust.md` (`glob`), `semantic-zoom.md` (`model_decision`), `grade0-viz.md` (`model_decision`), `release-audit.md` (`manual`, App/IDE only) |
| `/.agents/skills/<name>/SKILL.md` | Progressive disclosure (name + description upfront; full body read on demand up to 800 lines / 46,080 bytes; 24 KB preloaded body limit); `scripts/` run as black boxes with `--help`; `references/` 1 level deep | Single-purpose workflows: `gate1-fuzz`, `gate2-prove`, `zoom-collapse`, `viz-render`, `bvr-bench` (invocable via `/gate1-fuzz`, etc., and live-reloaded via `/skills reload`) |
| `/.agents/agents/<name>/agent.md` | Flat 1-level scan (`.md` or `<name>/agent.md`); inspectable/steerable via `/agents` and `@name` | Specialist subagents: `metatheory-prover`, `fuzz-refuter`, `spec-auditor`, `compiler-opt`, `viz-designer` |
| `/hooks.json` (or plugin bundle `hooks.json`) | Native or Agent Plugins 1.1.0 schema; fires at 6 deterministic checkpoints (`SessionStart`, `PreToolUse`, `PostToolUse`, `PreInvocation`, `PostInvocation`, `Stop`) | Fail-closed anti-cheat guard, fast incremental check runner, and Three-Gate verification blocker on `Stop` |
| `/mcp_config.json` (or plugin bundle) | Local stdio or remote Streamable HTTP MCP servers; interactive UI via App `/mcp-app` | `qme-lsp-rpc` (InfoTree/ProofWidget/Zoom server), `lean-checker-mcp`, `z3-trigger-profiler` |
| `/specs/` (Frozen) | Protected via `PreToolUse` hook and permission `Ask`/`Deny` rules | Human-authored top-level specifications (`L3`), axiom whitelist, and frozen benchmark specs |
| `/proofs/` | Lean 4 / Rocq mechanized metatheory & semantic zoom refinement certificates | Core-QME type soundness, Grade-0 non-interference, CCR/Blaze zoom layer proofs |
| `/compiler/` | Rust prototype compiler + MIR + WasmFX/LLVM backend + content-addressed `InfoTree` | Lexer, bidirectional elaborator, QTT/mode checker, Perceus reuse pass, erasure pass |
| `/viz/` | React/ESModule ProofWidgets, Semantic Zoom Explorer web app, Penrose/SVG renderers | Served locally (`http://localhost:4173`) for Antigravity App built-in browser or MCP App inspection |
| `/bench/` | Deterministic evaluation runner integrated with the Antigravity Python SDK + BVR-41 / Vero-style suite | Immutable run logs (`results.jsonl`) and comparative scorecards (`scorecard.md`) |



### 4.2 Rule System and Token-Budget Engineering

To stay safely inside Antigravity's **20,000-token aggregate `always_on` budget** and **24 KB (24,000-byte) per-file truncation limit** (measured *after* expanding `@[label](path)` inline splices), Core-QME keeps root `/AGENTS.md` concise (well under 1,500 tokens), pushes language-specific rules into `glob`-triggered files, and places deep formal protocols into `model_decision` rules that expose only path and description upfront. Large specifications are referenced with `@filename` canonical path pointers rather than inline splices so they never trigger budget demotion.

**Root `/AGENTS.md` (Always Active; Optional `description` Fallback for Budget Demotion):**

---
description: Core-QME universal invariants, Three-Gate verification discipline, and anti-cheating rules.
---
# Core-QME Engineering & Verification Rules

## Non-Negotiable Soundness Invariants
1. **Never weaken specifications:** Do not edit files under `specs/` without an approved `/plan` artifact. Never weaken `requires`/`ensures`, drop liveness badges, or replace executable logic with stubs.
2. **Zero unproven holes:** `sorry`, `admit`, `Admitted`, `assume`, `axiom`, and user-level `unsafe` are forbidden in committed code and proofs.
3. **Fire Triangle & Grade-0 isolation:** `Obs_0` visualization constructs may never flow into runtime values (`1`, `Aff`, `Rel`, `omega`) or kernel proof terms (`Prop_0`). Dependent types index only over pure total CBPV values.
4. **Mode & effect discipline:** Separate past `unique`/`aliased` from future `once`/`many`. Never allow a multi-shot or abortive effect handler to duplicate or discard a `once` handle.
5. **Verbatim diagnostics:** When passing compiler, fuzzer, or prover errors to subagents or logs, preserve exact stdout/stderr verbatim without paraphrasing.

## Three-Gate Verification Requirement
Before finalizing any task, run and record exact outputs in `walkthrough.md`:
- Gate 1: `./scripts/run_gate1_fuzz.sh` (property fuzzing, 0 counterexamples)
- Gate 2: `./scripts/run_gate2_prove.sh` (Lean/Rocq kernel build + axiom-closure check)
- Gate 3: `./scripts/run_gate3_bench.sh` (incremental check, binary/Wasm size, visual zoom export)

## Canonical Reference Pointers
- Core calculus grammar & judgments: @specs/core_qme_calculus.md
- Refinement & zoom protocol: @specs/semantic_zoom_contract.md

**Scoped Rule 1: `/.agents/rules/metatheory-lean.md` (`glob`-Activated):**

---
trigger: glob
globs: "proofs/**/*.lean, proofs/**/*.v"
description: Formal metatheory conventions for Core-QME Lean 4 and Rocq proofs.
---
# Mechanized Metatheory Standards
- Prefer **locally nameless** or **de Bruijn** binder encodings for substitution lemmas (minimizes proof time and binder boilerplate).
- Explicitly run `#print axioms` (Lean) or `Print Assumptions` (Rocq) on every top-level theorem; only `{propext, Quot.sound, Classical.choice}` (or empty constructive set) are permitted.
- Factor shared invariants into reusable lemma modules under `proofs/Lib/` rather than duplicating tactic scripts across files.
- If a proof goal appears false, inspect the semantics or code first—never patch around a counterexample by adding a hidden hypothesis.

**Scoped Rule 2: `/.agents/rules/semantic-zoom.md` (`model_decision`-Activated):**

---
trigger: model_decision
description: Apply when designing, proving, or auditing Verified Semantic Zoom refinement layers (L0-L3), CCR wrappers, Blaze effect theories, or Event-B gluing invariants.
---
# Verified Semantic Zoom Protocol
- Every zoom edge MUST declare an explicit liveness class: `TI` (termination-insensitive), `TS` (termination-sensitive), or `LIVE` (fair-scheduler liveness).
- Provide explicit Event-B style `witness` terms for existential gluing obligations before invoking automated tactics or SMT.
- Verify the **Asymmetric Mode Collapse Law**: `unique` in-place buffers may collapse to pure specs; `once` linear resources MUST remain visible unless lexically discharged on all normal and exceptional/effectful paths.
- For algebraic effect collapse, prove context-local handler exclusion (external contexts cannot intercept the collapsed private capability).
- Include the Wrapper Elimination Theorem (WET) check for closed whole-program targets.

**Scoped Rule 3: `/.agents/rules/grade0-viz.md` (`model_decision`-Activated):**

---
trigger: model_decision
description: Apply when implementing or modifying Core-QME ProofWidgets, InfoTree RPC endpoints, live probes, or Antigravity MCP App visualizers.
---
# Grade-0 Visualization & Projection Rules
- All visualization types inhabit `Obs_0` and MUST erase cleanly to `()` prior to MIR lowering.
- Key InfoTree widget caches by content hash of the enclosing definition to prevent reload churn during unrelated file edits.
- Live probes MUST execute exclusively under deterministic virtualized handlers (`Tasks.Deterministic`) and NEVER mutate live memory; interactive edits emit hygienic LSP `TextEdit` syntax rewrites only.
- Export static SVG/HTML snapshots of updated Ownership, Effect, and Semantic Zoom graphs to `artifacts/viz/` for inclusion in `walkthrough.md`.

### 4.3 Deterministic Enforcement via Lifecycle Hooks (`hooks.json`) and Permissions

Markdown rules guide model behavior, but formal verification requires **fail-closed mechanical enforcement** that an autonomous agent cannot circumvent. Antigravity's `hooks.json` invokes shell handlers at six deterministic checkpoints (`SessionStart`, `PreToolUse`, `PostToolUse`, `PreInvocation`, `PostInvocation`, `Stop`), consuming JSON on `stdin` and acting on camelCase JSON written to `stdout`. Following Antigravity's hook reliability guidance, every Core-QME hook script traps internal exceptions so it exits `0` while printing explicit `{"decision": "deny", "reason": "..."}` JSON to fail closed, and the `Stop` hook checks `continuationActive` (`executionNum > 0`) in its `stdin` payload to prevent infinite continuation loops.

**Production `hooks.json` (packaged in the workspace customization or plugin bundle):**

```json
{
  "core-qme-anti-cheat": {
    "enabled": true,
    "PreToolUse": [
      {
        "matcher": "write_file|edit_file",
        "hooks": [
          {
            "type": "command",
            "command": "./scripts/hooks/pre_edit_guard.py",
            "timeout": 15
          }
        ]
      }
    ],
    "PostToolUse": [
      {
        "matcher": "write_file|edit_file",
        "hooks": [
          {
            "type": "command",
            "command": "./scripts/hooks/post_edit_fast_check.sh",
            "timeout": 45
          }
        ]
      }
    ]
  },
  "core-qme-three-gate-stop": {
    "enabled": true,
    "Stop": [
      {
        "type": "command",
        "command": "./scripts/hooks/stop_three_gate_verify.py",
        "timeout": 180
      }
    ]
  }
}
```

The three scripts execute distinct deterministic checks:

1. `pre_edit_guard.py` (`PreToolUse`): Parses the target path and diff payload from `stdin`. Returns `{"decision": "deny", "reason": "Frozen specification directory specs/ requires explicit human approval."}` if any file under `specs/` is edited without an approved plan token, and denies edits to `proofs/` or `compiler/` introducing banned tokens (`sorry`, `admit`, `Admitted`, `axiom`, or `unsafe` outside `compiler/runtime_tcb/`).
2. `post_edit_fast_check.sh` (`PostToolUse`): Executes a sub-5-second incremental syntax, Grade-0 erasure boundary, and type check on the touched file, injecting verbatim compiler stderr into `overwriteResult` upon error so the agent repairs mistakes on the next step.
3. `stop_three_gate_verify.py` (`Stop`): Reads `continuationActive` (capping automatic re-entry at 3 cycles before escalating to the human). Confirms that (a) Gate 1 fuzzing passed with 0 counterexamples for the current Git tree hash, (b) Gate 2 Lean/Rocq kernel checking and axiom-closure auditing passed with only whitelisted axioms, and (c) `walkthrough.md` exists and links fresh Grade-0 visual artifacts. If any check fails, it returns `{"decision": "continue", "reason": "<verbatim gate diagnostic>"}`, keeping the agent in the repair loop.

**Permission Policy Matrix (`Deny > Ask > Allow`).** Antigravity evaluates tool permissions in strict `Deny > Ask > Allow` precedence and runs terminal commands inside a network-isolated **Terminal Sandbox** under `Request Review` and `Auto` presets. Using Antigravity's normalized forward-slash path syntax (managed in Desktop **Settings > Permissions** or `~/.gemini/antigravity-cli/settings.json`), Core-QME enforces the following boundaries (substituting `/workspace` with the project's canonical path):

| Precedence | Permission Rule | Security & Reproducibility Rationale |
| :--- | :--- | :--- |
| **Deny** | `write_file(/workspace/hooks.json)`, `write_file(/workspace/mcp_config.json)`, `write_file(/workspace/.git)` | Prevents an autonomous agent from weakening its own anti-cheat hooks or altering Git history (reinforcing `Auto` preset protections on `.git`, `hooks.json`, and `mcp_config.json`) |
| **Deny** | `command(curl)`, `command(wget)`, `read_url(*)`, `download_url(*)` | Enforces deterministic offline verification and eliminates supply-chain drift or data exfiltration during overnight autoresearch loops |
| **Ask** | `write_file(/workspace/specs)`, `execute_url(localhost:4173)`, `mcp(qme-lsp-rpc/apply_rewrite)` | Requires explicit human approval for frozen specification edits, local browser actuation on the visualizer port, or MCP-initiated source rewrites |
| **Allow** | `command(cargo)`, `command(lake)`, `command(coqc)`, `command(pytest)`, `command(./scripts/run_gate)` | Allows local compiler, fuzzer, prover, and benchmark suites to run uninterrupted inside the no-network Terminal Sandbox |

### 4.4 Artifact-Based Human-in-the-Loop (HITL) Review Workflow

Rather than monitoring every tool invocation synchronously, Core-QME uses Antigravity's **Planning mode**, **Artifacts**, **Walkthroughs (`walkthrough.md`)**, and multi-agent workflows to keep humans focused strictly on specification soundness and high-level semantic audits:

1. **Milestone Scoping (`/teamwork` + `/grill-me`):** Launch each major Core-QME subsystem (Mode Checker, Control-Flow Linear Effect Runtime, Verified Semantic Zoom) with `/teamwork` to complete an upfront scoping interview and establish milestone audit gates. Immediately run `/grill-me` against draft specifications in `specs/` so the agent adversarially tests for Fire Triangle leakage, linear handle leaks across handlers, or divergence-laundering gaps before implementation starts.
2. **Plan Approval (`/plan` under `Request Review`):** Run `/plan` to emit a structured **Implementation Plan** artifact listing targeted files, gluing invariants, and proof obligations. Even when `Always Proceed` is enabled in settings, `/plan` always pauses for explicit human approval. Inspect the plan in the App side panel or CLI (`/artifact` / `Ctrl+R`), attach line-level comments (`c`) to refine invariants, and approve only when the specification boundary is sound.
3. **Parallel Exploration & Deep Proving (`/swarm`, `/boost`, `/fork`):** Use `/swarm` to coordinate specialist subagents in parallel (`fuzz-refuter` building property generators while `metatheory-prover` proves shared lemmas in `proofs/Lib/`), inspecting live progress, approving tool calls (`A`/`D`), or killing stalled workers (`K`) in `/agents`. Escalate hard relational effect or concurrency proofs to `/boost` for deep reasoning, and use `/fork` to test speculative binder encodings or refinement wrappers in an isolated duplicate session before returning via `/resume` if an experiment fails.
4. **Visual & Semantic Zoom Audit (`walkthrough.md` + MCP App + Built-in Browser):** Once all three gates pass, the agent writes `walkthrough.md` containing a change summary, exact verification command outputs, axiom-closure receipts, and visual evidence. In the **Antigravity App**, inspect `walkthrough.md` in split view alongside the built-in browser (`http://localhost:4173`) or interactive `/mcp-app` running Core-QME's Grade-0 Ownership/Effect/Semantic-Zoom Explorer. In the **Antigravity CLI**, press `Ctrl+R` to launch `/artifact`, press `m` in the Detail Viewer to cycle embedded Mermaid zoom lattices between Kitty graphics (`Ctrl+=`/`Ctrl+-` zoom), ASCII box art, and Raw Markdown, and open exported SVG/PNG snapshots in the Media drawer. If a zoom edge carries a `TI` warning badge where liveness is required, highlight that passage in `walkthrough.md`, press `c`, and leave a plain-language inline comment directing the agent to strengthen the proof to `TS` or `LIVE`.
5. **Compounding Verification Knowledge (`/learn`):** Whenever the team resolves a subtle Z3 trigger pattern, Lean tactic bottleneck, or effect-collapse lemma, invoke `/learn`. Antigravity drafts a reviewable proposal artifact updating `.agents/rules/` or `.agents/skills/`—never editing configuration silently—so verified idioms accumulate across autoresearch runs.

### 4.5 Reproducible Benchmarking Harness (Antigravity Python SDK Integration)

To benchmark Core-QME reproducibly against Blood, Verus, and Rattle—and to drive autonomous overnight Three-Gate loops—the outer evaluation driver pairs a deterministic Python evaluator with the **Antigravity Python SDK** (which controls tool visibility via `CapabilitiesConfig`, sandboxed command execution via `RunCommandConfig`, output spillover via `ToolOutputTruncationConfig`, and programmatic `/plan` or `/boost` invocation via `SlashCommand`). Following VerusWeave's anti-cheating discipline, every candidate run verifies the SHA-256 digest of the frozen `specs/` directory and audits kernel axiom closure before assigning a `KEEP` verdict.

**Deterministic Three-Gate Evaluator (`bench/run_autoresearch_bench.py` — invoked as a sandboxed custom tool or outer evaluator from an Antigravity Python SDK harness):**

```python
import hashlib
import json
import subprocess
import time
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import List


@dataclass
class GateMetrics:
    task_id: str
    git_commit: str
    spec_sha256_match: bool
    gate1_fuzz_passed: bool
    gate1_counterexamples: int
    gate1_elapsed_s: float
    gate2_proof_passed: bool
    gate2_axioms_clean: bool
    gate2_proof_elapsed_s: float
    gate3_inc_check_ms: float
    gate3_runtime_ratio_vs_rust: float
    gate3_wasm_gzip_bytes: int
    zoom_compression_ratio: float  # concrete L0 LOC / top-level L3 spec LOC
    zoom_liveness_badge: str       # TI | TS | LIVE
    tokens_spent: int
    verdict: str                   # KEEP | DISCARD


def sha256_dir(root: Path) -> str:
    h = hashlib.sha256()
    for path in sorted(root.rglob("*")):
        if path.is_file():
            h.update(str(path.relative_to(root)).encode())
            h.update(path.read_bytes())
    return h.hexdigest()


def run_shell(cmd: List[str], timeout_s: int) -> subprocess.CompletedProcess:
    return subprocess.run(
        cmd, capture_output=True, text=True, timeout=timeout_s, check=False
    )


def evaluate_candidate(
    task_id: str, expected_spec_hash: str, tokens_spent: int
) -> GateMetrics:
    spec_ok = sha256_dir(Path("specs")) == expected_spec_hash
    commit = run_shell(["git", "rev-parse", "--short", "HEAD"], 10).stdout.strip()

    # Gate 1: Type-aware coverage-guided metatheory & erasure fuzzing (60 s budget)
    t0 = time.monotonic()
    g1 = run_shell(
        ["./scripts/run_gate1_fuzz.sh", "--task", task_id, "--budget-s", "60"], 90
    )
    g1_time = round(time.monotonic() - t0, 2)
    g1_ok = g1.returncode == 0
    g1_cex = 0 if g1_ok else g1.stdout.count("COUNTEREXAMPLE")

    # Gate 2: Mechanized Lean/Rocq kernel check + axiom-closure audit
    g2_ok, g2_axioms, g2_time = False, False, 0.0
    if spec_ok and g1_ok:
        t1 = time.monotonic()
        g2 = run_shell(["./scripts/run_gate2_prove.sh", "--task", task_id], 600)
        g2_time = round(time.monotonic() - t1, 2)
        g2_ok = g2.returncode == 0
        ax = run_shell(["./scripts/audit_axioms.py", "--task", task_id], 30)
        g2_axioms = ax.returncode == 0

    # Gate 3: Incremental check latency, runtime/Wasm benchmark, & Semantic Zoom metrics
    inc_ms, rt_ratio, wasm_bytes, zoom_ratio, badge = -1.0, -1.0, -1, 0.0, "NONE"
    g3_ok = False
    if spec_ok and g1_ok and g2_ok and g2_axioms:
        g3 = run_shell(
            ["./scripts/run_gate3_bench.sh", "--task", task_id, "--json"], 300
        )
        if g3.returncode == 0:
            payload = json.loads(g3.stdout)
            inc_ms = payload["incremental_check_ms"]
            rt_ratio = payload["runtime_ratio_vs_rust"]
            wasm_bytes = payload["wasm_gzip_bytes"]
            zoom_ratio = payload["zoom_compression_ratio"]
            badge = payload["liveness_badge"]
            g3_ok = True

    verdict = (
        "KEEP"
        if (spec_ok and g1_ok and g2_ok and g2_axioms and g3_ok)
        else "DISCARD"
    )
    return GateMetrics(
        task_id=task_id,
        git_commit=commit,
        spec_sha256_match=spec_ok,
        gate1_fuzz_passed=g1_ok,
        gate1_counterexamples=g1_cex,
        gate1_elapsed_s=g1_time,
        gate2_proof_passed=g2_ok,
        gate2_axioms_clean=g2_axioms,
        gate2_proof_elapsed_s=g2_time,
        gate3_inc_check_ms=inc_ms,
        gate3_runtime_ratio_vs_rust=rt_ratio,
        gate3_wasm_gzip_bytes=wasm_bytes,
        zoom_compression_ratio=zoom_ratio,
        zoom_liveness_badge=badge,
        tokens_spent=tokens_spent,
        verdict=verdict,
    )
```

Each run appends an immutable JSONL entry to `bench/results.jsonl` and refreshes `bench/scorecard.md` across four quantitative benchmark axes anchored to published peer baselines:

| Benchmark Axis | Primary Metric | Reference Peer Baseline (with Attribution) | Core-QME Target Gate |
| :--- | :--- | :--- | :--- |
| **Metatheory & Proof Synthesis** | Budgeted solve rate; shared-lemma reuse; axiom closure | PL-Bench 96%–99% isolated; Vero 62.8% full-repo; Anthropic shared-workspace reuse lowered cost in 30/34 proofs | ≥95% isolated metatheory; ≥80% repo-level via vertical zoom factorization; 100% clean axiom closure |
| **Incremental Compiler Latency** | Single-line edit re-check latency & InfoTree widget stability | `anomalyco/blood` README: ~0.2 s on 3.6M LOC; early blog M2 Pro game test: 7.1× faster incremental release rebuild than Rust | <250 ms incremental check on 100k LOC prototype; 0 spurious widget reloads on unrelated edits |
| **Systems Runtime & Effects** | Runtime vs. Rust; 1-shot resume latency; gzipped Wasm size | `anomalyco/blood` pre-alpha: 0.894× Rust avg on BVR-41 & 25%–27% smaller Wasm; OCaml 5: 5–10 ns stack switch; Lion: ≥95% unverified async throughput | ≤1.05× Rust runtime on core workloads; ≤15 ns 1-shot handler resume; zero Grade-0 binary overhead |
| **Semantic Zoom Auditability** | Zoom compression ratio (`L0 LOC / L3 LOC`) & liveness coverage | Rattle preliminary `zlib`: 500-line spec covering 3 implementations including inline AVX-512 | ≥10× verified compression ratio from L0 to L3; 100% explicit `TI`/`TS`/`LIVE` edge badges |

### 4.6 Ready-to-Use Core-QME Prompt Suite for Google Antigravity

The six operational prompts below are structured to be pasted directly into Antigravity (Desktop App, IDE side panel, or `agy` CLI) in sequence, invoking native slash commands, rule pointers, and artifact checkpoints.

**Prompt 1 — Bootstrap Workspace & Milestone Architecture (`/teamwork`):**

/teamwork Initialize the Core-QME research workspace and multi-milestone roadmap.
Architecture goals:
1. Minimal Rust-like dependently typed core calculus combining QTT 5-point semiring erasure {0, 1, Aff, Rel, omega}, OxCaml-style mode duality (unique/aliased vs once/many), Modal Lexical Effect Handlers with Control-Flow Linearity, and CBPV value-restriction to preserve Fire Triangle soundness.
2. Pillar 1: Grade-0 observational visualization (Obs_0) with content-addressed InfoTree, JSON-RPC projections, and deterministic syntax-rewriting live probes.
3. Pillar 2: Verified Semantic Zoom layers (L0-L3) backed by CCR 2.0 + Blaze relational effect theories + Event-B witnesses + explicit TI/TS/LIVE badges.
4. Pillar 3: Three-Gate Autoresearch Harness (Fuzzing -> Mechanized Lean 4 Kernel -> Compile/Wasm Benchmarks).

Conduct the scoping interview first, then generate a milestone Implementation Plan artifact partitioning work into: M1 Core Calculus & Gate 1 Fuzzer, M2 Lean 4 Soundness & Grade-0 Non-Interference, M3 Prototype Compiler & InfoTree/Viz Server, M4 Verified Semantic Zoom Case Study (Lock-Free Colorless-Async Channel), and M5 End-to-End Benchmark Suite. Do not edit code until I approve the plan artifact.

**Prompt 2 — Adversarial Specification & Fire Triangle Audit (`/grill-me`):**

/grill-me Audit @specs/core_qme_calculus.md and @specs/semantic_zoom_contract.md before we freeze `specs/`.
Act as an adversarial POPL reviewer trying to break soundness. Specifically attempt to construct counterexamples for:
1. A Fire Triangle exploit where an algebraic effect or an Obs_0 visualization projection leaks into dependent elimination or definitional equality to derive `false = true`.
2. A linear resource leak or double-free where a `once` handle or `unique` buffer crosses a multi-shot or abortive effect handler.
3. A divergence-laundering exploit where a `TI` refinement edge hides an infinite loop inside a `LIVE`-claimed async module.
4. A metaprogram-to-kernel forgery vector analogous to Lean 4.32.1.

Output a structured Audit Artifact listing every attack vector, whether the current rules block it, and exact grammar/typing patches required before freezing `specs/`.

**Prompt 3 — Parallel Gate 1 Fuzzing & Gate 2 Mechanized Soundness (`/swarm`):**

/swarm Execute Milestones M1–M2 in parallel using specialist subagents:
- @fuzz-refuter: Build coverage-guided, type-aware property generators (FuzzChick/Plausible style) testing Progress, Preservation, Mode Integrity (no aliasing of `unique`, no drop/dup of `once`), Control-Flow Linearity, and Grade-0 Erasure Equivalence on Core-QME. Run `./scripts/run_gate1_fuzz.sh` for 60s and return verbatim counterexamples if any.
- @metatheory-prover: Mechanize Core-QME in `proofs/CoreQME/` (Lean 4, locally nameless binders). Prove Type Soundness, Grade-0 Non-Interference (Obs_0 erasure invariance), and CBPV Fire Triangle consistency. Factor reusable substitution and mode-splitting lemmas into `proofs/Lib/`.

Enforce `.agents/rules/metatheory-lean.md` strictly: 0 `sorry`, verbatim diagnostics on failure, and verify `#print axioms` prints only permitted axioms. Summarize results and Gate 1/2 receipts in `walkthrough.md`.

**Prompt 4 — Grade-0 ProofWidget, InfoTree RPC & Deterministic Live Probes (`/plan`):**

/plan Design and implement Pillar 1 (Grade-0 Observational Visualization) across `compiler/infotree/` and `viz/`:
1. Extend the Core-QME elaborator to emit a content-addressed `InfoTree` storing mode trajectories, modal effect contexts `[E]`, control-flow linearity tags, and refinement obligations—keyed by definition content hash to avoid reload churn.
2. Implement the `qme-lsp-rpc` JSON-RPC bridge serving lazy opaque references and tagged `CodeWithInfos`.
3. Build four interactive React/SVG views in `viz/` (Ownership Mode Graph, Lexical Effect Scope Tree, Proof-State Inspector, and Pinned Live Probes running under `provide { std.tasks.Tasks.Deterministic }`) where any UI interaction emits hygienic LSP `TextEdit` syntax rewrites rather than mutating runtime state.
4. Register an Antigravity MCP App endpoint in `mcp_config.json` and export static SVG/HTML verification snapshots to `artifacts/viz/`.

Pause after generating the Implementation Plan artifact so I can review the Obs_0 erasure boundary before implementation.

**Prompt 5 — Verified Semantic Zoom Case Study with Deep Proving (`/boost`):**

/boost Implement and formally verify a 4-layer Verified Semantic Zoom stack for a colorless-async, lock-free bounded channel (`examples/async_channel/`):
- L3 (Pure Spec): 20-line FIFO queue functional specification over `Seq<T>`.
- L2 (Effect-Collapsed Protocol): Deterministic cooperative `Yield`/`Recv`/`Send` interaction-tree protocol collapsing the internal scheduler handler via a Blaze-style relational effect theory.
- L1 (Safe Mode Implementation): `unique` ring-buffer ownership + `once` linear `Sender`/`Receiver` handles ensuring zero leaks on cancellation.
- L0 (Concrete Reuse Code): In-place Perceus reuse / unboxed array indexing with bounds checks eliminated via dependent contracts.

Use Event-B explicit witnesses for every gluing invariant, certify each edge with CCR 2.0 + Wrapper Elimination Theorem, and prove `LIVE` (starvation-free progress via Lion-style ghost event log) on L1 -> L2 -> L3. Render the interactive Zoom Graph to `artifacts/viz/channel_zoom.html` and document the audit receipt in `walkthrough.md`.

**Prompt 6 — End-to-End Reproducible Benchmark & Audit Walkthrough (`/artifact`):**

Run the reproducible evaluation suite `bench/run_autoresearch_bench.py` across all Core-QME benchmark tasks (metatheory proofs, incremental 1-line check latency, native & WasmFX microbenchmarks, and the `async_channel` semantic zoom stack).
1. Verify frozen `specs/` SHA-256 integrity and clean axiom closure on every verified task.
2. Compare Core-QME's incremental check latency, runtime ratio vs. Rust, Wasm gzip size, and zoom compression ratio (`L0 LOC / L3 LOC`) in `bench/scorecard.md`.
3. Generate a complete `walkthrough.md` artifact containing: (a) executive summary of keep/discard decisions, (b) verbatim outputs from Gates 1–3, (c) embedded Mermaid diagram of the verified semantic zoom lattice, and (d) links to rendered Ownership, Effect, and Zoom snapshots in `artifacts/viz/` for my `/artifact` review.

---

## 5. Synthesis: Closing the Human-Verification Loop

The central lesson emerging from 2026's convergence of AI coding agents and formal verification—across `anomalyco/blood`, `jkindrix/blood`, Verus, and Rattle—is that fast incremental compilers, expressive dependent types, and automated tactic search are necessary but no longer sufficient. Without **phase-isolated Grade-0 visualization**, engineers remain blind to the modal ownership, lexical effect, and proof-state dynamics governing systems code. Without **Verified Semantic Zoom** governed by asymmetric mode collapse laws and explicit liveness badges, humans auditing AI-generated verified software face an unworkable choice between reading thousands of low-level proof lines or trusting unverified summaries. And without **deterministic Antigravity hook governance and artifact-based HITL review**, autonomous verification loops risk silently weakening specifications, leaking axioms, or producing irreproducible benchmarks. Unifying these three pillars atop Core-QME's quantitative-modal kernel lets engineering teams delegate implementation and proof synthesis at machine speed while preserving mathematically sound, visually transparent human authority over software meaning.


Pairing **Lean 4** (for authoring and exporting Core-QME's metatheory and refinement proofs) with **`leanprover/doppio`** (as the fast, binary-verified Gate 2 checker) fits a Rust-centric bootstrap stack cleanly—with one important distinction about what Doppio actually does.

### 1. Lean vs. Doppio: Different Roles in the Pipeline

**Doppio is not a replacement for Lean's elaborator, tactic engine, or widget system.** Unveiled on December 24, 2026 by AWS researchers Daejun Park, Soonho Kong, and Marc Brooker, `leanprover/doppio` is strictly an **offline command-line proof checker** (`checker/bin/doppio FILE [--work-gib N]`) with no interactive proof or widget support [cite: 1, 2, 3].

What makes Doppio uniquely compelling for Core-QME's Gate 2 is *how* it checks proofs:
* **Machine-Code Soundness (`Doppio.sound`):** Written directly in pure x86-64 assembly ("neurocompiled" by AI agents) and talking directly to six Linux syscalls (`openat`, `read`, `mmap`, `madvise`, `write`, `exit_group`), Doppio carries its Lean soundness proof all the way to the SHA-256 digest of the executable binary [cite: 1, 2]. A three-link proved chain connects the binary bytes $\to$ x86-64 assembly (under Kraken's instruction model) $\to$ Doppio's Lean model $\to$ `con-leche`, guaranteeing that any accepted export has a set-theoretic model with no proofs of `False`/`Empty`, no `sorry`, and only `{propext, Quot.sound, Classical.choice}` [cite: 1, 2].
* **Checker Speed:** On Mathlib, Doppio executes **99.1 billion user-space instructions** (55.76 s on 1 vCPU, 10.65 GiB peak RAM)—**73.1× fewer instructions** (~19× faster) than Lean's official C++ kernel, **62.6× fewer** than `con-leche`, and **35.3× fewer** than `con-ron` [cite: 1, 2].
* **Blueprint for Core-QME's Loop:** Doppio itself is a real-world proof of concept for verification-guided autoresearch: AI agents ran a 40-hour profile-and-prove optimization loop directly on Doppio's assembly, cutting Mathlib instruction count by **43.9%** (176.5B to 99.1B, e.g., proving a zero-word skip in big-integer multiplication) without breaking soundness [cite: 1, 3].

### 2. Recommended Rust + Lean + Doppio Split

If you want to keep tooling as Rust-native as possible while still using Lean's proof ecosystem, you can also slot in **`vjeux/slean`**—a pure-Rust drop-in replacement for `lean`, `lake`, `leanchecker`, `leanexport`, and `repl` (1.96× median speedup across 42 full-project builds, with a built-in JSON REPL supporting proof-state snapshots and multi-client `--serve`) [cite: 4, 5]:

| Layer | Recommended Tooling | Role |
| :--- | :--- | :--- |
| Compiler, `InfoTree`, & Grade-0 Widgets | Pure-Rust workspace (`salsa` + `egui`/`egui_graphs` + `rmcp`/ACP) | Core-QME compiler, custom harness, and interactive visualizers (independent of Antigravity) |
| Metatheory & Zoom Proof Authoring | Lean 4 (or pure-Rust **`slean`** drop-in toolchain) [cite: 4, 5] | Interactive tactic/LLM proof authoring and `.ndjson` export via `leanexport` [cite: 5, 6] |
| Gate 2 Primary Binary Verification | **`leanprover/doppio`** (x86-64 Linux) [cite: 2] | Ultra-fast, binary-verified acceptance check of exported proofs (`exit 0`) [cite: 1, 2] |
| Gate 2 Statement & Cross-Checking | `lake comparator` + `con-ron` (Rust) / `con-leche --compare` [cite: 2, 6, 7] | Proves exported solution actually matches frozen challenge theorems and backs up Doppio on declines [cite: 1, 6] |

### 3. Four Guardrails to Wire into Your Rust Gate 2 Harness

If your Rust harness invokes `doppio` automatically inside an autoresearch loop, handle these four documented caveats explicitly:

1. **Block the `leanexport` Empty-File & Statement-Swap Trap:** Doppio only verifies that whatever declarations appear inside the `.ndjson` file are logically valid—it does not verify that your target theorem is present or unaltered [cite: 2, 6]. If a theorem name is misspelled, `leanexport` prints an error to stderr, still exits `0` with a nearly empty file, and Doppio returns `0` ("accepted") [cite: 2]. Your Rust harness must reject any non-empty `leanexport` stderr and run `lake comparator --paranoid` (or `con-leche --compare` / `con-ron --compare`) comparing the frozen `challenge.ndjson` against `solution.ndjson` [cite: 6, 8].
2. **Handle Acceptance-Only Soundness (Exit Codes `2` and `3`):** Doppio's formal guarantee applies only on exit `0` (accepted); it does not prove completeness [cite: 1, 2]. Valid exports can receive exit `2` (declined—for instance, `doppio#4` declined valid `leanexport` output with a 20-digit numeric name component) or exit `3` ("no claim" if internal table bounds controlled by `--work-gib N` fill up) [cite: 2, 9]. Treat exit `1` as a hard proof rejection, and route exits `2`/`3` to a `con-ron` / `con-leche` fallback (or retry with adjusted `--work-gib`) rather than discarding a valid proof [cite: 2, 7].
3. **Account for Platform & Preview Status:** Doppio is an experimental, unsupported research preview currently restricted to single-threaded **x86-64 Linux** (an Arm64 port is planned) [cite: 1, 2]. If you develop on Apple Silicon macOS, run `con-ron` / `con-leche` (or `slean`'s `leanchecker`) locally and run `doppio` in your Linux CI/sandbox gate [cite: 2, 5, 7].
4. **Pin the Binary SHA-256:** Because `Doppio.sound` is proved for one exact executable digest, have your Rust harness verify `sha256(checker/bin/doppio)` at startup and ensure the checker runs without `ptrace`/tracers attached, which violate Doppio's Linux process-isolation assumptions [cite: 1, 2].

Would you like me to do a more in-depth research instead and propose a research plan?
