---
trigger: model_decision
description: Apply when designing, implementing, proving, or auditing Verified Semantic Zoom refinement layers (L0-L3), liveness badges (TI/TS/LIVE), Event-B gluing witnesses, Asymmetric Mode Collapse, or lexical effect handler collapse.
---
# Verified Semantic Zoom Protocol

Follow `@specs/semantic_zoom_contract.md` strictly whenever creating or reviewing refinement edges $M_{\text{low}} \sqsubseteq_{\mathcal{T}, \kappa} M_{\text{high}}$:

- **Explicit Liveness Badges (No Divergence Laundering):** Every zoom edge MUST carry an explicit, machine-checked badge $\kappa \in \{\text{TI}, \text{TS}, \text{LIVE}\}$. Composed badges follow the meet law `TI < TS < LIVE`; a chain containing any `TI` edge can NEVER claim `TS` or `LIVE`.
- **Termination & Fairness Evidence:** `TS` requires a well-founded `decreases` measure or ITree `eutt` weak bisimulation. `LIVE` requires fair-scheduler progress via Simuliris-style simulation or Lion-style ghost event logs + acceptance/fulfillment contracts.
- **Explicit Event-B Witnesses:** Provide explicit `witness x := expr` terms for existential gluing-invariant obligations before invoking automated tactics or `qme-smt`.
- **Asymmetric Mode Collapse Law:** `unique` (past exclusivity) collapses freely to pure immutable specifications (e.g., ring buffer -> `Seq<T>`). `once` (future linearity) MUST remain invariant across zoom layers unless the collapsing layer proves lexical discharge (`defer` / structured join) across ALL normal and abortive paths under $F^\circ_{\text{eff}}$.
- **Context-Local Handler Exclusion & Transitive Composition:** Private `provide` effects may collapse ONLY when outer contexts cannot intercept the capability. Compose vertical layers ($L_0 \sqsubseteq L_1 \sqsubseteq L_2 \sqsubseteq L_3$) via transitive closed/ITree/CCR behavioral refinement (not raw Blaze step-indexed theories) and run the Wrapper Elimination Theorem (WET) check for closed targets.
