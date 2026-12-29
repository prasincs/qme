---
name: zoom-collapse
description: >-
  Guides constructing, validating, and auditing Verified Semantic Zoom refinement chains (L0 <= L1 <= L2 <= L3), explicit TI/TS/LIVE liveness badges, Event-B witnesses, Asymmetric Mode Collapse, and context-local handler exclusion. Use when authoring or reviewing zoom layers or the M3 bounded channel case study.
---
# Verified Semantic Zoom Layer Collapse Workflow

Consult `@specs/semantic_zoom_contract.md` and `.agents/rules/semantic-zoom.md` before modifying any refinement edge.

## Workflow Steps
1. **Declare Adjacent Layers & Gluing Invariant:**
   Specify concrete layer $M_{\text{low}}$, abstract layer $M_{\text{high}}$, and gluing invariant $I(\sigma_{\text{low}}, \sigma_{\text{high}})$ with explicit Event-B `witness x := expr` instantiations for every existential obligation.
2. **Check Asymmetric Mode Collapse:**
   - Confirm `unique` buffers/in-place reuse collapse cleanly into pure immutable values (e.g., `Seq<T>`).
   - Confirm every `once` handle remains visible at $M_{\text{high}}$ UNLESS $M_{\text{low}}$ establishes a verified lexical discharge (`defer` / structured join) covering ALL normal and abortive paths under $F^\circ_{\text{eff}}$.
3. **Check Lexical Effect Collapse:**
   - For collapsed private `provide` handlers, discharge the Blaze context-local handler exclusion side condition (no enclosing context can intercept the capability).
   - Confirm no unhandled modal effect `[E]` in the module signature is silently dropped.
4. **Certify Liveness Badge ($\kappa \in \{\text{TI}, \text{TS}, \text{LIVE}\}$):**
   - `TS`: supply well-founded `decreases` measure or ITree `eutt` weak bisimulation.
   - `LIVE`: supply Lion-style ghost event log + fair-scheduler acceptance/fulfillment proof.
   - Verify composite badge obeys the meet law (`TI < TS < LIVE`) — e.g., `L0 <= L1` MUST be `>= TS` for `L0 <= L3` to earn `LIVE`.
5. **Verify Executable Zoom Laws & Export Visual Lattice:**
   ```bash
   cargo test -p qme-core zoom
   cargo run -p qme-harness -- demo
   ```
   In M1–M3, also run `lake build` and `cargo run -p qme-harness -- gate2` to certify the Lean 4 refinement chain and Wrapper Elimination Theorem (WET), then export updated zoom diagrams with `/viz-render`.
