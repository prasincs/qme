//! Core-QME executable language invariants (M0 core algebra & checkers).
//!
//! Implements the formal specifications from `specs/core_qme_calculus.md`
//! and `specs/semantic_zoom_contract.md`:
//! - [`qtt`]: QTT 5-point semiring `{0, 1, Aff, Rel, omega}` with interval semantics.
//! - [`modes`]: OxCaml 3-axis mode lattice (`unique`/`aliased`, `once`/`many`, `local`/`global`).
//! - [`effects`]: Monoidal effect rows & 3-way Control-Flow Linearity (`F°_eff`).
//! - [`cbpv`]: CBPV Fire Triangle stratification, `Exec <= Prop_0 < Obs_0` isolation, and Grade-0 erasure.
//! - [`zoom`]: Verified Semantic Zoom (`L0..L3`), liveness badge meet law, Asymmetric Mode Collapse, and context-local handler exclusion.

#![forbid(unsafe_code)]

pub mod cbpv;
pub mod codegen_rust;
pub mod effects;
pub mod lang;
pub mod mir;
pub mod modes;
pub mod qtt;
pub mod runtime_tcb;
pub mod zoom;
