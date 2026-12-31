//! Audited minimal runtime TCB shims for optional `#![no_std]` codegen targets.
//!
//! All Core-QME compiler crates (including `qme-core` itself) enforce
//! `#![forbid(unsafe_code)]`. This module stores only the audited source template
//! emitted into an isolated `__qme_runtime_tcb` module when a user explicitly opts
//! into `#![no_std]` WebAssembly compilation (`--no-std`). All generated user
//! `.qme` modules remain strictly wrapped in `#[forbid(unsafe_code)]`.

#![forbid(unsafe_code)]

pub mod native_rt;
pub mod wasm_alloc;
pub mod wasm_host;
