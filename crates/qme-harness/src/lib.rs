//! Core-QME Pure-Rust Three-Gate Harness, Governance Validator, & Runnable Demos.

#![forbid(unsafe_code)]

pub mod acp;
pub mod codegen_cranelift;
pub mod codegen_cranelift_mir;
pub mod demo;
pub mod diagnostics;
pub mod gate1;
pub mod gate2;
pub mod gate3;
pub mod governance;
pub mod lsp;
pub mod mcp;
pub mod playground;
pub mod preflight;
pub mod wasm_bench;
