//! Core-QME M0.5 Standalone `.qme` Language Frontend (`ADR-011`, `ADR-012`).
//!
//! Combines a Rust-like `Exec` host (with inferred `omega (aliased, many, global)` defaults)
//! with explicit sub-language DSL blocks (`effect`, `spec`, `obs`, `zoom`, `zoom_chain`)
//! using first-class parsed `Prop_0` AST expressions (zero opaque strings for logic).

pub mod ast;
mod binders;
pub mod checker;
pub mod comptime;
pub mod debug_zoom;
pub mod eval;
mod exhaustive;
pub mod lexer;
pub mod parser;
mod subtype;
mod values;

pub use ast::{
    BinOp, Block, EffectDecl, EnumDecl, EnumVariant, Expr, FnDecl, Item, MatchArm, Param, Pattern,
    Program, Span, SpecDecl, Stmt, StructDecl, StructField, TupleBinding, TypeExpr, TypeKind,
    UnOp, WitnessDecl, ZoomChainDecl, ZoomDecl,
};
pub use checker::{CheckReport, CheckedFn, Diagnostic, check_program, check_source};
pub use comptime::{ComptimeFoldReport, FoldedCall, eval_value_to_expr, fold_comptime_program};
pub use debug_zoom::{AutoBadge, InferredDebugZoom, infer_debug_zoom};
pub use eval::{
    EvalValue, build_fn_tables, erase_fn_grade0, eval_fn_call_in_program, eval_zero_arg_fn,
    eval_zero_arg_in_program, pretty_print_fn,
};
pub use parser::{ParseError, parse_program};
