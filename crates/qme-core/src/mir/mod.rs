//! Shared typed, Grade-0-erased MIR skeleton for Core-QME (`issue #18`).
//!
//! This module defines the compact intermediate representation (MIR) for the
//! numeric/array/tuple subset of Core-QME along with an exhaustive AST -> MIR
//! lowerer that:
//! - strips Grade-0 constructs (`Stmt::ProofBlock`, `Stmt::ObsBlock`,
//!   `Expr::ObsProbe`, `Expr::ObsDiagram`) so zero observational/proof data
//!   leaks past lowering;
//! - tags every integer `+`, `-`, `*`, and unary `-` node with an explicit
//!   [`MirOverflow`] decision (`Trap`, `ProvenNoOverflow`, or `IntervalElided`);
//! - records `Nat` power-of-two strength-reduction markers
//!   ([`MirBinOp::NatShiftRight`] / [`MirBinOp::NatBitAnd`]);
//! - rejects unsupported AST constructs loudly with [`MirLowerError::Unsupported`]
//!   instead of silently falling back with wildcard matches.

pub mod lower;

#[cfg(test)]
mod tests;

pub use lower::{lower_program, lower_program_with_options};

use crate::codegen_rust::IntWidth;
use crate::lang::ast::Span;
use crate::modes::Mode;
use crate::qtt::Grade;
use std::fmt;

/// Typed representation of array length indices inside [`MirType::Array`].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum MirArrayLen {
    Const(usize),
    Param(String),
}

/// Machine-level types supported by the P0 numeric/array/tuple MIR subset.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirType {
    Unit,
    Bool,
    Int(IntWidth),
    Nat,
    U8,
    U32,
    U64,
    I64,
    Usize,
    Float,
    Array(Box<MirType>, Option<MirArrayLen>),
    Tuple(Vec<MirType>),
}

impl MirType {
    /// Returns `true` if this type is any signed or unsigned integer type.
    pub fn is_any_int(&self) -> bool {
        matches!(
            self,
            Self::Int(_)
                | Self::Nat
                | Self::U8
                | Self::U32
                | Self::U64
                | Self::I64
                | Self::Usize
        )
    }

    /// Returns `true` if this type is a fixed-width integer (not generic `Int`/`Nat`).
    pub fn is_fixed_int(&self) -> bool {
        matches!(
            self,
            Self::U8 | Self::U32 | Self::U64 | Self::I64 | Self::Usize
        )
    }

    /// Returns `(min, max, bits)` as checked `i128` bounds for integer types.
    pub fn int_range(&self, int_width: IntWidth) -> Option<(i128, i128, u32)> {
        match self {
            Self::Int(w) => match w {
                IntWidth::I64 => Some((i128::from(i64::MIN), i128::from(i64::MAX), 64)),
                IntWidth::I128 => Some((i128::MIN, i128::MAX, 128)),
            },
            Self::Nat => match int_width {
                IntWidth::I64 => Some((0, i128::from(i64::MAX), 64)),
                IntWidth::I128 => Some((0, i128::MAX, 128)),
            },
            Self::I64 => Some((i128::from(i64::MIN), i128::from(i64::MAX), 64)),
            Self::U8 => Some((0, i128::from(u8::MAX), 8)),
            Self::U32 => Some((0, i128::from(u32::MAX), 32)),
            Self::U64 => Some((0, i128::from(u64::MAX), 64)),
            Self::Usize => Some((0, usize::MAX as i128, usize::BITS)),
            Self::Unit | Self::Bool | Self::Float | Self::Array(_, _) | Self::Tuple(_) => None,
        }
    }
}

/// Overflow policy tagged on every integer `+`, `-`, `*`, and unary `-` node.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MirOverflow {
    /// No proof or interval bound available; backends must emit trapping arithmetic.
    Trap,
    /// Discharged by the checker / SMT kernel (`CheckReport::proven_no_overflow`).
    ProvenNoOverflow,
    /// Discharged by checked-`i128` interval analysis at `closure_nest_depth == 0`.
    IntervalElided,
}

/// Binary operators in MIR, including `Nat` power-of-two strength-reduction forms.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MirBinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    /// Exact non-negative division by `2^shift` lowered to logical right shift.
    NatShiftRight(u32),
    /// Exact non-negative remainder modulo `2^k` lowered to bitwise mask `2^k - 1`.
    NatBitAnd(u64),
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Implies,
}

/// Unary operators in MIR.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MirUnOp {
    Not,
    Neg,
}

/// A lowered MIR module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirModule {
    pub int_width: IntWidth,
    pub functions: Vec<MirFunction>,
}

/// A single lowered MIR function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirFunction {
    pub name: String,
    pub params: Vec<MirParam>,
    pub ret_ty: MirType,
    pub body: MirBlock,
}

/// A lowered MIR function parameter.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirParam {
    pub name: String,
    pub ty: MirType,
    pub grade: Grade,
    pub mode: Mode,
}

/// Single destructured binding in `MirStmt::LetTuple`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirTupleBinding {
    pub name: String,
    pub mutable: bool,
    pub ty: MirType,
}

/// A typed block of MIR statements with an optional tail expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirBlock {
    pub stmts: Vec<MirStmt>,
    pub tail_expr: Option<Box<MirExpr>>,
    pub ty: MirType,
}

/// MIR statements for the numeric/array/tuple subset (Grade-0 blocks stripped).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirStmt {
    Let {
        name: String,
        mutable: bool,
        ty: MirType,
        value: MirExpr,
    },
    LetTuple {
        bindings: Vec<MirTupleBinding>,
        value: MirExpr,
    },
    Assign {
        name: String,
        value: MirExpr,
    },
    IndexAssign {
        target: String,
        index: MirExpr,
        value: MirExpr,
    },
    Break,
    Continue,
    Return {
        value: MirExpr,
    },
    For {
        var: String,
        start: MirExpr,
        end: MirExpr,
        inclusive: bool,
        body: MirBlock,
    },
    While {
        cond: MirExpr,
        body: MirBlock,
    },
    Loop {
        body: MirBlock,
    },
    If {
        cond: MirExpr,
        then_block: MirBlock,
        else_block: Option<MirBlock>,
    },
    Expr(MirExpr),
}

/// Typed MIR expressions for the numeric/array/tuple subset.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirExpr {
    Unit,
    Bool(bool),
    Int(i128, MirType),
    Float(String),
    Var(String, MirType),
    Binary {
        op: MirBinOp,
        overflow: Option<MirOverflow>,
        lhs: Box<MirExpr>,
        rhs: Box<MirExpr>,
        ty: MirType,
    },
    Unary {
        op: MirUnOp,
        overflow: Option<MirOverflow>,
        operand: Box<MirExpr>,
        ty: MirType,
    },
    Call {
        callee: String,
        args: Vec<MirExpr>,
        ty: MirType,
    },
    MethodCall {
        receiver: Box<MirExpr>,
        method: String,
        args: Vec<MirExpr>,
        ty: MirType,
    },
    Index {
        base: Box<MirExpr>,
        index: Box<MirExpr>,
        ty: MirType,
    },
    Tuple(Vec<MirExpr>, MirType),
    TupleField {
        base: Box<MirExpr>,
        index: usize,
        ty: MirType,
    },
    ArrayLit(Vec<MirExpr>, MirType),
    Block(MirBlock),
}

impl MirExpr {
    /// Returns the static [`MirType`] of this expression.
    pub fn ty(&self) -> MirType {
        match self {
            Self::Unit => MirType::Unit,
            Self::Bool(_) => MirType::Bool,
            Self::Int(_, ty) => ty.clone(),
            Self::Float(_) => MirType::Float,
            Self::Var(_, ty) => ty.clone(),
            Self::Binary { ty, .. } => ty.clone(),
            Self::Unary { ty, .. } => ty.clone(),
            Self::Call { ty, .. } => ty.clone(),
            Self::MethodCall { ty, .. } => ty.clone(),
            Self::Index { ty, .. } => ty.clone(),
            Self::Tuple(_, ty) => ty.clone(),
            Self::TupleField { ty, .. } => ty.clone(),
            Self::ArrayLit(_, ty) => ty.clone(),
            Self::Block(block) => block.ty.clone(),
        }
    }
}

/// Errors produced by AST -> MIR lowering.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirLowerError {
    Unsupported {
        func: String,
        span: Span,
        construct: String,
    },
    UnknownType {
        func: String,
        span: Span,
        name: String,
    },
}

impl fmt::Display for MirLowerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unsupported {
                func,
                span,
                construct,
            } => {
                write!(
                    f,
                    "mir lowering error in `{func}` at {span}: unsupported construct `{construct}`"
                )
            }
            Self::UnknownType { func, span, name } => {
                write!(
                    f,
                    "mir lowering error in `{func}` at {span}: unknown type `{name}`"
                )
            }
        }
    }
}

impl std::error::Error for MirLowerError {}
