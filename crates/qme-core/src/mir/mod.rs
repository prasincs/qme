//! Shared typed, Grade-0-erased MIR for Core-QME (`issue #18`).
//!
//! This module defines the intermediate representation (MIR) for the numeric,
//! array, tuple, struct, enum, pattern-matching, and parametric-generic subset
//! of Core-QME along with an exhaustive AST -> MIR lowerer that:
//! - strips Grade-0 constructs (`Stmt::ProofBlock`, `Stmt::ObsBlock`,
//!   `Expr::ObsProbe`, `Expr::ObsDiagram`) so zero observational/proof data
//!   leaks past lowering;
//! - tags every integer `+`, `-`, `*`, and unary `-` node with an explicit
//!   [`MirOverflow`] decision (`Trap`, `ProvenNoOverflow`, or `IntervalElided`);
//! - records `Nat` power-of-two strength-reduction markers
//!   ([`MirBinOp::NatShiftRight`] / [`MirBinOp::NatBitAnd`]);
//! - computes deterministic [`MirLayout`] values (`size`, `align`, offsets,
//!   `is_pod_copy`) for lowered structs and enums;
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
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// Typed representation of array length indices inside [`MirType::Array`].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum MirArrayLen {
    Const(usize),
    Param(String),
}

/// Machine-level types supported by the P0/P1 MIR subset.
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
    Struct(String),
    Enum(String),
    TypeParam(String),
    /// Heap-boxed indirection used for recursive enum fields (e.g., `RBTree::Node`).
    Boxed(Box<MirType>),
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
            Self::Unit
            | Self::Bool
            | Self::Float
            | Self::Array(_, _)
            | Self::Tuple(_)
            | Self::Struct(_)
            | Self::Enum(_)
            | Self::TypeParam(_)
            | Self::Boxed(_) => None,
        }
    }
}

/// Deterministic machine layout for a lowered struct or enum.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirLayout {
    pub size: usize,
    pub align: usize,
    /// Byte offsets for struct fields (in declaration order) or enum variant payloads.
    pub field_offsets: Vec<usize>,
    /// Byte offset of the enum discriminant tag (`None` for structs).
    pub tag_offset: Option<usize>,
    /// `true` if every component is a fixed-size, non-heap, trivially copyable value.
    pub is_pod_copy: bool,
}

/// Field definition inside a [`MirStructDef`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirFieldDef {
    pub name: String,
    pub ty: MirType,
}

/// Lowered struct definition with optional deterministic [`MirLayout`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirStructDef {
    pub name: String,
    pub type_params: Vec<String>,
    pub fields: Vec<MirFieldDef>,
    pub layout: Option<MirLayout>,
}

/// Variant definition inside a [`MirEnumDef`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirVariantDef {
    pub name: String,
    pub tag: u32,
    pub fields: Vec<MirType>,
}

/// Lowered enum definition with optional deterministic [`MirLayout`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirEnumDef {
    pub name: String,
    pub type_params: Vec<String>,
    pub variants: Vec<MirVariantDef>,
    pub layout: Option<MirLayout>,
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
    pub structs: Vec<MirStructDef>,
    pub enums: Vec<MirEnumDef>,
    pub functions: Vec<MirFunction>,
}

impl MirModule {
    /// Looks up a lowered struct definition by name.
    pub fn struct_def(&self, name: &str) -> Option<&MirStructDef> {
        self.structs.iter().find(|s| s.name == name)
    }

    /// Looks up a lowered enum definition by name.
    pub fn enum_def(&self, name: &str) -> Option<&MirEnumDef> {
        self.enums.iter().find(|e| e.name == name)
    }

    /// Computes and populates deterministic [`MirLayout`]s for all structs and enums.
    pub fn compute_layouts(&mut self) {
        let struct_map: BTreeMap<String, Vec<MirFieldDef>> = self
            .structs
            .iter()
            .map(|s| (s.name.clone(), s.fields.clone()))
            .collect();
        let enum_map: BTreeMap<String, Vec<MirVariantDef>> = self
            .enums
            .iter()
            .map(|e| (e.name.clone(), e.variants.clone()))
            .collect();

        for s in &mut self.structs {
            let mut visited = BTreeSet::new();
            visited.insert(s.name.clone());
            s.layout = if s.type_params.is_empty() {
                compute_struct_layout(
                    &s.fields,
                    self.int_width,
                    &struct_map,
                    &enum_map,
                    &mut visited,
                )
            } else {
                None
            };
        }

        for e in &mut self.enums {
            let mut visited = BTreeSet::new();
            visited.insert(e.name.clone());
            e.layout = if e.type_params.is_empty() {
                compute_enum_layout(
                    &e.variants,
                    self.int_width,
                    &struct_map,
                    &enum_map,
                    &mut visited,
                )
            } else {
                None
            };
        }
    }
}

fn align_up(offset: usize, align: usize) -> usize {
    if align <= 1 {
        offset
    } else {
        let rem = offset % align;
        if rem == 0 {
            offset
        } else {
            offset + (align - rem)
        }
    }
}

fn type_size_align_pod(
    ty: &MirType,
    int_width: IntWidth,
    structs: &BTreeMap<String, Vec<MirFieldDef>>,
    enums: &BTreeMap<String, Vec<MirVariantDef>>,
    visited: &mut BTreeSet<String>,
) -> Option<(usize, usize, bool)> {
    match ty {
        MirType::Unit => Some((0, 1, true)),
        MirType::Bool | MirType::U8 => Some((1, 1, true)),
        MirType::U32 => Some((4, 4, true)),
        MirType::U64 | MirType::I64 | MirType::Usize | MirType::Float => Some((8, 8, true)),
        MirType::Int(IntWidth::I64) => Some((8, 8, true)),
        MirType::Int(IntWidth::I128) => Some((16, 16, true)),
        MirType::Nat => match int_width {
            IntWidth::I64 => Some((8, 8, true)),
            IntWidth::I128 => Some((16, 16, true)),
        },
        MirType::Array(elem, Some(MirArrayLen::Const(n))) => {
            let (es, ea, epod) = type_size_align_pod(elem, int_width, structs, enums, visited)?;
            let size = es.checked_mul(*n)?;
            Some((size, ea, epod))
        }
        MirType::Array(_, _) => Some((24, 8, false)),
        MirType::Tuple(elems) => {
            let mut offset = 0usize;
            let mut max_align = 1usize;
            let mut pod = true;
            for e in elems {
                let (es, ea, epod) = type_size_align_pod(e, int_width, structs, enums, visited)?;
                offset = align_up(offset, ea);
                offset = offset.checked_add(es)?;
                max_align = max_align.max(ea);
                pod &= epod;
            }
            Some((align_up(offset, max_align), max_align, pod))
        }
        MirType::Struct(name) => {
            if !visited.insert(name.clone()) {
                return None;
            }
            let layout = structs.get(name).and_then(|fields| {
                compute_struct_layout(fields, int_width, structs, enums, visited)
            });
            visited.remove(name);
            layout.map(|l| (l.size, l.align, l.is_pod_copy))
        }
        MirType::Enum(name) => {
            if !visited.insert(name.clone()) {
                return None;
            }
            let layout = enums.get(name).and_then(|variants| {
                compute_enum_layout(variants, int_width, structs, enums, visited)
            });
            visited.remove(name);
            layout.map(|l| (l.size, l.align, l.is_pod_copy))
        }
        MirType::Boxed(_) => Some((8, 8, false)),
        MirType::TypeParam(_) => None,
    }
}

fn compute_struct_layout(
    fields: &[MirFieldDef],
    int_width: IntWidth,
    structs: &BTreeMap<String, Vec<MirFieldDef>>,
    enums: &BTreeMap<String, Vec<MirVariantDef>>,
    visited: &mut BTreeSet<String>,
) -> Option<MirLayout> {
    let mut offset = 0usize;
    let mut max_align = 1usize;
    let mut field_offsets = Vec::with_capacity(fields.len());
    let mut is_pod_copy = true;
    for f in fields {
        let (fs, fa, fpod) = type_size_align_pod(&f.ty, int_width, structs, enums, visited)?;
        offset = align_up(offset, fa);
        field_offsets.push(offset);
        offset = offset.checked_add(fs)?;
        max_align = max_align.max(fa);
        is_pod_copy &= fpod;
    }
    Some(MirLayout {
        size: align_up(offset, max_align),
        align: max_align,
        field_offsets,
        tag_offset: None,
        is_pod_copy,
    })
}

fn compute_enum_layout(
    variants: &[MirVariantDef],
    int_width: IntWidth,
    structs: &BTreeMap<String, Vec<MirFieldDef>>,
    enums: &BTreeMap<String, Vec<MirVariantDef>>,
    visited: &mut BTreeSet<String>,
) -> Option<MirLayout> {
    let tag_size = if variants.len() <= 256 {
        1usize
    } else if variants.len() <= (u16::MAX as usize + 1) {
        2usize
    } else {
        4usize
    };
    let mut max_align = tag_size;
    let mut max_size = tag_size;
    let mut field_offsets = Vec::with_capacity(variants.len());
    let mut is_pod_copy = true;

    for v in variants {
        if v.fields.is_empty() {
            field_offsets.push(tag_size);
            continue;
        }
        let mut var_align = 1usize;
        let mut var_fields_layout = Vec::with_capacity(v.fields.len());
        for f in &v.fields {
            let (fs, fa, fpod) = type_size_align_pod(f, int_width, structs, enums, visited)?;
            var_align = var_align.max(fa);
            var_fields_layout.push((fs, fa));
            is_pod_copy &= fpod;
        }
        let payload_start = align_up(tag_size, var_align);
        field_offsets.push(payload_start);
        let mut offset = payload_start;
        for (fs, fa) in var_fields_layout {
            offset = align_up(offset, fa);
            offset = offset.checked_add(fs)?;
        }
        max_align = max_align.max(var_align);
        max_size = max_size.max(offset);
    }

    Some(MirLayout {
        size: align_up(max_size, max_align),
        align: max_align,
        field_offsets,
        tag_offset: Some(0),
        is_pod_copy,
    })
}

/// A single lowered MIR function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirFunction {
    pub name: String,
    pub type_params: Vec<String>,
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

/// MIR statements for the P0/P1 subset (Grade-0 blocks stripped).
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
    FieldAssign {
        target: String,
        field: String,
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

/// Pattern inside a [`MirExpr::Match`] arm.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirPattern {
    Wildcard,
    Unit,
    Int(i128),
    Bool(bool),
    Var(String, MirType),
    Tuple(Vec<MirPattern>),
    Struct {
        name: String,
        fields: Vec<(String, MirPattern)>,
        rest: bool,
    },
    Enum {
        enum_name: Option<String>,
        variant: String,
        fields: Vec<MirPattern>,
    },
}

/// Single arm inside a [`MirExpr::Match`] expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirMatchArm {
    pub pattern: MirPattern,
    pub guard: Option<MirExpr>,
    pub body: MirExpr,
}

/// Typed MIR expressions for the P0/P1 subset.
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
    StructLit {
        name: String,
        fields: Vec<(String, MirExpr)>,
        base: Option<Box<MirExpr>>,
        ty: MirType,
    },
    Field {
        base: Box<MirExpr>,
        field: String,
        ty: MirType,
    },
    Match {
        scrutinee: Box<MirExpr>,
        arms: Vec<MirMatchArm>,
        ty: MirType,
    },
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
            Self::StructLit { ty, .. } => ty.clone(),
            Self::Field { ty, .. } => ty.clone(),
            Self::Match { ty, .. } => ty.clone(),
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
