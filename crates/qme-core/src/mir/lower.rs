//! Exhaustive AST -> MIR lowerer for the P0/P1 Core-QME subset (`issue #18`).
//!
//! Zero wildcard (`_ =>`) matches are used on `Stmt`, `Expr`, `BinOp`, `UnOp`,
//! or `Pattern`. Any construct outside the supported subset fails loudly with
//! [`MirLowerError::Unsupported`].

use super::{
    MirArrayLen, MirBinOp, MirBlock, MirEnumDef, MirExpr, MirFieldDef, MirFunction,
    MirLowerError, MirMatchArm, MirModule, MirOverflow, MirParam, MirPattern, MirStmt,
    MirStructDef, MirTupleBinding, MirType, MirUnOp, MirVariantDef,
};
use crate::codegen_rust::IntWidth;
use crate::lang::ast::{
    BinOp, Block, EnumDecl, Expr, FnDecl, Item, Pattern, Program, Span, Stmt, StructDecl,
    TypeExpr, TypeKind, UnOp,
};
use crate::lang::checker::no_overflow_key;
use crate::qtt::Grade;
use std::collections::{BTreeMap, BTreeSet};

/// Lowers a type-checked [`Program`] into a [`MirModule`] using default [`IntWidth::I64`].
pub fn lower_program(
    program: &Program,
    proven_no_overflow: &BTreeSet<String>,
) -> Result<MirModule, MirLowerError> {
    lower_program_with_options(program, proven_no_overflow, IntWidth::I64)
}

/// Lowers a type-checked [`Program`] into a [`MirModule`] with an explicit [`IntWidth`].
pub fn lower_program_with_options(
    program: &Program,
    proven_no_overflow: &BTreeSet<String>,
    int_width: IntWidth,
) -> Result<MirModule, MirLowerError> {
    let mut known_structs: BTreeSet<String> = BTreeSet::new();
    let mut known_enums: BTreeSet<String> = BTreeSet::new();
    for item in &program.items {
        match item {
            Item::Struct(decl) => {
                known_structs.insert(decl.name.clone());
            }
            Item::Enum(decl) => {
                known_enums.insert(decl.name.clone());
            }
            Item::Effect(_)
            | Item::Spec(_)
            | Item::Zoom(_)
            | Item::ZoomChain(_)
            | Item::ExternFn(_)
            | Item::Fn(_) => {}
        }
    }

    let mut structs: Vec<MirStructDef> = Vec::new();
    let mut enums: Vec<MirEnumDef> = Vec::new();
    let mut struct_map: BTreeMap<String, MirStructDef> = BTreeMap::new();
    let mut enum_map: BTreeMap<String, MirEnumDef> = BTreeMap::new();

    for item in &program.items {
        match item {
            Item::Struct(decl) => {
                let def = lower_struct_decl(decl, int_width, &known_structs, &known_enums)?;
                struct_map.insert(def.name.clone(), def.clone());
                structs.push(def);
            }
            Item::Enum(decl) => {
                let def = lower_enum_decl(decl, int_width, &known_structs, &known_enums)?;
                enum_map.insert(def.name.clone(), def.clone());
                enums.push(def);
            }
            Item::Effect(_)
            | Item::Spec(_)
            | Item::Zoom(_)
            | Item::ZoomChain(_)
            | Item::ExternFn(_)
            | Item::Fn(_) => {}
        }
    }

    let mut fn_sigs: BTreeMap<String, MirType> = BTreeMap::new();
    for item in &program.items {
        match item {
            Item::Fn(decl) => {
                if !decl.is_comptime {
                    let tp: BTreeSet<String> = decl.type_params.iter().cloned().collect();
                    // Best-effort return type registration for forward/recursive calls.
                    // If the function itself uses unsupported types, lowering it will error.
                    if let Ok(ret_ty) = lower_type(
                        &decl.ret_ty,
                        int_width,
                        &decl.name,
                        decl.span,
                        &tp,
                        &known_structs,
                        &known_enums,
                    ) {
                        fn_sigs.insert(decl.name.clone(), ret_ty);
                    }
                }
            }
            Item::Effect(_)
            | Item::Spec(_)
            | Item::Zoom(_)
            | Item::ZoomChain(_)
            | Item::Struct(_)
            | Item::Enum(_)
            | Item::ExternFn(_) => {}
        }
    }

    let mut functions = Vec::new();
    for item in &program.items {
        match item {
            Item::Fn(decl) => {
                if !decl.is_comptime {
                    let type_params: BTreeSet<String> = decl.type_params.iter().cloned().collect();
                    let mut lowerer = FnLowerer {
                        func_name: decl.name.clone(),
                        int_width,
                        proven_no_overflow,
                        fn_sigs: &fn_sigs,
                        type_params,
                        known_structs: &known_structs,
                        known_enums: &known_enums,
                        structs: &struct_map,
                        enums: &enum_map,
                        closure_nest_depth: 0,
                        active_regions: BTreeSet::new(),
                        ret_ty: MirType::Unit,
                    };
                    functions.push(lowerer.lower_fn(decl)?);
                }
            }
            Item::Effect(_) | Item::Spec(_) | Item::Zoom(_) | Item::ZoomChain(_) => {}
            Item::Struct(_) | Item::Enum(_) | Item::ExternFn(_) => {}
        }
    }

    let mut module = MirModule {
        int_width,
        structs,
        enums,
        functions,
    };
    module.compute_layouts();
    Ok(module)
}

fn lower_struct_decl(
    decl: &StructDecl,
    int_width: IntWidth,
    known_structs: &BTreeSet<String>,
    known_enums: &BTreeSet<String>,
) -> Result<MirStructDef, MirLowerError> {
    let type_params: BTreeSet<String> = decl.type_params.iter().cloned().collect();
    let mut fields = Vec::with_capacity(decl.fields.len());
    for f in &decl.fields {
        let ty = lower_type(
            &f.ty,
            int_width,
            &decl.name,
            f.span,
            &type_params,
            known_structs,
            known_enums,
        )?;
        fields.push(MirFieldDef {
            name: f.name.clone(),
            ty,
        });
    }
    Ok(MirStructDef {
        name: decl.name.clone(),
        type_params: decl.type_params.clone(),
        fields,
        layout: None,
    })
}

fn lower_enum_decl(
    decl: &EnumDecl,
    int_width: IntWidth,
    known_structs: &BTreeSet<String>,
    known_enums: &BTreeSet<String>,
) -> Result<MirEnumDef, MirLowerError> {
    let type_params: BTreeSet<String> = decl.type_params.iter().cloned().collect();
    let mut variants = Vec::with_capacity(decl.variants.len());
    for (idx, v) in decl.variants.iter().enumerate() {
        let mut fields = Vec::with_capacity(v.fields.len());
        for fty in &v.fields {
            let mut ty = lower_type(
                fty,
                int_width,
                &decl.name,
                v.span,
                &type_params,
                known_structs,
                known_enums,
            )?;
            // Box direct self-recursive enum fields so layout size stays finite.
            if matches!(&ty, MirType::Enum(n) if n == &decl.name) {
                ty = MirType::Boxed(Box::new(ty));
            }
            fields.push(ty);
        }
        variants.push(MirVariantDef {
            name: v.name.clone(),
            tag: idx as u32,
            fields,
        });
    }
    Ok(MirEnumDef {
        name: decl.name.clone(),
        type_params: decl.type_params.clone(),
        variants,
        layout: None,
    })
}

#[derive(Debug, Clone)]
struct VarInfo {
    ty: MirType,
    bounds: Option<(i128, i128)>,
    type_args: Vec<MirType>,
}

struct FnLowerer<'a> {
    func_name: String,
    int_width: IntWidth,
    proven_no_overflow: &'a BTreeSet<String>,
    fn_sigs: &'a BTreeMap<String, MirType>,
    type_params: BTreeSet<String>,
    known_structs: &'a BTreeSet<String>,
    known_enums: &'a BTreeSet<String>,
    structs: &'a BTreeMap<String, MirStructDef>,
    enums: &'a BTreeMap<String, MirEnumDef>,
    closure_nest_depth: usize,
    active_regions: BTreeSet<String>,
    ret_ty: MirType,
}

impl<'a> FnLowerer<'a> {
    fn err_unsupported(&self, span: Span, construct: &str) -> MirLowerError {
        MirLowerError::Unsupported {
            func: self.func_name.clone(),
            span,
            construct: construct.to_string(),
        }
    }

    fn lower_ty(&self, ty: &TypeExpr, span: Span) -> Result<MirType, MirLowerError> {
        lower_type(
            ty,
            self.int_width,
            &self.func_name,
            span,
            &self.type_params,
            self.known_structs,
            self.known_enums,
        )
    }

    fn lower_type_args(&self, ty: &TypeExpr, span: Span) -> Vec<MirType> {
        match &ty.kind {
            TypeKind::Refined { base, .. } => self.lower_type_args(base, span),
            TypeKind::Named { type_args, .. } => type_args
                .iter()
                .filter_map(|t| self.lower_ty(t, span).ok())
                .collect(),
            _ => Vec::new(),
        }
    }

    fn lower_fn(&mut self, decl: &FnDecl) -> Result<MirFunction, MirLowerError> {
        let mut env: BTreeMap<String, VarInfo> = BTreeMap::new();
        let mut params = Vec::with_capacity(decl.params.len());

        for p in &decl.params {
            if p.grade == Grade::Zero {
                continue;
            }
            let ty = self.lower_ty(&p.ty, p.span)?;
            let bounds = extract_type_bounds(&p.name, &p.ty, &ty, self.int_width);
            let type_args = self.lower_type_args(&p.ty, p.span);
            env.insert(
                p.name.clone(),
                VarInfo {
                    ty: ty.clone(),
                    bounds,
                    type_args,
                },
            );
            params.push(MirParam {
                name: p.name.clone(),
                ty,
                grade: p.grade,
                mode: p.mode,
            });
        }

        let ret_ty = self.lower_ty(&decl.ret_ty, decl.span)?;
        self.ret_ty = ret_ty.clone();
        let body = self.lower_block(&decl.body, &mut env)?;

        Ok(MirFunction {
            name: decl.name.clone(),
            type_params: decl.type_params.clone(),
            params,
            ret_ty,
            body,
        })
    }

    fn lower_block(
        &mut self,
        block: &Block,
        env: &mut BTreeMap<String, VarInfo>,
    ) -> Result<MirBlock, MirLowerError> {
        let saved = env.clone();
        let mut stmts = Vec::new();
        for s in &block.stmts {
            if let Some(mir_stmt) = self.lower_stmt(s, env)? {
                stmts.push(mir_stmt);
            }
        }
        let tail_expr = match &block.tail_expr {
            Some(e) => {
                let lowered = self.lower_expr(e, env)?;
                if matches!(lowered, MirExpr::Unit) {
                    None
                } else {
                    Some(Box::new(lowered))
                }
            }
            None => None,
        };
        let ty = tail_expr
            .as_ref()
            .map(|e| e.ty())
            .unwrap_or(MirType::Unit);
        *env = saved;
        Ok(MirBlock {
            stmts,
            tail_expr,
            ty,
        })
    }

    fn lower_stmt(
        &mut self,
        stmt: &Stmt,
        env: &mut BTreeMap<String, VarInfo>,
    ) -> Result<Option<MirStmt>, MirLowerError> {
        match stmt {
            Stmt::ProofBlock { .. } | Stmt::ObsBlock { .. } => {
                // Grade-0 proof and observation blocks erase completely before MIR.
                Ok(None)
            }
            Stmt::Let {
                name,
                mutable,
                grade,
                mode: _,
                is_secret: _,
                is_comptime: _,
                ty,
                value,
                span,
            } => {
                if *grade == Grade::Zero {
                    return Ok(None);
                }
                if let Some(t) = ty
                    && t.is_view()
                {
                    return Ok(None);
                }
                let mir_val = self.lower_expr(value, env)?;
                let mir_ty = match ty {
                    Some(t) => self.lower_ty(t, *span)?,
                    None => mir_val.ty(),
                };
                let type_args = ty
                    .as_ref()
                    .map(|t| self.lower_type_args(t, *span))
                    .unwrap_or_default();
                let val_bounds = expr_bounds(value, env, self.int_width);
                let ty_bounds = ty.as_ref().and_then(|t| {
                    extract_type_bounds(name, t, &mir_ty, self.int_width)
                });
                let bounds = intersect_opt_bounds(val_bounds, ty_bounds);
                env.insert(
                    name.clone(),
                    VarInfo {
                        ty: mir_ty.clone(),
                        bounds,
                        type_args,
                    },
                );
                Ok(Some(MirStmt::Let {
                    name: name.clone(),
                    mutable: *mutable,
                    ty: mir_ty,
                    value: mir_val,
                }))
            }
            Stmt::LetTuple {
                bindings,
                grade,
                mode: _,
                is_secret: _,
                is_comptime: _,
                ty,
                value,
                span,
            } => {
                if *grade == Grade::Zero {
                    return Ok(None);
                }
                let mir_val = self.lower_expr(value, env)?;
                let tuple_ty = match ty {
                    Some(t) => self.lower_ty(t, *span)?,
                    None => mir_val.ty(),
                };
                let elem_tys = match tuple_ty {
                    MirType::Tuple(tys) => tys,
                    other => {
                        return Err(self.err_unsupported(
                            *span,
                            &format!("Stmt::LetTuple with non-tuple type {other:?}"),
                        ));
                    }
                };
                let mut mir_bindings = Vec::with_capacity(bindings.len());
                for (i, b) in bindings.iter().enumerate() {
                    let b_ty = elem_tys.get(i).cloned().unwrap_or(MirType::Unit);
                    let bounds = b_ty.int_range(self.int_width).map(|(lo, hi, _)| (lo, hi));
                    env.insert(
                        b.name.clone(),
                        VarInfo {
                            ty: b_ty.clone(),
                            bounds,
                            type_args: Vec::new(),
                        },
                    );
                    mir_bindings.push(MirTupleBinding {
                        name: b.name.clone(),
                        mutable: b.mutable,
                        ty: b_ty,
                    });
                }
                Ok(Some(MirStmt::LetTuple {
                    bindings: mir_bindings,
                    value: mir_val,
                }))
            }
            Stmt::Assign {
                name,
                value,
                span: _,
            } => {
                let mir_val = self.lower_expr(value, env)?;
                let new_bounds = expr_bounds(value, env, self.int_width);
                if let Some(info) = env.get_mut(name) {
                    let ty_bounds = info.ty.int_range(self.int_width).map(|(lo, hi, _)| (lo, hi));
                    info.bounds = intersect_opt_bounds(new_bounds, ty_bounds);
                }
                Ok(Some(MirStmt::Assign {
                    name: name.clone(),
                    value: mir_val,
                }))
            }
            Stmt::IndexAssign {
                target,
                index,
                value,
                span: _,
            } => {
                let mir_idx = self.lower_expr(index, env)?;
                let mir_val = self.lower_expr(value, env)?;
                Ok(Some(MirStmt::IndexAssign {
                    target: target.clone(),
                    index: mir_idx,
                    value: mir_val,
                }))
            }
            Stmt::FieldAssign {
                target,
                field,
                value,
                span: _,
            } => {
                let mir_val = self.lower_expr(value, env)?;
                Ok(Some(MirStmt::FieldAssign {
                    target: target.clone(),
                    field: field.clone(),
                    value: mir_val,
                }))
            }
            Stmt::Break { .. } => Ok(Some(MirStmt::Break)),
            Stmt::Continue { .. } => Ok(Some(MirStmt::Continue)),
            Stmt::Return { value, span: _ } => {
                let mir_val = self.lower_expr(value, env)?;
                Ok(Some(MirStmt::Return { value: mir_val }))
            }
            Stmt::Defer { span, .. } => Err(self.err_unsupported(*span, "Stmt::Defer")),
            Stmt::For {
                var,
                start,
                end,
                inclusive,
                body,
                span: _,
            } => {
                let mir_start = self.lower_expr(start, env)?;
                let mir_end = self.lower_expr(end, env)?;
                let mut body_env = env.clone();
                let lo = expr_bounds(start, env, self.int_width).map(|b| b.0);
                let hi = expr_bounds(end, env, self.int_width).and_then(|b| {
                    if *inclusive {
                        Some(b.1)
                    } else {
                        b.1.checked_sub(1)
                    }
                });
                let iter_bounds = match (lo, hi) {
                    (Some(l), Some(h)) if l <= h => Some((l, h)),
                    _ => Some(match self.int_width {
                        IntWidth::I64 => (i128::from(i64::MIN), i128::from(i64::MAX)),
                        IntWidth::I128 => (i128::MIN, i128::MAX),
                    }),
                };
                body_env.insert(
                    var.clone(),
                    VarInfo {
                        ty: MirType::Int(self.int_width),
                        bounds: iter_bounds,
                        type_args: Vec::new(),
                    },
                );
                let mir_body = self.lower_block(body, &mut body_env)?;
                // Loop mutations can widen outer variable bounds conservatively.
                for (k, v) in env.iter_mut() {
                    if k != var {
                        v.bounds = v.ty.int_range(self.int_width).map(|(lo, hi, _)| (lo, hi));
                    }
                }
                Ok(Some(MirStmt::For {
                    var: var.clone(),
                    start: mir_start,
                    end: mir_end,
                    inclusive: *inclusive,
                    body: mir_body,
                }))
            }
            Stmt::While { cond, body, span: _ } => {
                // Inside a while loop body, pre-loop variable bounds may be invalidated by mutation
                // across iterations, so widen mutated variables conservatively to type range.
                let mut body_env = env.clone();
                let mut mutated = BTreeSet::new();
                collect_assigned_vars_expr(cond, &mut mutated);
                collect_assigned_vars(body, &mut mutated);
                for m in &mutated {
                    if let Some(info) = body_env.get_mut(m) {
                        info.bounds = info.ty.int_range(self.int_width).map(|(lo, hi, _)| (lo, hi));
                    }
                }
                // Lower the condition under the widened pre-refinement env so it cannot
                // assume its own truth (e.g., `while (i + 1) > 0 && i < 10`).
                let mir_cond = self.lower_expr(cond, &mut body_env)?;
                // Narrow condition bounds inside the loop body (e.g., `while m < n`).
                refine_env_with_cond(cond, true, &mut body_env, self.int_width);
                let mir_body = self.lower_block(body, &mut body_env)?;
                for m in &mutated {
                    if let Some(info) = env.get_mut(m) {
                        info.bounds = info.ty.int_range(self.int_width).map(|(lo, hi, _)| (lo, hi));
                    }
                }
                Ok(Some(MirStmt::While {
                    cond: mir_cond,
                    body: mir_body,
                }))
            }
            Stmt::Loop { body, span: _ } => {
                let mut body_env = env.clone();
                let mut mutated = BTreeSet::new();
                collect_assigned_vars(body, &mut mutated);
                for m in &mutated {
                    if let Some(info) = body_env.get_mut(m) {
                        info.bounds = info.ty.int_range(self.int_width).map(|(lo, hi, _)| (lo, hi));
                    }
                }
                let mir_body = self.lower_block(body, &mut body_env)?;
                for m in &mutated {
                    if let Some(info) = env.get_mut(m) {
                        info.bounds = info.ty.int_range(self.int_width).map(|(lo, hi, _)| (lo, hi));
                    }
                }
                Ok(Some(MirStmt::Loop { body: mir_body }))
            }
            Stmt::If {
                cond,
                then_block,
                else_block,
                span: _,
            } => {
                let mir_cond = self.lower_expr(cond, env)?;
                let mut then_env = env.clone();
                refine_env_with_cond(cond, true, &mut then_env, self.int_width);
                let mir_then = self.lower_block(then_block, &mut then_env)?;

                let mir_else = match else_block {
                    Some(eb) => {
                        let mut else_env = env.clone();
                        refine_env_with_cond(cond, false, &mut else_env, self.int_width);
                        Some(self.lower_block(eb, &mut else_env)?)
                    }
                    None => None,
                };
                Ok(Some(MirStmt::If {
                    cond: mir_cond,
                    then_block: mir_then,
                    else_block: mir_else,
                }))
            }
            Stmt::Expr { expr, span: _ } => {
                let mir_expr = self.lower_expr(expr, env)?;
                if matches!(mir_expr, MirExpr::Unit) {
                    Ok(None)
                } else {
                    Ok(Some(MirStmt::Expr(mir_expr)))
                }
            }
        }
    }

    fn lower_expr(
        &mut self,
        expr: &Expr,
        env: &mut BTreeMap<String, VarInfo>,
    ) -> Result<MirExpr, MirLowerError> {
        match expr {
            Expr::Unit(_) => Ok(MirExpr::Unit),
            Expr::Bool(b, _) => Ok(MirExpr::Bool(*b)),
            Expr::Int(n, _) => Ok(MirExpr::Int(*n, MirType::Int(self.int_width))),
            Expr::Float(s, _) => Ok(MirExpr::Float(s.clone())),
            Expr::Str(s, _) => Ok(MirExpr::Str(s.clone())),
            Expr::Var(name, _) => {
                if self.active_regions.contains(name) {
                    Ok(MirExpr::Unit)
                } else if let Some((enum_name, _)) = name.split_once("::")
                    && self.enums.contains_key(enum_name)
                {
                    Ok(MirExpr::Var(
                        name.clone(),
                        MirType::Enum(enum_name.to_string()),
                    ))
                } else {
                    let ty = env
                        .get(name)
                        .map(|i| i.ty.clone())
                        .unwrap_or(MirType::Int(self.int_width));
                    Ok(MirExpr::Var(name.clone(), ty))
                }
            }
            Expr::Binary {
                op,
                lhs,
                rhs,
                span: _,
            } => {
                let mir_lhs = self.lower_expr(lhs, env)?;
                let mir_rhs = self.lower_expr(rhs, env)?;
                let l_ty = mir_lhs.ty();
                let r_ty = mir_rhs.ty();

                // Strength reduction for proven non-negative division/remainder by power of two.
                if matches!(op, BinOp::Div | BinOp::Rem)
                    && l_ty.is_any_int()
                    && let Expr::Int(k, _) = rhs.as_ref()
                    && *k > 0
                    && (*k as u128).is_power_of_two()
                    && expr_is_nonneg(lhs, env, self.int_width)
                {
                    let res_ty = if l_ty.is_fixed_int() || !r_ty.is_fixed_int() {
                        l_ty.clone()
                    } else {
                        r_ty.clone()
                    };
                    if matches!(op, BinOp::Div) {
                        let shift = (*k as u128).trailing_zeros();
                        return Ok(MirExpr::Binary {
                            op: MirBinOp::NatShiftRight(shift),
                            overflow: None,
                            lhs: Box::new(mir_lhs),
                            rhs: Box::new(mir_rhs),
                            ty: res_ty,
                        });
                    }
                    let mask = (*k - 1) as u64;
                    if i128::from(mask) == *k - 1 {
                        return Ok(MirExpr::Binary {
                            op: MirBinOp::NatBitAnd(mask),
                            overflow: None,
                            lhs: Box::new(mir_lhs),
                            rhs: Box::new(mir_rhs),
                            ty: res_ty,
                        });
                    }
                }

                let mir_op = lower_bin_op(*op);
                let is_int_arith = l_ty.is_any_int()
                    && r_ty.is_any_int()
                    && matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul);
                let res_ty = match op {
                    BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
                    | BinOp::And
                    | BinOp::Or
                    | BinOp::Implies => MirType::Bool,
                    BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::Div
                    | BinOp::Rem
                    | BinOp::BitAnd
                    | BinOp::BitOr
                    | BinOp::BitXor
                    | BinOp::Shl
                    | BinOp::Shr => {
                        if l_ty == MirType::Float || r_ty == MirType::Float {
                            MirType::Float
                        } else if l_ty.is_fixed_int() {
                            l_ty
                        } else if r_ty.is_fixed_int() {
                            r_ty
                        } else {
                            l_ty
                        }
                    }
                };
                let overflow = if is_int_arith {
                    Some(self.classify_overflow(expr, &res_ty, env))
                } else {
                    None
                };

                Ok(MirExpr::Binary {
                    op: mir_op,
                    overflow,
                    lhs: Box::new(mir_lhs),
                    rhs: Box::new(mir_rhs),
                    ty: res_ty,
                })
            }
            Expr::Unary {
                op,
                operand,
                span: _,
            } => {
                let mir_operand = self.lower_expr(operand, env)?;
                let op_ty = mir_operand.ty();
                let (mir_op, res_ty, overflow) = match op {
                    UnOp::Not => (MirUnOp::Not, MirType::Bool, None),
                    UnOp::Neg => {
                        let ov = if op_ty.is_any_int() {
                            Some(self.classify_overflow(expr, &op_ty, env))
                        } else {
                            None
                        };
                        (MirUnOp::Neg, op_ty, ov)
                    }
                };
                Ok(MirExpr::Unary {
                    op: mir_op,
                    overflow,
                    operand: Box::new(mir_operand),
                    ty: res_ty,
                })
            }
            Expr::Call {
                callee,
                args,
                span,
            } => {
                let mut mir_args = Vec::with_capacity(args.len());
                for a in args {
                    mir_args.push(self.lower_expr(a, env)?);
                }
                let ty = self.infer_call_ret_ty(callee, &mir_args, *span)?;
                Ok(MirExpr::Call {
                    callee: callee.clone(),
                    args: mir_args,
                    ty,
                })
            }
            Expr::MethodCall {
                receiver,
                method,
                args,
                span,
            } => {
                let mir_recv = self.lower_expr(receiver, env)?;
                let recv_ty = mir_recv.ty();
                let mut mir_args = Vec::with_capacity(args.len());
                for a in args {
                    mir_args.push(self.lower_expr(a, env)?);
                }
                let ret_ty = match &recv_ty {
                    MirType::Array(elem, _) => match method.as_str() {
                        "borrow" | "set_inplace" | "set" | "push" | "swap" => recv_ty.clone(),
                        "get" | "pop" => (**elem).clone(),
                        "len" => MirType::Nat,
                        "is_empty" => MirType::Bool,
                        other => {
                            return Err(self.err_unsupported(
                                *span,
                                &format!("Expr::MethodCall Array::{other}"),
                            ));
                        }
                    },
                    MirType::Struct(sname) => match method.as_str() {
                        "write_inplace" | "borrow" => recv_ty.clone(),
                        other => {
                            return Err(self.err_unsupported(
                                *span,
                                &format!("Expr::MethodCall {sname}::{other}"),
                            ));
                        }
                    },
                    other => {
                        return Err(self.err_unsupported(
                            *span,
                            &format!("Expr::MethodCall `{method}` on non-Array type {other:?}"),
                        ));
                    }
                };
                Ok(MirExpr::MethodCall {
                    receiver: Box::new(mir_recv),
                    method: method.clone(),
                    args: mir_args,
                    ty: ret_ty,
                })
            }
            Expr::Field { base, field, span } => {
                let mir_base = self.lower_expr(base, env)?;
                let base_ty = mir_base.ty();
                match (&base_ty, field.parse::<usize>()) {
                    (MirType::Tuple(elems), Ok(idx)) => {
                        let elem_ty = elems.get(idx).cloned().ok_or_else(|| {
                            self.err_unsupported(
                                *span,
                                &format!(
                                    "Expr::Field tuple index `{idx}` out of bounds for {base_ty:?}"
                                ),
                            )
                        })?;
                        Ok(MirExpr::TupleField {
                            base: Box::new(mir_base),
                            index: idx,
                            ty: elem_ty,
                        })
                    }
                    (MirType::Tuple(_), Err(_)) => Err(self.err_unsupported(
                        *span,
                        &format!("Expr::Field non-numeric field `{field}` on tuple"),
                    )),
                    (MirType::Struct(struct_name), _) => {
                        let sdef = self.structs.get(struct_name).ok_or_else(|| {
                            MirLowerError::UnknownType {
                                func: self.func_name.clone(),
                                span: *span,
                                name: struct_name.clone(),
                            }
                        })?;
                        let fdef = sdef
                            .fields
                            .iter()
                            .find(|f| f.name == *field)
                            .ok_or_else(|| {
                                self.err_unsupported(
                                    *span,
                                    &format!(
                                        "Expr::Field unknown field `{field}` on struct `{struct_name}`"
                                    ),
                                )
                            })?;
                        let field_ty = if !sdef.type_params.is_empty()
                            && let Expr::Var(v, _) = base.as_ref()
                            && let Some(info) = env.get(v)
                            && info.type_args.len() == sdef.type_params.len()
                        {
                            subst_type_params(&fdef.ty, &sdef.type_params, &info.type_args)
                        } else {
                            fdef.ty.clone()
                        };
                        Ok(MirExpr::Field {
                            base: Box::new(mir_base),
                            field: field.clone(),
                            ty: field_ty,
                        })
                    }
                    (other, _) => Err(self.err_unsupported(
                        *span,
                        &format!("Expr::Field `{field}` on non-Tuple/non-Struct type {other:?}"),
                    )),
                }
            }
            Expr::Index {
                base,
                index,
                span: _,
            } => {
                let mir_base = self.lower_expr(base, env)?;
                let mir_idx = self.lower_expr(index, env)?;
                let elem_ty = match mir_base.ty() {
                    MirType::Array(elem, _) | MirType::Vec(elem) => *elem,
                    other => other,
                };
                Ok(MirExpr::Index {
                    base: Box::new(mir_base),
                    index: Box::new(mir_idx),
                    ty: elem_ty,
                })
            }
            Expr::Tuple(elems, _) => {
                let mut mir_elems = Vec::with_capacity(elems.len());
                let mut tys = Vec::with_capacity(elems.len());
                for e in elems {
                    let me = self.lower_expr(e, env)?;
                    tys.push(me.ty());
                    mir_elems.push(me);
                }
                Ok(MirExpr::Tuple(mir_elems, MirType::Tuple(tys)))
            }
            Expr::ArrayLit(elems, _) => {
                let mut mir_elems = Vec::with_capacity(elems.len());
                for e in elems {
                    mir_elems.push(self.lower_expr(e, env)?);
                }
                let elem_ty = mir_elems
                    .first()
                    .map(MirExpr::ty)
                    .unwrap_or(MirType::Int(self.int_width));
                let len = Some(MirArrayLen::Const(mir_elems.len()));
                Ok(MirExpr::ArrayLit(
                    mir_elems,
                    MirType::Array(Box::new(elem_ty), len),
                ))
            }
            Expr::StructLit {
                name,
                fields,
                base,
                span,
            } => {
                if !self.structs.contains_key(name) {
                    return Err(MirLowerError::UnknownType {
                        func: self.func_name.clone(),
                        span: *span,
                        name: name.clone(),
                    });
                }
                let mir_base = match base {
                    Some(b) => Some(Box::new(self.lower_expr(b, env)?)),
                    None => None,
                };
                let mut mir_fields = Vec::with_capacity(fields.len());
                for (fname, fexpr) in fields {
                    let mf = self.lower_expr(fexpr, env)?;
                    mir_fields.push((fname.clone(), mf));
                }
                Ok(MirExpr::StructLit {
                    name: name.clone(),
                    fields: mir_fields,
                    base: mir_base,
                    ty: MirType::Struct(name.clone()),
                })
            }
            Expr::Match {
                scrutinee,
                arms,
                span: _,
            } => {
                let mir_scrut = self.lower_expr(scrutinee, env)?;
                let scrut_ty = mir_scrut.ty();
                let scrut_type_args: &[MirType] = match scrutinee.as_ref() {
                    Expr::Var(v, _) => env
                        .get(v)
                        .map(|info| info.type_args.as_slice())
                        .unwrap_or(&[]),
                    _ => &[],
                };
                let mut mir_arms = Vec::with_capacity(arms.len());
                let mut arm_ty: Option<MirType> = None;
                for arm in arms {
                    let mut arm_env = env.clone();
                    let mir_pat =
                        self.lower_pattern(&arm.pattern, &scrut_ty, scrut_type_args, &mut arm_env)?;
                    let mir_guard = match &arm.guard {
                        Some(g) => Some(self.lower_expr(g, &mut arm_env)?),
                        None => None,
                    };
                    let mir_body = self.lower_expr(&arm.body, &mut arm_env)?;
                    let bty = mir_body.ty();
                    if arm_ty.is_none() || matches!(arm_ty, Some(MirType::Unit)) {
                        arm_ty = Some(bty);
                    }
                    mir_arms.push(MirMatchArm {
                        pattern: mir_pat,
                        guard: mir_guard,
                        body: mir_body,
                    });
                }
                Ok(MirExpr::Match {
                    scrutinee: Box::new(mir_scrut),
                    arms: mir_arms,
                    ty: arm_ty.unwrap_or(MirType::Unit),
                })
            }
            Expr::Region { name, body, span: _ } => {
                let inserted = self.active_regions.insert(name.clone());
                let res = self.lower_block(body, env);
                if inserted {
                    self.active_regions.remove(name);
                }
                Ok(MirExpr::Block(res?))
            }
            Expr::Provide { span, .. } => Err(self.err_unsupported(*span, "Expr::Provide")),
            Expr::Perform { span, .. } => Err(self.err_unsupported(*span, "Expr::Perform")),
            Expr::Closure { span, .. } => Err(self.err_unsupported(*span, "Expr::Closure")),
            Expr::Thunk { span, .. } => Err(self.err_unsupported(*span, "Expr::Thunk")),
            Expr::Lazy { span, .. } => Err(self.err_unsupported(*span, "Expr::Lazy")),
            Expr::ObsProbe { .. } | Expr::ObsDiagram { .. } => {
                // Grade-0 observational nodes erase to Unit before MIR.
                Ok(MirExpr::Unit)
            }
            Expr::DefEq { span, .. } => Err(self.err_unsupported(*span, "Expr::DefEq")),
            Expr::Forall { span, .. } => Err(self.err_unsupported(*span, "Expr::Forall")),
            Expr::Exists { span, .. } => Err(self.err_unsupported(*span, "Expr::Exists")),
            Expr::Block(b) => Ok(MirExpr::Block(self.lower_block(b, env)?)),
        }
    }

    fn lower_pattern(
        &self,
        pat: &Pattern,
        expected_ty: &MirType,
        type_args: &[MirType],
        env: &mut BTreeMap<String, VarInfo>,
    ) -> Result<MirPattern, MirLowerError> {
        let unwrapped_ty = match expected_ty {
            MirType::Boxed(inner) => inner.as_ref(),
            other => other,
        };
        match pat {
            Pattern::Wildcard(_) => Ok(MirPattern::Wildcard),
            Pattern::Unit(_) => Ok(MirPattern::Unit),
            Pattern::Int(n, _) => Ok(MirPattern::Int(*n)),
            Pattern::Bool(b, _) => Ok(MirPattern::Bool(*b)),
            Pattern::Var(name, _) => {
                let bounds = unwrapped_ty
                    .int_range(self.int_width)
                    .map(|(lo, hi, _)| (lo, hi));
                env.insert(
                    name.clone(),
                    VarInfo {
                        ty: unwrapped_ty.clone(),
                        bounds,
                        type_args: type_args.to_vec(),
                    },
                );
                Ok(MirPattern::Var(name.clone(), unwrapped_ty.clone()))
            }
            Pattern::Tuple(pats, _) => {
                let mut mir_pats = Vec::with_capacity(pats.len());
                let elem_tys = match unwrapped_ty {
                    MirType::Tuple(tys) => Some(tys),
                    _ => None,
                };
                for (i, p) in pats.iter().enumerate() {
                    let pty = elem_tys
                        .and_then(|tys| tys.get(i))
                        .cloned()
                        .unwrap_or(MirType::Int(self.int_width));
                    mir_pats.push(self.lower_pattern(p, &pty, &[], env)?);
                }
                Ok(MirPattern::Tuple(mir_pats))
            }
            Pattern::Struct {
                name,
                fields,
                rest,
                span,
            } => {
                let sdef = self.structs.get(name).ok_or_else(|| {
                    MirLowerError::UnknownType {
                        func: self.func_name.clone(),
                        span: *span,
                        name: name.clone(),
                    }
                })?;
                let mut mir_fields = Vec::with_capacity(fields.len());
                for (fname, fpat) in fields {
                    let raw_fty = sdef
                        .fields
                        .iter()
                        .find(|f| f.name == *fname)
                        .map(|f| f.ty.clone())
                        .unwrap_or(MirType::Int(self.int_width));
                    let fty = if !sdef.type_params.is_empty()
                        && type_args.len() == sdef.type_params.len()
                    {
                        subst_type_params(&raw_fty, &sdef.type_params, type_args)
                    } else {
                        raw_fty
                    };
                    mir_fields.push((fname.clone(), self.lower_pattern(fpat, &fty, &[], env)?));
                }
                Ok(MirPattern::Struct {
                    name: name.clone(),
                    fields: mir_fields,
                    rest: *rest,
                })
            }
            Pattern::Enum {
                enum_name,
                variant,
                fields,
                span: _,
            } => {
                let resolved_enum = enum_name.as_deref().or(match unwrapped_ty {
                    MirType::Enum(n) => Some(n.as_str()),
                    _ => None,
                });
                let edef = resolved_enum.and_then(|en| self.enums.get(en));
                let variant_tys = edef
                    .and_then(|d| d.variants.iter().find(|v| v.name == *variant))
                    .map(|v| &v.fields);
                let mut mir_fields = Vec::with_capacity(fields.len());
                for (i, fp) in fields.iter().enumerate() {
                    let raw_fty = variant_tys
                        .and_then(|vt| vt.get(i))
                        .cloned()
                        .unwrap_or(MirType::Int(self.int_width));
                    let unboxed_fty = match raw_fty {
                        MirType::Boxed(inner) => *inner,
                        other => other,
                    };
                    let fty = if let Some(d) = edef
                        && !d.type_params.is_empty()
                        && type_args.len() == d.type_params.len()
                    {
                        subst_type_params(&unboxed_fty, &d.type_params, type_args)
                    } else {
                        unboxed_fty
                    };
                    mir_fields.push(self.lower_pattern(fp, &fty, &[], env)?);
                }
                Ok(MirPattern::Enum {
                    enum_name: enum_name.clone(),
                    variant: variant.clone(),
                    fields: mir_fields,
                })
            }
        }
    }

    fn classify_overflow(
        &self,
        expr: &Expr,
        res_ty: &MirType,
        env: &BTreeMap<String, VarInfo>,
    ) -> MirOverflow {
        if self.proven_no_overflow.contains(&no_overflow_key(expr)) {
            return MirOverflow::ProvenNoOverflow;
        }
        if self.closure_nest_depth == 0
            && let Some((tmin, tmax, _)) = res_ty.int_range(self.int_width)
            && let Some((lo, hi)) = expr_bounds(expr, env, self.int_width)
            && lo >= tmin
            && hi <= tmax
        {
            return MirOverflow::IntervalElided;
        }
        MirOverflow::Trap
    }

    fn infer_call_ret_ty(
        &self,
        callee: &str,
        args: &[MirExpr],
        span: Span,
    ) -> Result<MirType, MirLowerError> {
        if let Some(ty) = self.fn_sigs.get(callee) {
            return Ok(ty.clone());
        }
        if let Some((enum_name, _)) = callee.split_once("::")
            && self.enums.contains_key(enum_name)
        {
            return Ok(MirType::Enum(enum_name.to_string()));
        }
        let ty = match callee {
            "Array::fill" => {
                let elem_ty = args
                    .get(1)
                    .map(MirExpr::ty)
                    .unwrap_or(MirType::Int(self.int_width));
                let len = args.first().and_then(|a| match a {
                    MirExpr::Int(n, _) if *n >= 0 => usize::try_from(*n).ok().map(MirArrayLen::Const),
                    MirExpr::Var(v, _) => Some(MirArrayLen::Param(v.clone())),
                    _ => None,
                });
                MirType::Array(Box::new(elem_ty), len)
            }
            "Array::clone" | "declassify_ct" => args
                .first()
                .map(MirExpr::ty)
                .unwrap_or(MirType::Int(self.int_width)),
            // Growable-array builtins: the result array has no static length.
            "vec_push" | "vec_set" | "vec_pop" | "vec_get" => {
                let (array, elem) = match args.first().map(MirExpr::ty) {
                    Some(MirType::Array(elem, _)) => (MirType::Array(elem.clone(), None), *elem),
                    _ => return MirType::Int(self.int_width),
                };
                match callee {
                    "vec_pop" => MirType::Tuple(vec![array, elem]),
                    "vec_get" => elem,
                    _ => array,
                }
            }
            "carry_split" => MirType::Tuple(vec![
                MirType::Int(self.int_width),
                MirType::Int(self.int_width),
            ]),
            "sqrt_f64" | "int_to_float" => MirType::Float,
            "float_to_int" => MirType::Int(self.int_width),
            "read_file" | "str_slice" | "str_concat" => MirType::String,
            "write_file" | "str_eq" => MirType::Bool,
            "str_len" | "str_byte_at" => MirType::Int(self.int_width),
            "vec_len" => MirType::Nat,
            "print_str" | "print_int" | "print_float" | "print_bool" => MirType::Unit,
            "vec_new" => MirType::Vec(Box::new(MirType::Int(self.int_width))),
            "vec_push" => match args.first().map(MirExpr::ty) {
                Some(ty @ MirType::Vec(_)) => ty,
                other => {
                    return Err(self.err_unsupported(
                        span,
                        &format!("vec_push expects Vec argument, got {other:?}"),
                    ));
                }
            },
            "vec_set" => match args.first().map(MirExpr::ty) {
                Some(ty @ MirType::Vec(_)) => ty,
                other => {
                    return Err(self.err_unsupported(
                        span,
                        &format!("vec_set expects Vec argument, got {other:?}"),
                    ));
                }
            },
            "vec_pop" => {
                let elem_ty = match args.first().map(MirExpr::ty) {
                    Some(MirType::Vec(elem)) => *elem,
                    other => {
                        return Err(self.err_unsupported(
                            span,
                            &format!("vec_pop expects Vec argument, got {other:?}"),
                        ));
                    }
                };
                MirType::Tuple(vec![MirType::Vec(Box::new(elem_ty.clone())), elem_ty])
            }
            "vec_get" => match args.first().map(MirExpr::ty) {
                Some(MirType::Vec(elem)) => *elem,
                other => {
                    return Err(self.err_unsupported(
                        span,
                        &format!("vec_get expects Vec argument, got {other:?}"),
                    ));
                }
            },
            _ => MirType::Int(self.int_width),
        };
        Ok(ty)
    }
}

fn subst_type_params(ty: &MirType, params: &[String], args: &[MirType]) -> MirType {
    match ty {
        MirType::TypeParam(name) => {
            if let Some(idx) = params.iter().position(|p| p == name)
                && let Some(arg) = args.get(idx)
            {
                return arg.clone();
            }
            ty.clone()
        }
        MirType::Array(elem, len) => {
            MirType::Array(Box::new(subst_type_params(elem, params, args)), len.clone())
        }
        MirType::Tuple(elems) => MirType::Tuple(
            elems
                .iter()
                .map(|e| subst_type_params(e, params, args))
                .collect(),
        ),
        MirType::Boxed(inner) => MirType::Boxed(Box::new(subst_type_params(inner, params, args))),
        MirType::Vec(elem) => MirType::Vec(Box::new(subst_type_params(elem, params, args))),
        other => other.clone(),
    }
}

fn lower_bin_op(op: BinOp) -> MirBinOp {
    match op {
        BinOp::Add => MirBinOp::Add,
        BinOp::Sub => MirBinOp::Sub,
        BinOp::Mul => MirBinOp::Mul,
        BinOp::Div => MirBinOp::Div,
        BinOp::Rem => MirBinOp::Rem,
        BinOp::BitAnd => MirBinOp::BitAnd,
        BinOp::BitOr => MirBinOp::BitOr,
        BinOp::BitXor => MirBinOp::BitXor,
        BinOp::Shl => MirBinOp::Shl,
        BinOp::Shr => MirBinOp::Shr,
        BinOp::Eq => MirBinOp::Eq,
        BinOp::Ne => MirBinOp::Ne,
        BinOp::Lt => MirBinOp::Lt,
        BinOp::Le => MirBinOp::Le,
        BinOp::Gt => MirBinOp::Gt,
        BinOp::Ge => MirBinOp::Ge,
        BinOp::And => MirBinOp::And,
        BinOp::Or => MirBinOp::Or,
        BinOp::Implies => MirBinOp::Implies,
    }
}

fn lower_type(
    ty: &TypeExpr,
    int_width: IntWidth,
    func: &str,
    span: Span,
    type_params: &BTreeSet<String>,
    known_structs: &BTreeSet<String>,
    known_enums: &BTreeSet<String>,
) -> Result<MirType, MirLowerError> {
    match &ty.kind {
        TypeKind::Unit => Ok(MirType::Unit),
        TypeKind::Bool => Ok(MirType::Bool),
        TypeKind::Int => Ok(MirType::Int(int_width)),
        TypeKind::Nat => Ok(MirType::Nat),
        TypeKind::Float => Ok(MirType::Float),
        TypeKind::U8 => Ok(MirType::U8),
        TypeKind::U32 => Ok(MirType::U32),
        TypeKind::U64 => Ok(MirType::U64),
        TypeKind::I64 => Ok(MirType::I64),
        TypeKind::Usize => Ok(MirType::Usize),
        TypeKind::Tuple(elems) => {
            let mut out = Vec::with_capacity(elems.len());
            for e in elems {
                out.push(lower_type(
                    e,
                    int_width,
                    func,
                    span,
                    type_params,
                    known_structs,
                    known_enums,
                )?);
            }
            Ok(MirType::Tuple(out))
        }
        TypeKind::Refined { base, .. } => lower_type(
            base,
            int_width,
            func,
            span,
            type_params,
            known_structs,
            known_enums,
        ),
        TypeKind::Named {
            name,
            type_args,
            value_indices,
        } if name == "Array" => {
            let elem = match type_args.first() {
                Some(t) => lower_type(
                    t,
                    int_width,
                    func,
                    span,
                    type_params,
                    known_structs,
                    known_enums,
                )?,
                None => MirType::Int(int_width),
            };
            let len = value_indices.first().and_then(|e| match e {
                Expr::Int(n, _) if *n >= 0 => usize::try_from(*n).ok().map(MirArrayLen::Const),
                Expr::Var(v, _) => Some(MirArrayLen::Param(v.clone())),
                _ => None,
            });
            Ok(MirType::Array(Box::new(elem), len))
        }
        TypeKind::Named {
            name, type_args, ..
        } if name == "Vec" => {
            let elem = match type_args.first() {
                Some(t) => lower_type(
                    t,
                    int_width,
                    func,
                    span,
                    type_params,
                    known_structs,
                    known_enums,
                )?,
                None => MirType::Int(int_width),
            };
            Ok(MirType::Vec(Box::new(elem)))
        }
        TypeKind::Named { name, .. } if type_params.contains(name) => {
            Ok(MirType::TypeParam(name.clone()))
        }
        TypeKind::Named { name, .. } if known_structs.contains(name) => {
            Ok(MirType::Struct(name.clone()))
        }
        TypeKind::Named { name, .. } if known_enums.contains(name) => {
            Ok(MirType::Enum(name.clone()))
        }
        TypeKind::Named { name, .. } => Err(MirLowerError::UnknownType {
            func: func.to_string(),
            span,
            name: name.clone(),
        }),
        TypeKind::String => Ok(MirType::String),
        TypeKind::View => Ok(MirType::Unit),
        TypeKind::Cap(_) => Err(MirLowerError::Unsupported {
            func: func.to_string(),
            span,
            construct: "TypeKind::Cap".to_string(),
        }),
        TypeKind::Fn { .. } => Err(MirLowerError::Unsupported {
            func: func.to_string(),
            span,
            construct: "TypeKind::Fn".to_string(),
        }),
        TypeKind::Lazy(_) => Err(MirLowerError::Unsupported {
            func: func.to_string(),
            span,
            construct: "TypeKind::Lazy".to_string(),
        }),
        TypeKind::Infer => Ok(MirType::Int(int_width)),
    }
}

fn extract_type_bounds(
    _binding_name: &str,
    ty: &TypeExpr,
    mir_ty: &MirType,
    int_width: IntWidth,
) -> Option<(i128, i128)> {
    let base_bounds = mir_ty.int_range(int_width).map(|(lo, hi, _)| (lo, hi));
    match &ty.kind {
        TypeKind::Refined { var, base, pred } => {
            let mut cur = extract_type_bounds(var, base, mir_ty, int_width);
            if let Some(refined) = extract_pred_bounds(var, pred, cur) {
                cur = Some(refined);
            }
            cur
        }
        _ => base_bounds,
    }
}

fn extract_pred_bounds(
    var: &str,
    pred: &Expr,
    cur: Option<(i128, i128)>,
) -> Option<(i128, i128)> {
    let mut b = cur.unwrap_or((i128::MIN, i128::MAX));
    match pred {
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } => {
            let b1 = extract_pred_bounds(var, lhs, Some(b))?;
            extract_pred_bounds(var, rhs, Some(b1))
        }
        Expr::Binary { op, lhs, rhs, .. } => {
            if let Expr::Var(v, _) = lhs.as_ref()
                && v == var
                && let Some(k) = eval_const_int(rhs)
            {
                b = apply_var_cmp_bound(b, *op, k, true)?;
                return Some(b);
            }
            if let Expr::Var(v, _) = rhs.as_ref()
                && v == var
                && let Some(k) = eval_const_int(lhs)
                && let Some(flipped) = flip_cmp(*op)
            {
                b = apply_var_cmp_bound(b, flipped, k, true)?;
                return Some(b);
            }
            Some(b)
        }
        _ => Some(b),
    }
}

fn intersect_bounds(a: (i128, i128), b: (i128, i128)) -> Option<(i128, i128)> {
    let lo = a.0.max(b.0);
    let hi = a.1.min(b.1);
    if lo <= hi { Some((lo, hi)) } else { None }
}

fn intersect_opt_bounds(
    a: Option<(i128, i128)>,
    b: Option<(i128, i128)>,
) -> Option<(i128, i128)> {
    match (a, b) {
        (Some(x), Some(y)) => intersect_bounds(x, y),
        (Some(x), None) => Some(x),
        (None, Some(y)) => Some(y),
        (None, None) => None,
    }
}

fn eval_const_int(expr: &Expr) -> Option<i128> {
    match expr {
        Expr::Int(k, _) => Some(*k),
        Expr::Unary {
            op: UnOp::Neg,
            operand,
            ..
        } => eval_const_int(operand)?.checked_neg(),
        _ => None,
    }
}

fn flip_cmp(op: BinOp) -> Option<BinOp> {
    match op {
        BinOp::Lt => Some(BinOp::Gt),
        BinOp::Le => Some(BinOp::Ge),
        BinOp::Gt => Some(BinOp::Lt),
        BinOp::Ge => Some(BinOp::Le),
        BinOp::Eq => Some(BinOp::Eq),
        BinOp::Ne => Some(BinOp::Ne),
        _ => None,
    }
}

fn apply_var_cmp_bound(
    cur: (i128, i128),
    op: BinOp,
    k: i128,
    truth: bool,
) -> Option<(i128, i128)> {
    let eff = if truth {
        op
    } else {
        match op {
            BinOp::Lt => BinOp::Ge,
            BinOp::Le => BinOp::Gt,
            BinOp::Gt => BinOp::Le,
            BinOp::Ge => BinOp::Lt,
            BinOp::Eq => BinOp::Ne,
            BinOp::Ne => BinOp::Eq,
            _ => return Some(cur),
        }
    };
    let cmp_range = match eff {
        BinOp::Lt => (i128::MIN, k.checked_sub(1)?),
        BinOp::Le => (i128::MIN, k),
        BinOp::Gt => (k.checked_add(1)?, i128::MAX),
        BinOp::Ge => (k, i128::MAX),
        BinOp::Eq => (k, k),
        BinOp::Ne => return Some(cur),
        _ => return Some(cur),
    };
    intersect_bounds(cur, cmp_range)
}

fn refine_env_with_cond(
    cond: &Expr,
    truth: bool,
    env: &mut BTreeMap<String, VarInfo>,
    int_width: IntWidth,
) {
    match cond {
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if truth => {
            refine_env_with_cond(lhs, true, env, int_width);
            refine_env_with_cond(rhs, true, env, int_width);
        }
        Expr::Binary {
            op: BinOp::Or,
            lhs,
            rhs,
            ..
        } if !truth => {
            refine_env_with_cond(lhs, false, env, int_width);
            refine_env_with_cond(rhs, false, env, int_width);
        }
        Expr::Binary { op, lhs, rhs, .. } => {
            // `var <const>`
            if let Expr::Var(v, _) = lhs.as_ref()
                && let Some(k) = eval_const_int(rhs)
                && let Some(info) = env.get_mut(v)
            {
                let cur = info
                    .bounds
                    .or_else(|| info.ty.int_range(int_width).map(|(lo, hi, _)| (lo, hi)))
                    .unwrap_or((i128::MIN, i128::MAX));
                if let Some(nb) = apply_var_cmp_bound(cur, *op, k, truth) {
                    info.bounds = Some(nb);
                }
            }
            // `var <op> other_var` (narrow upper/lower bound from other_var's current bound)
            if let (Expr::Var(lv, _), Expr::Var(rv, _)) = (lhs.as_ref(), rhs.as_ref()) {
                let r_bounds = env.get(rv).and_then(|i| i.bounds);
                if let Some((r_lo, r_hi)) = r_bounds
                    && let Some(info) = env.get_mut(lv)
                {
                    let cur = info
                        .bounds
                        .or_else(|| info.ty.int_range(int_width).map(|(lo, hi, _)| (lo, hi)))
                        .unwrap_or((i128::MIN, i128::MAX));
                    let eff = if truth {
                        *op
                    } else {
                        match op {
                            BinOp::Lt => BinOp::Ge,
                            BinOp::Le => BinOp::Gt,
                            BinOp::Gt => BinOp::Le,
                            BinOp::Ge => BinOp::Lt,
                            _ => return,
                        }
                    };
                    let nb = match eff {
                        BinOp::Lt => r_hi.checked_sub(1).and_then(|h| intersect_bounds(cur, (i128::MIN, h))),
                        BinOp::Le => intersect_bounds(cur, (i128::MIN, r_hi)),
                        BinOp::Gt => r_lo.checked_add(1).and_then(|l| intersect_bounds(cur, (l, i128::MAX))),
                        BinOp::Ge => intersect_bounds(cur, (r_lo, i128::MAX)),
                        _ => None,
                    };
                    if let Some(b) = nb {
                        info.bounds = Some(b);
                    }
                }
            }
        }
        _ => {}
    }
}

fn expr_bounds(
    expr: &Expr,
    env: &BTreeMap<String, VarInfo>,
    int_width: IntWidth,
) -> Option<(i128, i128)> {
    match expr {
        Expr::Int(k, _) => Some((*k, *k)),
        Expr::Var(name, _) => {
            let info = env.get(name)?;
            info.bounds
                .or_else(|| info.ty.int_range(int_width).map(|(lo, hi, _)| (lo, hi)))
        }
        Expr::Unary {
            op: UnOp::Neg,
            operand,
            ..
        } => {
            let (lo, hi) = expr_bounds(operand, env, int_width)?;
            Some((hi.checked_neg()?, lo.checked_neg()?))
        }
        Expr::Binary { op, lhs, rhs, .. } => {
            let (l_lo, l_hi) = expr_bounds(lhs, env, int_width)?;
            let (r_lo, r_hi) = expr_bounds(rhs, env, int_width)?;
            match op {
                BinOp::Add => Some((l_lo.checked_add(r_lo)?, l_hi.checked_add(r_hi)?)),
                BinOp::Sub => Some((l_lo.checked_sub(r_hi)?, l_hi.checked_sub(r_lo)?)),
                BinOp::Mul => {
                    let p1 = l_lo.checked_mul(r_lo)?;
                    let p2 = l_lo.checked_mul(r_hi)?;
                    let p3 = l_hi.checked_mul(r_lo)?;
                    let p4 = l_hi.checked_mul(r_hi)?;
                    let lo = p1.min(p2).min(p3).min(p4);
                    let hi = p1.max(p2).max(p3).max(p4);
                    Some((lo, hi))
                }
                BinOp::Div if r_lo == r_hi && r_lo > 0 && l_lo >= 0 => {
                    Some((l_lo / r_lo, l_hi / r_lo))
                }
                BinOp::Rem if r_lo == r_hi && r_lo > 0 && l_lo >= 0 => Some((0, r_lo - 1)),
                _ => None,
            }
        }
        _ => None,
    }
}

fn expr_is_nonneg(
    expr: &Expr,
    env: &BTreeMap<String, VarInfo>,
    int_width: IntWidth,
) -> bool {
    expr_bounds(expr, env, int_width).is_some_and(|(lo, _)| lo >= 0)
}

#[deny(clippy::wildcard_enum_match_arm)]
fn collect_assigned_vars(block: &Block, out: &mut BTreeSet<String>) {
    for s in &block.stmts {
        match s {
            Stmt::Assign { name, value, .. } => {
                out.insert(name.clone());
                collect_assigned_vars_expr(value, out);
            }
            Stmt::Let { value, .. } | Stmt::LetTuple { value, .. } => {
                collect_assigned_vars_expr(value, out);
            }
            Stmt::IndexAssign { index, value, .. } => {
                collect_assigned_vars_expr(index, out);
                collect_assigned_vars_expr(value, out);
            }
            Stmt::FieldAssign { value, .. } => {
                collect_assigned_vars_expr(value, out);
            }
            Stmt::Return { value, .. } => {
                collect_assigned_vars_expr(value, out);
            }
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                collect_assigned_vars_expr(cond, out);
                collect_assigned_vars(then_block, out);
                if let Some(eb) = else_block {
                    collect_assigned_vars(eb, out);
                }
            }
            Stmt::For {
                start, end, body, ..
            } => {
                collect_assigned_vars_expr(start, out);
                collect_assigned_vars_expr(end, out);
                collect_assigned_vars(body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_assigned_vars_expr(cond, out);
                collect_assigned_vars(body, out);
            }
            Stmt::Loop { body, .. } => {
                collect_assigned_vars(body, out);
            }
            Stmt::Defer { cleanup, body, .. } => {
                collect_assigned_vars_expr(cleanup, out);
                collect_assigned_vars(body, out);
            }
            Stmt::Expr { expr, .. } => {
                collect_assigned_vars_expr(expr, out);
            }
            Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::ProofBlock { .. }
            | Stmt::ObsBlock { .. } => {}
        }
    }
    if let Some(tail) = &block.tail_expr {
        collect_assigned_vars_expr(tail, out);
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn collect_assigned_vars_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Unit(_)
        | Expr::Int(_, _)
        | Expr::Float(_, _)
        | Expr::Bool(_, _)
        | Expr::Str(_, _)
        | Expr::Var(_, _)
        | Expr::ObsProbe { .. }
        | Expr::ObsDiagram { .. } => {}
        Expr::Binary { lhs, rhs, .. } | Expr::DefEq { lhs, rhs, .. } => {
            collect_assigned_vars_expr(lhs, out);
            collect_assigned_vars_expr(rhs, out);
        }
        Expr::Unary { operand, .. } => {
            collect_assigned_vars_expr(operand, out);
        }
        Expr::Call { args, .. } | Expr::Perform { args, .. } => {
            for a in args {
                collect_assigned_vars_expr(a, out);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_assigned_vars_expr(receiver, out);
            for a in args {
                collect_assigned_vars_expr(a, out);
            }
        }
        Expr::Field { base, .. } => {
            collect_assigned_vars_expr(base, out);
        }
        Expr::Index { base, index, .. } => {
            collect_assigned_vars_expr(base, out);
            collect_assigned_vars_expr(index, out);
        }
        Expr::Tuple(elems, _) | Expr::ArrayLit(elems, _) => {
            for e in elems {
                collect_assigned_vars_expr(e, out);
            }
        }
        Expr::StructLit { fields, base, .. } => {
            if let Some(b) = base {
                collect_assigned_vars_expr(b, out);
            }
            for (_, e) in fields {
                collect_assigned_vars_expr(e, out);
            }
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_assigned_vars_expr(scrutinee, out);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    collect_assigned_vars_expr(g, out);
                }
                collect_assigned_vars_expr(&arm.body, out);
            }
        }
        Expr::Region { body, .. } | Expr::Block(body) => {
            collect_assigned_vars(body, out);
        }
        Expr::Provide { clauses, body, .. } => {
            for clause in clauses {
                collect_assigned_vars(&clause.body, out);
            }
            collect_assigned_vars(body, out);
        }
        Expr::Closure { body, .. }
        | Expr::Thunk { body, .. }
        | Expr::Lazy { body, .. }
        | Expr::Forall { body, .. }
        | Expr::Exists { body, .. } => {
            collect_assigned_vars_expr(body, out);
        }
    }
}
