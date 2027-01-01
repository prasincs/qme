//! Direct MIR -> Cranelift 0.135 native machine-code backend (`#![forbid(unsafe_code)]`).
//!
//! Consumes [`qme_core::mir::MirModule`] directly with zero coupling to the AST-based
//! `codegen_cranelift.rs` backend.
//!
//! Key guarantees:
//! - `#![forbid(unsafe_code)]`: zero `unsafe` blocks.
//! - Exhaustive matching on [`MirType`], [`MirStmt`], [`MirExpr`], [`MirBinOp`], and
//!   [`MirUnOp`] — unsupported constructs return an explicit `Err(...)`.
//! - Honors [`MirOverflow`]:
//!   - [`MirOverflow::Trap`] (and `None`): emits checked overflow instructions
//!     (`sadd_overflow` / `ssub_overflow` / `smul_overflow`, or unsigned equivalents)
//!     branching to a trap stub that exits with status `101`.
//!   - [`MirOverflow::ProvenNoOverflow`] and [`MirOverflow::IntervalElided`]:
//!     emits bare fast `iadd` / `isub` / `imul` / `ineg` with no overflow branch.
//! - Honors `Nat` strength-reduction markers:
//!   - [`MirBinOp::NatShiftRight`]: emits bare `ushr_imm`.
//!   - [`MirBinOp::NatBitAnd`]: emits bare `band_imm`.
//! - Emits explicit div/rem-by-zero and signed `i64::MIN / -1` (`MIN % -1`) checks
//!   trapping with exit status `101`.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{
    AbiParam, Block as ClBlock, InstBuilder, Signature, Type, Value, types,
};
use cranelift_codegen::isa::CallConv;
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Variable};
use cranelift_module::{FuncId, Linkage, Module};
use cranelift_object::{ObjectBuilder, ObjectModule};
use qme_core::codegen_rust::IntWidth;
use qme_core::mir::{MirBinOp, MirBlock, MirExpr, MirFunction, MirModule, MirOverflow, MirStmt, MirType, MirUnOp};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use target_lexicon::Triple;

static MIR_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Exit code emitted by all MIR runtime traps (overflow, div/rem by zero, `MIN / -1`).
pub const MIR_TRAP_EXIT_CODE: i32 = 101;

/// Options controlling MIR -> Cranelift compilation.
#[derive(Debug, Clone)]
pub struct MirCraneliftOptions {
    /// Cranelift `opt_level` setting (`"none"`, `"speed"`, or `"speed_and_size"`).
    pub opt_level: String,
    /// Optional entry function name to invoke from a generated `main()` driver.
    pub entry_fn: Option<String>,
}

impl Default for MirCraneliftOptions {
    fn default() -> Self {
        Self {
            opt_level: "speed".to_string(),
            entry_fn: None,
        }
    }
}

/// Output artifact produced by [`compile_mir_to_object`].
#[derive(Debug, Clone)]
pub struct MirCraneliftObject {
    pub object_bytes: Vec<u8>,
    pub sha256: String,
    pub entry_fn: Option<String>,
    pub exported_fns: Vec<String>,
}

/// Outcome of compiling and executing a MIR function via [`run_mir_fn_i64`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirRunResult {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
    pub value_i64: Option<i64>,
}

/// Self-contained C trap stub (zero coupling to `codegen_cranelift.rs`).
const MIR_TRAP_SHIM_C: &str = r#"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

void qme_mir_rt_trap_overflow(void) {
    fprintf(stderr, "qme mir runtime error: integer overflow\n");
    exit(101);
}

void qme_mir_rt_trap_div_zero(void) {
    fprintf(stderr, "qme mir runtime error: integer division or remainder by zero\n");
    exit(101);
}

void qme_mir_rt_trap_div_overflow(void) {
    fprintf(stderr, "qme mir runtime error: signed integer division or remainder overflow (MIN / -1)\n");
    exit(101);
}
"#;

/// Returns the exported linker symbol name for a lowered MIR function.
pub fn mir_symbol_name(fn_name: &str) -> String {
    format!("qme_mir_fn_{fn_name}")
}

/// Converts a [`MirType`] into a Cranelift IR [`Type`].
///
/// `Ok(None)` represents zero-sized [`MirType::Unit`].
fn lower_mir_type(ty: &MirType, int_width: IntWidth) -> Result<Option<Type>, String> {
    match ty {
        MirType::Unit => Ok(None),
        MirType::Bool => Ok(Some(types::I8)),
        MirType::Int(IntWidth::I64) | MirType::I64 => Ok(Some(types::I64)),
        MirType::Nat => match int_width {
            IntWidth::I64 => Ok(Some(types::I64)),
            IntWidth::I128 => Err("unsupported MIR type `Nat(I128)` for Cranelift MIR backend".to_string()),
        },
        MirType::U8 => Ok(Some(types::I8)),
        MirType::U32 => Ok(Some(types::I32)),
        MirType::U64 | MirType::Usize => Ok(Some(types::I64)),
        MirType::Float => Ok(Some(types::F64)),
        MirType::Int(IntWidth::I128) => {
            Err("unsupported MIR type `Int(I128)` for Cranelift MIR backend".to_string())
        }
        MirType::Array(_, _) => {
            Err("unsupported MIR type `Array` for Cranelift MIR backend".to_string())
        }
        MirType::Tuple(_) => {
            Err("unsupported MIR type `Tuple` for Cranelift MIR backend".to_string())
        }
        MirType::Struct(name) => {
            Err(format!("unsupported MIR type `Struct({name})` for Cranelift MIR backend"))
        }
        MirType::Enum(name) => {
            Err(format!("unsupported MIR type `Enum({name})` for Cranelift MIR backend"))
        }
        MirType::TypeParam(name) => {
            Err(format!("unsupported MIR type `TypeParam({name})` for Cranelift MIR backend"))
        }
        MirType::Boxed(_) => {
            Err("unsupported MIR type `Boxed` for Cranelift MIR backend".to_string())
        }
        MirType::String => {
            Err("unsupported MIR type `String` for Cranelift MIR backend".to_string())
        }
        MirType::Vec(_) => {
            Err("unsupported MIR type `Vec` for Cranelift MIR backend".to_string())
        }
    }
}

fn is_unsigned_int(ty: &MirType) -> bool {
    matches!(
        ty,
        MirType::U8 | MirType::U32 | MirType::U64 | MirType::Usize
    )
}

fn is_signed_int(ty: &MirType) -> bool {
    matches!(ty, MirType::Int(_) | MirType::I64 | MirType::Nat)
}

fn is_float(ty: &MirType) -> bool {
    matches!(ty, MirType::Float)
}

fn signed_min_i64(cl_ty: Type) -> i64 {
    match cl_ty {
        types::I8 => i64::from(i8::MIN),
        types::I32 => i64::from(i32::MIN),
        types::I64 => i64::MIN,
        _ => i64::MIN,
    }
}

fn sha256_hex(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    let digest = hasher.finalize();
    let mut out = String::with_capacity(digest.len() * 2);
    for b in digest {
        let _ = write!(out, "{b:02x}");
    }
    out
}

#[derive(Clone)]
struct FnSigInfo {
    func_id: FuncId,
    param_tys: Vec<MirType>,
}

#[derive(Clone)]
struct VarInfo {
    var: Option<Variable>,
    ty: MirType,
}

#[derive(Clone, Copy)]
struct LoopTargets {
    break_block: ClBlock,
    continue_block: ClBlock,
}

struct MirTrapImports {
    call_conv: CallConv,
    trap_overflow: Option<FuncId>,
    trap_div_zero: Option<FuncId>,
    trap_div_overflow: Option<FuncId>,
}

impl MirTrapImports {
    fn new(call_conv: CallConv) -> Self {
        Self {
            call_conv,
            trap_overflow: None,
            trap_div_zero: None,
            trap_div_overflow: None,
        }
    }

    fn declare_void(
        module: &mut ObjectModule,
        call_conv: CallConv,
        name: &str,
    ) -> Result<FuncId, String> {
        let sig = Signature::new(call_conv);
        module
            .declare_function(name, Linkage::Import, &sig)
            .map_err(|e| format!("failed declaring runtime trap `{name}`: {e}"))
    }

    fn overflow(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        if let Some(id) = self.trap_overflow {
            return Ok(id);
        }
        let id = Self::declare_void(module, self.call_conv, "qme_mir_rt_trap_overflow")?;
        self.trap_overflow = Some(id);
        Ok(id)
    }

    fn div_zero(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        if let Some(id) = self.trap_div_zero {
            return Ok(id);
        }
        let id = Self::declare_void(module, self.call_conv, "qme_mir_rt_trap_div_zero")?;
        self.trap_div_zero = Some(id);
        Ok(id)
    }

    fn div_overflow(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        if let Some(id) = self.trap_div_overflow {
            return Ok(id);
        }
        let id = Self::declare_void(module, self.call_conv, "qme_mir_rt_trap_div_overflow")?;
        self.trap_div_overflow = Some(id);
        Ok(id)
    }
}

/// Compiles a [`MirModule`] directly into a native ELF/Mach-O/COFF object file via Cranelift 0.135.
pub fn compile_mir_to_object(
    mir: &MirModule,
    opts: &MirCraneliftOptions,
) -> Result<MirCraneliftObject, String> {
    if mir.int_width != IntWidth::I64 {
        return Err(format!(
            "unsupported MIR int_width `{:?}` for Cranelift MIR backend (only I64 is supported)",
            mir.int_width
        ));
    }

    let mut flag_builder = settings::builder();
    flag_builder
        .set("opt_level", &opts.opt_level)
        .map_err(|e| format!("invalid cranelift opt_level `{}`: {e}", opts.opt_level))?;
    flag_builder
        .set("is_pic", "true")
        .map_err(|e| format!("failed setting cranelift is_pic: {e}"))?;

    let isa_builder = cranelift_codegen::isa::lookup(Triple::host())
        .map_err(|e| format!("unsupported host ISA: {e}"))?;
    let isa = isa_builder
        .finish(settings::Flags::new(flag_builder))
        .map_err(|e| format!("failed finalizing target ISA: {e}"))?;
    let call_conv = isa.default_call_conv();

    let obj_builder = ObjectBuilder::new(
        isa,
        "qme_mir_cranelift_module",
        cranelift_module::default_libcall_names(),
    )
    .map_err(|e| format!("ObjectBuilder::new failed: {e}"))?;
    let mut module = ObjectModule::new(obj_builder);
    let mut traps = MirTrapImports::new(call_conv);

    // Pre-declare every function in the MIR module.
    let mut fn_sigs: BTreeMap<String, FnSigInfo> = BTreeMap::new();
    let mut exported_fns: Vec<String> = Vec::with_capacity(mir.functions.len());
    for f in &mir.functions {
        if !f.type_params.is_empty() {
            return Err(format!(
                "unsupported generic MIR function `{}` with type params {:?}",
                f.name, f.type_params
            ));
        }
        let mut sig = Signature::new(call_conv);
        let mut param_tys = Vec::with_capacity(f.params.len());
        for p in &f.params {
            if let Some(cl_ty) = lower_mir_type(&p.ty, mir.int_width)? {
                sig.params.push(AbiParam::new(cl_ty));
            }
            param_tys.push(p.ty.clone());
        }
        if let Some(ret_cl) = lower_mir_type(&f.ret_ty, mir.int_width)? {
            sig.returns.push(AbiParam::new(ret_cl));
        }
        let sym = mir_symbol_name(&f.name);
        let func_id = module
            .declare_function(&sym, Linkage::Export, &sig)
            .map_err(|e| format!("failed declaring MIR function `{}`: {e}", f.name))?;
        fn_sigs.insert(
            f.name.clone(),
            FnSigInfo {
                func_id,
                param_tys,
            },
        );
        exported_fns.push(f.name.clone());
    }

    let mut ctx = module.make_context();
    let mut fb_ctx = FunctionBuilderContext::new();

    for f in &mir.functions {
        compile_mir_function(f, mir.int_width, &fn_sigs, &mut module, &mut traps, &mut ctx, &mut fb_ctx)?;
    }

    let product = module.finish();
    let object_bytes = product
        .emit()
        .map_err(|e| format!("failed emitting Cranelift MIR object: {e}"))?;
    let sha256 = sha256_hex(&object_bytes);

    let entry_fn = opts
        .entry_fn
        .clone()
        .or_else(|| {
            if fn_sigs.contains_key("main") {
                Some("main".to_string())
            } else {
                None
            }
        });

    Ok(MirCraneliftObject {
        object_bytes,
        sha256,
        entry_fn,
        exported_fns,
    })
}

fn compile_mir_function(
    func: &MirFunction,
    int_width: IntWidth,
    fn_sigs: &BTreeMap<String, FnSigInfo>,
    module: &mut ObjectModule,
    traps: &mut MirTrapImports,
    ctx: &mut cranelift_codegen::Context,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<(), String> {
    let info = fn_sigs
        .get(&func.name)
        .ok_or_else(|| format!("missing predeclared signature for `{}`", func.name))?;

    let mut sig = Signature::new(module.isa().default_call_conv());
    for p in &func.params {
        if let Some(cl_ty) = lower_mir_type(&p.ty, int_width)? {
            sig.params.push(AbiParam::new(cl_ty));
        }
    }
    if let Some(ret_cl) = lower_mir_type(&func.ret_ty, int_width)? {
        sig.returns.push(AbiParam::new(ret_cl));
    }

    ctx.func.signature = sig;
    ctx.func.name = cranelift_codegen::ir::UserFuncName::user(0, info.func_id.as_u32());

    {
        let mut builder = FunctionBuilder::new(&mut ctx.func, fb_ctx);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        builder.seal_block(entry);

        let mut fn_cx = FnCompiler {
            int_width,
            ret_ty: func.ret_ty.clone(),
            fn_sigs,
            module,
            traps,
            builder,
            scopes: vec![BTreeMap::new()],
            loop_stack: Vec::new(),
            terminated: false,
        };

        // Bind function parameters.
        let entry_params: Vec<Value> = fn_cx.builder.block_params(entry).to_vec();
        let mut param_idx = 0usize;
        for p in &func.params {
            let cl_ty = lower_mir_type(&p.ty, int_width)?;
            let var = if let Some(ty) = cl_ty {
                let v = fn_cx.builder.declare_var(ty);
                let val = entry_params[param_idx];
                param_idx += 1;
                fn_cx.builder.def_var(v, val);
                Some(v)
            } else {
                None
            };
            fn_cx.define_var(&p.name, var, p.ty.clone());
        }

        let body_val = fn_cx.compile_block(&func.body)?;
        if !fn_cx.terminated {
            if lower_mir_type(&func.ret_ty, int_width)?.is_some() {
                let val = body_val.ok_or_else(|| {
                    format!(
                        "MIR function `{}` declared return type {:?} but body produced Unit",
                        func.name, func.ret_ty
                    )
                })?;
                fn_cx.builder.ins().return_(&[val]);
            } else {
                fn_cx.builder.ins().return_(&[]);
            }
            fn_cx.terminated = true;
        }

        let frontend_cfg = fn_cx.module.isa().frontend_config();
        fn_cx.builder.finalize(frontend_cfg);
    }

    module
        .define_function(info.func_id, ctx)
        .map_err(|e| format!("Cranelift MIR define_function failed for `{}`: {e:?}", func.name))?;
    module.clear_context(ctx);
    Ok(())
}

struct FnCompiler<'a, 'b> {
    int_width: IntWidth,
    ret_ty: MirType,
    fn_sigs: &'a BTreeMap<String, FnSigInfo>,
    module: &'a mut ObjectModule,
    traps: &'a mut MirTrapImports,
    builder: FunctionBuilder<'b>,
    scopes: Vec<BTreeMap<String, VarInfo>>,
    loop_stack: Vec<LoopTargets>,
    terminated: bool,
}

impl<'a, 'b> FnCompiler<'a, 'b> {
    fn push_scope(&mut self) {
        self.scopes.push(BTreeMap::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn define_var(&mut self, name: &str, var: Option<Variable>, ty: MirType) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name.to_string(), VarInfo { var, ty });
        }
    }

    fn lookup_var(&self, name: &str) -> Result<VarInfo, String> {
        for scope in self.scopes.iter().rev() {
            if let Some(info) = scope.get(name) {
                return Ok(info.clone());
            }
        }
        Err(format!("MIR Cranelift backend: undefined variable `{name}`"))
    }

    fn emit_trap(&mut self, kind: TrapKind) -> Result<(), String> {
        let trap_id = match kind {
            TrapKind::Overflow => self.traps.overflow(self.module)?,
            TrapKind::DivZero => self.traps.div_zero(self.module)?,
            TrapKind::DivOverflow => self.traps.div_overflow(self.module)?,
        };
        let trap_ref = self.module.declare_func_in_func(trap_id, self.builder.func);
        self.builder.ins().call(trap_ref, &[]);
        self.builder.ins().trap(cranelift_codegen::ir::TrapCode::unwrap_user(1));
        Ok(())
    }

    fn emit_trap_if(&mut self, cond: Value, kind: TrapKind) -> Result<(), String> {
        let trap_block = self.builder.create_block();
        let cont_block = self.builder.create_block();
        self.builder
            .ins()
            .brif(cond, trap_block, &[], cont_block, &[]);

        self.builder.switch_to_block(trap_block);
        self.builder.seal_block(trap_block);
        self.emit_trap(kind)?;

        self.builder.switch_to_block(cont_block);
        self.builder.seal_block(cont_block);
        Ok(())
    }

    fn compile_block(&mut self, block: &MirBlock) -> Result<Option<Value>, String> {
        self.push_scope();
        for stmt in &block.stmts {
            if self.terminated {
                break;
            }
            self.compile_stmt(stmt)?;
        }
        let val = if !self.terminated {
            match &block.tail_expr {
                Some(expr) => self.compile_expr(expr)?,
                None => None,
            }
        } else {
            None
        };
        self.pop_scope();
        Ok(val)
    }

    fn compile_stmt(&mut self, stmt: &MirStmt) -> Result<(), String> {
        match stmt {
            MirStmt::Let {
                name,
                mutable: _,
                ty,
                value,
            } => {
                let cl_ty = lower_mir_type(ty, self.int_width)?;
                let val = self.compile_expr(value)?;
                if self.terminated {
                    return Ok(());
                }
                let var = if let Some(t) = cl_ty {
                    let v = self.builder.declare_var(t);
                    let raw = val.ok_or_else(|| {
                        format!("MIR `let {name}` expected value of type {ty:?}, got Unit")
                    })?;
                    let coerced = coerce_int_width(&mut self.builder, raw, &value.ty(), ty)?;
                    self.builder.def_var(v, coerced);
                    Some(v)
                } else {
                    None
                };
                self.define_var(name, var, ty.clone());
                Ok(())
            }
            MirStmt::Assign { name, value } => {
                let info = self.lookup_var(name)?;
                let val = self.compile_expr(value)?;
                if self.terminated {
                    return Ok(());
                }
                if let Some(var) = info.var {
                    let raw = val.ok_or_else(|| {
                        format!("MIR assign to `{name}` expected value, got Unit")
                    })?;
                    let coerced = coerce_int_width(&mut self.builder, raw, &value.ty(), &info.ty)?;
                    self.builder.def_var(var, coerced);
                }
                Ok(())
            }
            MirStmt::Break => {
                let target = self
                    .loop_stack
                    .last()
                    .copied()
                    .ok_or_else(|| "MIR `break` outside of loop".to_string())?;
                self.builder.ins().jump(target.break_block, &[]);
                self.terminated = true;
                Ok(())
            }
            MirStmt::Continue => {
                let target = self
                    .loop_stack
                    .last()
                    .copied()
                    .ok_or_else(|| "MIR `continue` outside of loop".to_string())?;
                self.builder.ins().jump(target.continue_block, &[]);
                self.terminated = true;
                Ok(())
            }
            MirStmt::Return { value } => {
                let val = self.compile_expr(value)?;
                if self.terminated {
                    return Ok(());
                }
                if lower_mir_type(&self.ret_ty, self.int_width)?.is_some() {
                    let raw = val.ok_or_else(|| {
                        format!("MIR `return` expected value of type {:?}, got Unit", self.ret_ty)
                    })?;
                    let coerced = coerce_int_width(
                        &mut self.builder,
                        raw,
                        &value.ty(),
                        &self.ret_ty,
                    )?;
                    self.builder.ins().return_(&[coerced]);
                } else {
                    self.builder.ins().return_(&[]);
                }
                self.terminated = true;
                Ok(())
            }
            MirStmt::If {
                cond,
                then_block,
                else_block,
            } => {
                let cond_opt = self.compile_expr(cond)?;
                if self.terminated {
                    return Ok(());
                }
                let cond_val =
                    cond_opt.ok_or_else(|| "MIR `if` condition produced Unit".to_string())?;

                let then_bb = self.builder.create_block();
                let else_bb = self.builder.create_block();
                let merge_bb = self.builder.create_block();

                self.builder
                    .ins()
                    .brif(cond_val, then_bb, &[], else_bb, &[]);

                // Then branch
                self.builder.switch_to_block(then_bb);
                self.builder.seal_block(then_bb);
                self.terminated = false;
                let _ = self.compile_block(then_block)?;
                let then_terminated = self.terminated;
                if !then_terminated {
                    self.builder.ins().jump(merge_bb, &[]);
                }

                // Else branch
                self.builder.switch_to_block(else_bb);
                self.builder.seal_block(else_bb);
                self.terminated = false;
                if let Some(eb) = else_block {
                    let _ = self.compile_block(eb)?;
                }
                let else_terminated = self.terminated;
                if !else_terminated {
                    self.builder.ins().jump(merge_bb, &[]);
                }

                if then_terminated && else_terminated {
                    self.terminated = true;
                    // Seal unused merge_bb cleanly without switching to it.
                    self.builder.seal_block(merge_bb);
                } else {
                    self.builder.switch_to_block(merge_bb);
                    self.builder.seal_block(merge_bb);
                    self.terminated = false;
                }
                Ok(())
            }
            MirStmt::While { cond, body } => {
                let header_bb = self.builder.create_block();
                let body_bb = self.builder.create_block();
                let exit_bb = self.builder.create_block();

                self.builder.ins().jump(header_bb, &[]);

                self.builder.switch_to_block(header_bb);
                self.terminated = false;
                let cond_opt = self.compile_expr(cond)?;
                if self.terminated {
                    self.builder.seal_block(header_bb);
                    self.builder.seal_block(body_bb);
                    self.builder.seal_block(exit_bb);
                    return Ok(());
                }
                let cond_val =
                    cond_opt.ok_or_else(|| "MIR `while` condition produced Unit".to_string())?;
                self.builder
                    .ins()
                    .brif(cond_val, body_bb, &[], exit_bb, &[]);

                self.builder.switch_to_block(body_bb);
                self.builder.seal_block(body_bb);
                self.terminated = false;
                self.loop_stack.push(LoopTargets {
                    break_block: exit_bb,
                    continue_block: header_bb,
                });
                let _ = self.compile_block(body)?;
                self.loop_stack.pop();
                if !self.terminated {
                    self.builder.ins().jump(header_bb, &[]);
                }

                self.builder.seal_block(header_bb);
                self.builder.switch_to_block(exit_bb);
                self.builder.seal_block(exit_bb);
                self.terminated = false;
                Ok(())
            }
            MirStmt::Loop { body } => {
                let body_bb = self.builder.create_block();
                let exit_bb = self.builder.create_block();

                self.builder.ins().jump(body_bb, &[]);
                self.builder.switch_to_block(body_bb);
                self.terminated = false;
                self.loop_stack.push(LoopTargets {
                    break_block: exit_bb,
                    continue_block: body_bb,
                });
                let _ = self.compile_block(body)?;
                self.loop_stack.pop();
                if !self.terminated {
                    self.builder.ins().jump(body_bb, &[]);
                }

                self.builder.seal_block(body_bb);
                self.builder.switch_to_block(exit_bb);
                self.builder.seal_block(exit_bb);
                self.terminated = false;
                Ok(())
            }
            MirStmt::For {
                var,
                start,
                end,
                inclusive,
                body,
            } => {
                let start_ty = start.ty();
                let start_opt = self.compile_expr(start)?;
                if self.terminated {
                    return Ok(());
                }
                let loop_cl_ty = lower_mir_type(&start_ty, self.int_width)?
                    .ok_or_else(|| "MIR `for` start expression produced Unit".to_string())?;
                let start_val = start_opt
                    .ok_or_else(|| "MIR `for` start expression produced Unit".to_string())?;
                let end_opt = self.compile_expr(end)?;
                if self.terminated {
                    return Ok(());
                }
                let end_val =
                    end_opt.ok_or_else(|| "MIR `for` end expression produced Unit".to_string())?;
                let end_coerced = coerce_int_width(
                    &mut self.builder,
                    end_val,
                    &end.ty(),
                    &start_ty,
                )?;

                let idx_var = self.builder.declare_var(loop_cl_ty);
                self.builder.def_var(idx_var, start_val);
                let end_var = self.builder.declare_var(loop_cl_ty);
                self.builder.def_var(end_var, end_coerced);

                // First-iter flag avoids overflow when incrementing past `MAX` on inclusive ranges.
                let header_bb = self.builder.create_block();
                let body_bb = self.builder.create_block();
                let step_bb = self.builder.create_block();
                let exit_bb = self.builder.create_block();

                self.builder.ins().jump(header_bb, &[]);

                self.builder.switch_to_block(header_bb);
                self.terminated = false;
                let cur = self.builder.use_var(idx_var);
                let bound = self.builder.use_var(end_var);
                let cc = match (*inclusive, is_unsigned_int(&start_ty)) {
                    (false, false) => IntCC::SignedLessThan,
                    (true, false) => IntCC::SignedLessThanOrEqual,
                    (false, true) => IntCC::UnsignedLessThan,
                    (true, true) => IntCC::UnsignedLessThanOrEqual,
                };
                let keep_going = self.builder.ins().icmp(cc, cur, bound);
                self.builder
                    .ins()
                    .brif(keep_going, body_bb, &[], exit_bb, &[]);

                self.builder.switch_to_block(body_bb);
                self.builder.seal_block(body_bb);
                self.terminated = false;
                self.push_scope();
                self.define_var(var, Some(idx_var), start_ty.clone());
                self.loop_stack.push(LoopTargets {
                    break_block: exit_bb,
                    continue_block: step_bb,
                });
                let _ = self.compile_block(body)?;
                self.loop_stack.pop();
                self.pop_scope();
                if !self.terminated {
                    self.builder.ins().jump(step_bb, &[]);
                }

                self.builder.switch_to_block(step_bb);
                self.builder.seal_block(step_bb);
                let cur_step = self.builder.use_var(idx_var);
                let bound_step = self.builder.use_var(end_var);
                if *inclusive {
                    // For inclusive loops, if cur == bound we are done; avoid overflowing MAX.
                    let at_end = self.builder.ins().icmp(IntCC::Equal, cur_step, bound_step);
                    let inc_bb = self.builder.create_block();
                    self.builder.ins().brif(at_end, exit_bb, &[], inc_bb, &[]);
                    self.builder.switch_to_block(inc_bb);
                    self.builder.seal_block(inc_bb);
                    let one = self.builder.ins().iconst(loop_cl_ty, 1);
                    let next = self.builder.ins().iadd(cur_step, one);
                    self.builder.def_var(idx_var, next);
                    self.builder.ins().jump(header_bb, &[]);
                } else {
                    let one = self.builder.ins().iconst(loop_cl_ty, 1);
                    let next = self.builder.ins().iadd(cur_step, one);
                    self.builder.def_var(idx_var, next);
                    self.builder.ins().jump(header_bb, &[]);
                }

                self.builder.seal_block(header_bb);
                self.builder.switch_to_block(exit_bb);
                self.builder.seal_block(exit_bb);
                self.terminated = false;
                Ok(())
            }
            MirStmt::Expr(expr) => {
                let _ = self.compile_expr(expr)?;
                Ok(())
            }
            MirStmt::LetTuple { .. } => {
                Err("unsupported MIR statement `LetTuple` for Cranelift MIR backend".to_string())
            }
            MirStmt::IndexAssign { .. } => {
                Err("unsupported MIR statement `IndexAssign` for Cranelift MIR backend".to_string())
            }
            MirStmt::FieldAssign { .. } => {
                Err("unsupported MIR statement `FieldAssign` for Cranelift MIR backend".to_string())
            }
        }
    }

    fn compile_expr(&mut self, expr: &MirExpr) -> Result<Option<Value>, String> {
        match expr {
            MirExpr::Unit => Ok(None),
            MirExpr::Bool(b) => Ok(Some(self.builder.ins().iconst(types::I8, i64::from(*b)))),
            MirExpr::Int(v, ty) => {
                let cl_ty = lower_mir_type(ty, self.int_width)?
                    .ok_or_else(|| format!("MIR integer literal cannot have type {ty:?}"))?;
                let raw: i64 = match ty {
                    MirType::U8 => {
                        let n = u8::try_from(*v).map_err(|_| {
                            format!("MIR integer literal `{v}` out of range for type U8 (0..=255)")
                        })?;
                        i64::from(n)
                    }
                    MirType::U32 => {
                        let n = u32::try_from(*v).map_err(|_| {
                            format!(
                                "MIR integer literal `{v}` out of range for type U32 (0..={})",
                                u32::MAX
                            )
                        })?;
                        i64::from(n)
                    }
                    MirType::U64 | MirType::Usize => {
                        let n = u64::try_from(*v).map_err(|_| {
                            format!(
                                "MIR integer literal `{v}` out of range for type {ty:?} (0..={})",
                                u64::MAX
                            )
                        })?;
                        n as i64
                    }
                    _ => i64::try_from(*v).map_err(|_| {
                        format!("MIR integer literal `{v}` out of 64-bit range for type {ty:?}")
                    })?,
                };
                Ok(Some(self.builder.ins().iconst(cl_ty, raw)))
            }
            MirExpr::Float(s) => {
                let f: f64 = s
                    .parse()
                    .map_err(|e| format!("invalid MIR float literal `{s}`: {e}"))?;
                Ok(Some(self.builder.ins().f64const(f)))
            }
            MirExpr::Var(name, _ty) => {
                let info = self.lookup_var(name)?;
                Ok(info.var.map(|v| self.builder.use_var(v)))
            }
            MirExpr::Binary {
                op,
                overflow,
                lhs,
                rhs,
                ty,
            } => self.compile_binary(*op, *overflow, lhs, rhs, ty),
            MirExpr::Unary {
                op,
                overflow,
                operand,
                ty,
            } => self.compile_unary(*op, *overflow, operand, ty),
            MirExpr::Call { callee, args, ty } => self.compile_call(callee, args, ty),
            MirExpr::Block(block) => self.compile_block(block),
            MirExpr::MethodCall { method, .. } => Err(format!(
                "unsupported MIR expression `MethodCall({method})` for Cranelift MIR backend"
            )),
            MirExpr::Index { .. } => {
                Err("unsupported MIR expression `Index` for Cranelift MIR backend".to_string())
            }
            MirExpr::Tuple(_, _) => {
                Err("unsupported MIR expression `Tuple` for Cranelift MIR backend".to_string())
            }
            MirExpr::TupleField { .. } => {
                Err("unsupported MIR expression `TupleField` for Cranelift MIR backend".to_string())
            }
            MirExpr::ArrayLit(_, _) => {
                Err("unsupported MIR expression `ArrayLit` for Cranelift MIR backend".to_string())
            }
            MirExpr::StructLit { name, .. } => Err(format!(
                "unsupported MIR expression `StructLit({name})` for Cranelift MIR backend"
            )),
            MirExpr::Field { field, .. } => Err(format!(
                "unsupported MIR expression `Field({field})` for Cranelift MIR backend"
            )),
            MirExpr::Match { .. } => {
                Err("unsupported MIR expression `Match` for Cranelift MIR backend".to_string())
            }
            MirExpr::Str(_) => {
                Err("unsupported MIR expression `Str` for Cranelift MIR backend".to_string())
            }
        }
    }

    fn compile_short_circuit_bool(
        &mut self,
        op: MirBinOp,
        lhs: &MirExpr,
        rhs: &MirExpr,
    ) -> Result<Option<Value>, String> {
        let lhs_opt = self.compile_expr(lhs)?;
        if self.terminated {
            return Ok(None);
        }
        let lhs_val =
            lhs_opt.ok_or_else(|| "MIR logical operator lhs produced Unit".to_string())?;
        let rhs_bb = self.builder.create_block();
        let short_bb = self.builder.create_block();
        let merge_bb = self.builder.create_block();
        self.builder.append_block_param(merge_bb, types::I8);

        match op {
            MirBinOp::And => {
                // lhs ? eval(rhs) : false
                self.builder
                    .ins()
                    .brif(lhs_val, rhs_bb, &[], short_bb, &[]);
            }
            MirBinOp::Or => {
                // lhs ? true : eval(rhs)
                self.builder
                    .ins()
                    .brif(lhs_val, short_bb, &[], rhs_bb, &[]);
            }
            MirBinOp::Implies => {
                // !lhs || rhs  =>  lhs ? eval(rhs) : true
                self.builder
                    .ins()
                    .brif(lhs_val, rhs_bb, &[], short_bb, &[]);
            }
            _ => unreachable!("non-logical op in compile_short_circuit_bool"),
        }

        self.builder.switch_to_block(short_bb);
        self.builder.seal_block(short_bb);
        let short_const = match op {
            MirBinOp::And => 0,
            MirBinOp::Or | MirBinOp::Implies => 1,
            _ => unreachable!(),
        };
        let short_val = self.builder.ins().iconst(types::I8, short_const);
        let short_arg = cranelift_codegen::ir::BlockArg::Value(short_val);
        self.builder.ins().jump(merge_bb, &[short_arg]);

        self.builder.switch_to_block(rhs_bb);
        self.builder.seal_block(rhs_bb);
        self.terminated = false;
        let rhs_opt = self.compile_expr(rhs)?;
        if !self.terminated {
            let rhs_val =
                rhs_opt.ok_or_else(|| "MIR logical operator rhs produced Unit".to_string())?;
            let rhs_arg = cranelift_codegen::ir::BlockArg::Value(rhs_val);
            self.builder.ins().jump(merge_bb, &[rhs_arg]);
        }

        self.builder.switch_to_block(merge_bb);
        self.builder.seal_block(merge_bb);
        self.terminated = false;
        Ok(Some(self.builder.block_params(merge_bb)[0]))
    }

    fn compile_binary(
        &mut self,
        op: MirBinOp,
        overflow: Option<MirOverflow>,
        lhs: &MirExpr,
        rhs: &MirExpr,
        ty: &MirType,
    ) -> Result<Option<Value>, String> {
        if matches!(op, MirBinOp::And | MirBinOp::Or | MirBinOp::Implies) {
            return self.compile_short_circuit_bool(op, lhs, rhs);
        }

        let lhs_ty = lhs.ty();
        let rhs_ty = rhs.ty();
        let lval_opt = self.compile_expr(lhs)?;
        if self.terminated {
            return Ok(None);
        }
        let lval =
            lval_opt.ok_or_else(|| format!("MIR binary op `{op:?}` lhs produced Unit"))?;
        let rval_opt = self.compile_expr(rhs)?;
        if self.terminated {
            return Ok(None);
        }
        let rval =
            rval_opt.ok_or_else(|| format!("MIR binary op `{op:?}` rhs produced Unit"))?;

        // Strength-reduction ops: bare `ushr_imm` / `band_imm`.
        match op {
            MirBinOp::NatShiftRight(shift) => {
                let cl_ty = lower_mir_type(ty, self.int_width)?
                    .ok_or_else(|| "NatShiftRight result cannot be Unit".to_string())?;
                let l_coerced = coerce_int_width(&mut self.builder, lval, &lhs_ty, ty)?;
                let cl_bits = cl_ty.bits();
                let res = if shift >= cl_bits {
                    self.builder.ins().iconst(cl_ty, 0)
                } else {
                    self.builder.ins().ushr_imm_u(l_coerced, i64::from(shift))
                };
                return Ok(Some(res));
            }
            MirBinOp::NatBitAnd(mask) => {
                let l_coerced = coerce_int_width(&mut self.builder, lval, &lhs_ty, ty)?;
                let res = self.builder.ins().band_imm_u(l_coerced, mask as i64);
                return Ok(Some(res));
            }
            _ => {}
        }

        // Float operations.
        if is_float(&lhs_ty) {
            let val = match op {
                MirBinOp::Add => self.builder.ins().fadd(lval, rval),
                MirBinOp::Sub => self.builder.ins().fsub(lval, rval),
                MirBinOp::Mul => self.builder.ins().fmul(lval, rval),
                MirBinOp::Div => self.builder.ins().fdiv(lval, rval),
                MirBinOp::Eq => self.builder.ins().fcmp(FloatCC::Equal, lval, rval),
                MirBinOp::Ne => self.builder.ins().fcmp(FloatCC::NotEqual, lval, rval),
                MirBinOp::Lt => self.builder.ins().fcmp(FloatCC::LessThan, lval, rval),
                MirBinOp::Le => self.builder.ins().fcmp(FloatCC::LessThanOrEqual, lval, rval),
                MirBinOp::Gt => self.builder.ins().fcmp(FloatCC::GreaterThan, lval, rval),
                MirBinOp::Ge => self.builder.ins().fcmp(FloatCC::GreaterThanOrEqual, lval, rval),
                MirBinOp::Rem
                | MirBinOp::BitAnd
                | MirBinOp::BitOr
                | MirBinOp::BitXor
                | MirBinOp::Shl
                | MirBinOp::Shr
                | MirBinOp::NatShiftRight(_)
                | MirBinOp::NatBitAnd(_)
                | MirBinOp::And
                | MirBinOp::Or
                | MirBinOp::Implies => {
                    return Err(format!("unsupported float MIR binary operator `{op:?}`"));
                }
            };
            return Ok(Some(val));
        }

        // Comparison ops (signed vs unsigned).
        if matches!(
            op,
            MirBinOp::Eq
                | MirBinOp::Ne
                | MirBinOp::Lt
                | MirBinOp::Le
                | MirBinOp::Gt
                | MirBinOp::Ge
        ) {
            let (common_ty, common_cl, unsigned) =
                common_int_type(&lhs_ty, &rhs_ty, self.int_width)?;
            let l_coerced = widen_int_to(&mut self.builder, lval, &lhs_ty, &common_ty, common_cl)?;
            let r_coerced = widen_int_to(&mut self.builder, rval, &rhs_ty, &common_ty, common_cl)?;
            let cc = match (op, unsigned) {
                (MirBinOp::Eq, _) => IntCC::Equal,
                (MirBinOp::Ne, _) => IntCC::NotEqual,
                (MirBinOp::Lt, false) => IntCC::SignedLessThan,
                (MirBinOp::Lt, true) => IntCC::UnsignedLessThan,
                (MirBinOp::Le, false) => IntCC::SignedLessThanOrEqual,
                (MirBinOp::Le, true) => IntCC::UnsignedLessThanOrEqual,
                (MirBinOp::Gt, false) => IntCC::SignedGreaterThan,
                (MirBinOp::Gt, true) => IntCC::UnsignedGreaterThan,
                (MirBinOp::Ge, false) => IntCC::SignedGreaterThanOrEqual,
                (MirBinOp::Ge, true) => IntCC::UnsignedGreaterThanOrEqual,
                _ => unreachable!(),
            };
            return Ok(Some(self.builder.ins().icmp(cc, l_coerced, r_coerced)));
        }

        let cl_ty = lower_mir_type(ty, self.int_width)?
            .ok_or_else(|| format!("MIR binary op `{op:?}` result cannot be Unit"))?;
        let (unsigned, l_coerced, r_coerced) = if matches!(op, MirBinOp::Shl | MirBinOp::Shr) {
            let l_coerced = widen_int_to(&mut self.builder, lval, &lhs_ty, ty, cl_ty)?;
            (is_unsigned_int(ty), l_coerced, rval)
        } else {
            let (common_ty, common_cl, common_unsigned) =
                common_int_type(&lhs_ty, &rhs_ty, self.int_width)?;
            if common_cl.bits() > cl_ty.bits() {
                return Err(format!(
                    "MIR binary op `{op:?}` operands ({lhs_ty:?}, {rhs_ty:?}) require width {} which exceeds result type {ty:?} ({cl_ty})",
                    common_cl.bits()
                ));
            }
            let (target_ty, target_cl, target_unsigned) = if cl_ty.bits() > common_cl.bits() {
                let target_unsigned = is_unsigned_int(ty);
                if target_unsigned != common_unsigned {
                    // Widening an unsigned narrower value into a signed wider type is lossless.
                    if !common_unsigned && target_unsigned {
                        return Err(format!(
                            "cannot widen signed MIR operands ({lhs_ty:?}, {rhs_ty:?}) into unsigned result type {ty:?} without precision loss"
                        ));
                    }
                }
                (ty.clone(), cl_ty, target_unsigned)
            } else if is_unsigned_int(ty) != common_unsigned {
                return Err(format!(
                    "cannot mix signed/unsigned MIR binary op `{op:?}` operands ({lhs_ty:?}, {rhs_ty:?}) with result type {ty:?} without precision loss"
                ));
            } else {
                (common_ty, common_cl, common_unsigned)
            };
            let l_coerced = widen_int_to(&mut self.builder, lval, &lhs_ty, &target_ty, target_cl)?;
            let r_coerced = widen_int_to(&mut self.builder, rval, &rhs_ty, &target_ty, target_cl)?;
            (target_unsigned, l_coerced, r_coerced)
        };

        let needs_trap = !matches!(
            overflow,
            Some(MirOverflow::ProvenNoOverflow | MirOverflow::IntervalElided)
        );

        let val = match op {
            MirBinOp::Add => {
                if !needs_trap {
                    self.builder.ins().iadd(l_coerced, r_coerced)
                } else if unsigned {
                    let (res, ovf) = self.builder.ins().uadd_overflow(l_coerced, r_coerced);
                    self.emit_trap_if(ovf, TrapKind::Overflow)?;
                    res
                } else {
                    let (res, ovf) = self.builder.ins().sadd_overflow(l_coerced, r_coerced);
                    self.emit_trap_if(ovf, TrapKind::Overflow)?;
                    res
                }
            }
            MirBinOp::Sub => {
                if !needs_trap {
                    self.builder.ins().isub(l_coerced, r_coerced)
                } else if unsigned {
                    let (res, ovf) = self.builder.ins().usub_overflow(l_coerced, r_coerced);
                    self.emit_trap_if(ovf, TrapKind::Overflow)?;
                    res
                } else {
                    let (res, ovf) = self.builder.ins().ssub_overflow(l_coerced, r_coerced);
                    self.emit_trap_if(ovf, TrapKind::Overflow)?;
                    res
                }
            }
            MirBinOp::Mul => {
                if !needs_trap {
                    self.builder.ins().imul(l_coerced, r_coerced)
                } else if unsigned {
                    let (res, ovf) = if cl_ty == types::I8 || cl_ty == types::I32 {
                        let lw = self.builder.ins().uextend(types::I64, l_coerced);
                        let rw = self.builder.ins().uextend(types::I64, r_coerced);
                        let prod = self.builder.ins().imul(lw, rw);
                        let max_val = if cl_ty == types::I8 {
                            i64::from(u8::MAX)
                        } else {
                            i64::from(u32::MAX)
                        };
                        let ovf = self.builder.ins().icmp_imm_u(IntCC::UnsignedGreaterThan, prod, max_val);
                        (self.builder.ins().ireduce(cl_ty, prod), ovf)
                    } else {
                        self.builder.ins().umul_overflow(l_coerced, r_coerced)
                    };
                    self.emit_trap_if(ovf, TrapKind::Overflow)?;
                    res
                } else {
                    let (res, ovf) = self.builder.ins().smul_overflow(l_coerced, r_coerced);
                    self.emit_trap_if(ovf, TrapKind::Overflow)?;
                    res
                }
            }
            MirBinOp::Div | MirBinOp::Rem => {
                let zero = self.builder.ins().iconst(cl_ty, 0);
                let is_zero = self.builder.ins().icmp(IntCC::Equal, r_coerced, zero);
                self.emit_trap_if(is_zero, TrapKind::DivZero)?;

                if unsigned {
                    if op == MirBinOp::Div {
                        self.builder.ins().udiv(l_coerced, r_coerced)
                    } else {
                        self.builder.ins().urem(l_coerced, r_coerced)
                    }
                } else {
                    let min_val = self.builder.ins().iconst(cl_ty, signed_min_i64(cl_ty));
                    let neg_one = self.builder.ins().iconst(cl_ty, -1);
                    let is_min = self.builder.ins().icmp(IntCC::Equal, l_coerced, min_val);
                    let is_neg_one = self.builder.ins().icmp(IntCC::Equal, r_coerced, neg_one);
                    let is_div_ovf = self.builder.ins().band(is_min, is_neg_one);
                    self.emit_trap_if(is_div_ovf, TrapKind::DivOverflow)?;

                    if op == MirBinOp::Div {
                        self.builder.ins().sdiv(l_coerced, r_coerced)
                    } else {
                        self.builder.ins().srem(l_coerced, r_coerced)
                    }
                }
            }
            MirBinOp::BitAnd => self.builder.ins().band(l_coerced, r_coerced),
            MirBinOp::BitOr => self.builder.ins().bor(l_coerced, r_coerced),
            MirBinOp::BitXor => self.builder.ins().bxor(l_coerced, r_coerced),
            MirBinOp::Shl => self.builder.ins().ishl(l_coerced, r_coerced),
            MirBinOp::Shr => {
                if unsigned || matches!(ty, MirType::Nat) {
                    self.builder.ins().ushr(l_coerced, r_coerced)
                } else {
                    self.builder.ins().sshr(l_coerced, r_coerced)
                }
            }
            MirBinOp::NatShiftRight(_)
            | MirBinOp::NatBitAnd(_)
            | MirBinOp::Eq
            | MirBinOp::Ne
            | MirBinOp::Lt
            | MirBinOp::Le
            | MirBinOp::Gt
            | MirBinOp::Ge
            | MirBinOp::And
            | MirBinOp::Or
            | MirBinOp::Implies => unreachable!("handled above"),
        };

        Ok(Some(val))
    }

    fn compile_unary(
        &mut self,
        op: MirUnOp,
        overflow: Option<MirOverflow>,
        operand: &MirExpr,
        ty: &MirType,
    ) -> Result<Option<Value>, String> {
        let val_opt = self.compile_expr(operand)?;
        if self.terminated {
            return Ok(None);
        }
        let val = val_opt
            .ok_or_else(|| format!("MIR unary op `{op:?}` operand produced Unit"))?;
        match op {
            MirUnOp::Not => {
                if matches!(ty, MirType::Bool) {
                    Ok(Some(self.builder.ins().bxor_imm_u(val, 1)))
                } else {
                    Ok(Some(self.builder.ins().bnot(val)))
                }
            }
            MirUnOp::Neg => {
                if is_float(ty) {
                    Ok(Some(self.builder.ins().fneg(val)))
                } else if is_signed_int(ty) {
                    let cl_ty = lower_mir_type(ty, self.int_width)?
                        .ok_or_else(|| "MIR unary Neg cannot have Unit type".to_string())?;
                    let needs_trap = !matches!(
                        overflow,
                        Some(MirOverflow::ProvenNoOverflow | MirOverflow::IntervalElided)
                    );
                    if needs_trap {
                        let min_val = self.builder.ins().iconst(cl_ty, signed_min_i64(cl_ty));
                        let is_min = self.builder.ins().icmp(IntCC::Equal, val, min_val);
                        self.emit_trap_if(is_min, TrapKind::Overflow)?;
                    }
                    Ok(Some(self.builder.ins().ineg(val)))
                } else {
                    Err(format!("unsupported MIR unary Neg on type {ty:?}"))
                }
            }
        }
    }

    fn compile_call(
        &mut self,
        callee: &str,
        args: &[MirExpr],
        ret_ty: &MirType,
    ) -> Result<Option<Value>, String> {
        let sig_info = self
            .fn_sigs
            .get(callee)
            .ok_or_else(|| format!("MIR Cranelift backend: unknown callee `{callee}`"))?;
        if args.len() != sig_info.param_tys.len() {
            return Err(format!(
                "MIR call arity mismatch for `{callee}`: expected {}, got {}",
                sig_info.param_tys.len(),
                args.len()
            ));
        }

        let mut call_args = Vec::with_capacity(args.len());
        for (arg, expected_ty) in args.iter().zip(&sig_info.param_tys) {
            let val = self.compile_expr(arg)?;
            if self.terminated {
                return Ok(None);
            }
            if lower_mir_type(expected_ty, self.int_width)?.is_some() {
                let raw = val.ok_or_else(|| {
                    format!("MIR call `{callee}` argument expected {expected_ty:?}, got Unit")
                })?;
                let coerced = coerce_int_width(
                    &mut self.builder,
                    raw,
                    &arg.ty(),
                    expected_ty,
                )?;
                call_args.push(coerced);
            }
        }

        let func_ref = self
            .module
            .declare_func_in_func(sig_info.func_id, self.builder.func);
        let inst = self.builder.ins().call(func_ref, &call_args);
        let results = self.builder.inst_results(inst);
        if lower_mir_type(ret_ty, self.int_width)?.is_some() {
            let raw = results
                .first()
                .copied()
                .ok_or_else(|| format!("MIR call `{callee}` returned no value for {ret_ty:?}"))?;
            Ok(Some(raw))
        } else {
            Ok(None)
        }
    }
}

#[derive(Clone, Copy)]
enum TrapKind {
    Overflow,
    DivZero,
    DivOverflow,
}

fn common_int_type(
    lhs_ty: &MirType,
    rhs_ty: &MirType,
    int_width: IntWidth,
) -> Result<(MirType, Type, bool), String> {
    let lhs_cl = lower_mir_type(lhs_ty, int_width)?
        .ok_or_else(|| format!("MIR integer op lhs cannot be Unit ({lhs_ty:?})"))?;
    let rhs_cl = lower_mir_type(rhs_ty, int_width)?
        .ok_or_else(|| format!("MIR integer op rhs cannot be Unit ({rhs_ty:?})"))?;
    if !lhs_cl.is_int() || !rhs_cl.is_int() {
        return Err(format!(
            "expected integer MIR operands, got {lhs_ty:?} ({lhs_cl}) and {rhs_ty:?} ({rhs_cl})"
        ));
    }
    let lhs_unsigned = is_unsigned_int(lhs_ty);
    let rhs_unsigned = is_unsigned_int(rhs_ty);
    let lhs_bits = lhs_cl.bits();
    let rhs_bits = rhs_cl.bits();

    if lhs_unsigned == rhs_unsigned {
        if lhs_bits >= rhs_bits {
            Ok((lhs_ty.clone(), lhs_cl, lhs_unsigned))
        } else {
            Ok((rhs_ty.clone(), rhs_cl, rhs_unsigned))
        }
    } else if matches!(lhs_ty, MirType::Bool) || matches!(rhs_ty, MirType::Bool) {
        Err(format!(
            "cannot mix Bool with integer MIR operand ({lhs_ty:?} and {rhs_ty:?})"
        ))
    } else if lhs_unsigned && lhs_bits < rhs_bits {
        // Unsigned narrower value fits losslessly inside wider signed type.
        Ok((rhs_ty.clone(), rhs_cl, false))
    } else if rhs_unsigned && rhs_bits < lhs_bits {
        Ok((lhs_ty.clone(), lhs_cl, false))
    } else {
        Err(format!(
            "cannot widen mixed signed/unsigned MIR operands ({lhs_ty:?} and {rhs_ty:?}) without precision loss"
        ))
    }
}

fn widen_int_to(
    builder: &mut FunctionBuilder<'_>,
    val: Value,
    from: &MirType,
    to: &MirType,
    to_ty: Type,
) -> Result<Value, String> {
    let from_ty = builder.func.dfg.value_type(val);
    if from_ty == to_ty {
        return Ok(val);
    }
    if from_ty.is_int() && to_ty.is_int() {
        if from_ty.bits() < to_ty.bits() {
            if is_unsigned_int(from) {
                Ok(builder.ins().uextend(to_ty, val))
            } else {
                Ok(builder.ins().sextend(to_ty, val))
            }
        } else {
            Err(format!(
                "refusing to truncate MIR value from {from:?} ({from_ty}) to narrower {to:?} ({to_ty})"
            ))
        }
    } else {
        Err(format!(
            "cannot widen MIR value from {from:?} ({from_ty}) to {to:?} ({to_ty})"
        ))
    }
}

fn coerce_int_width(
    builder: &mut FunctionBuilder<'_>,
    val: Value,
    from: &MirType,
    to: &MirType,
) -> Result<Value, String> {
    let from_ty = builder.func.dfg.value_type(val);
    let to_ty = lower_mir_type(to, IntWidth::I64)?;
    let Some(to_ty) = to_ty else {
        return Ok(val);
    };
    if from_ty == to_ty {
        return Ok(val);
    }
    if from_ty.is_int() && to_ty.is_int() {
        if from_ty.bits() < to_ty.bits() {
            if is_unsigned_int(from) {
                Ok(builder.ins().uextend(to_ty, val))
            } else {
                Ok(builder.ins().sextend(to_ty, val))
            }
        } else {
            Ok(builder.ins().ireduce(to_ty, val))
        }
    } else {
        Err(format!(
            "cannot coerce MIR value from {from:?} ({from_ty}) to {to:?} ({to_ty})"
        ))
    }
}

fn c_type_for_mir(ty: &MirType) -> Result<&'static str, String> {
    match ty {
        MirType::Unit => Ok("void"),
        MirType::Bool | MirType::U8 => Ok("uint8_t"),
        MirType::U32 => Ok("uint32_t"),
        MirType::U64 | MirType::Usize => Ok("uint64_t"),
        MirType::Int(IntWidth::I64) | MirType::I64 | MirType::Nat => Ok("int64_t"),
        MirType::Float => Ok("double"),
        other => Err(format!(
            "unsupported MIR type `{other:?}` in C driver wrapper"
        )),
    }
}

fn link_mir_with_driver(
    obj: &MirCraneliftObject,
    driver_c: &str,
    out_bin: &Path,
) -> Result<PathBuf, String> {
    if let Some(parent) = out_bin.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed creating output dir `{}`: {e}", parent.display()))?;
    }

    let pid = std::process::id();
    let seq = MIR_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_dir = std::env::temp_dir();
    let tmp_o = tmp_dir.join(format!("qme_mir_{pid}_{seq}.o"));
    let tmp_shim_c = tmp_dir.join(format!("qme_mir_shim_{pid}_{seq}.c"));

    fs::write(&tmp_o, &obj.object_bytes)
        .map_err(|e| format!("failed writing temp object `{}`: {e}", tmp_o.display()))?;
    let combined_c = format!("{MIR_TRAP_SHIM_C}\n{driver_c}\n");
    fs::write(&tmp_shim_c, combined_c)
        .map_err(|e| format!("failed writing temp shim `{}`: {e}", tmp_shim_c.display()))?;

    let mut cmd = Command::new("cc");
    if Path::new("/usr/bin/ld.gold").is_file() {
        cmd.arg("-fuse-ld=gold");
    }
    let out = cmd
        .arg(&tmp_o)
        .arg(&tmp_shim_c)
        .arg("-o")
        .arg(out_bin)
        .output();

    let _ = fs::remove_file(&tmp_o);
    let _ = fs::remove_file(&tmp_shim_c);

    let out = out.map_err(|e| format!("failed spawning `cc`: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "cc link failed (exit {:?}):\nstdout:\n{}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }

    Ok(out_bin.to_path_buf())
}

/// Compiles a [`MirModule`] to a standalone native binary invoking `opts.entry_fn` (or `main`).
pub fn compile_mir_binary(
    mir: &MirModule,
    out_bin: &Path,
    opts: &MirCraneliftOptions,
) -> Result<PathBuf, String> {
    let obj = compile_mir_to_object(mir, opts)?;
    let entry_name = obj
        .entry_fn
        .as_deref()
        .ok_or_else(|| "no entry function selected for MIR binary".to_string())?;
    let entry_fn = mir
        .functions
        .iter()
        .find(|f| f.name == entry_name)
        .ok_or_else(|| format!("entry function `{entry_name}` not found in MIR module"))?;
    if !entry_fn.params.is_empty() {
        return Err(format!(
            "MIR binary entry function `{entry_name}` must take 0 parameters (got {})",
            entry_fn.params.len()
        ));
    }
    let sym = mir_symbol_name(entry_name);
    let c_ret = c_type_for_mir(&entry_fn.ret_ty)?;
    let driver_c = match &entry_fn.ret_ty {
        MirType::Unit => format!(
            "extern void {sym}(void);\nint main(void) {{ {sym}(); return 0; }}\n"
        ),
        MirType::Bool => format!(
            "extern {c_ret} {sym}(void);\nint main(void) {{ printf(\"%s\\n\", {sym}() ? \"true\" : \"false\"); return 0; }}\n"
        ),
        MirType::U8 | MirType::U32 | MirType::U64 | MirType::Usize => format!(
            "extern {c_ret} {sym}(void);\nint main(void) {{ printf(\"%llu\\n\", (unsigned long long){sym}()); return 0; }}\n"
        ),
        MirType::Int(IntWidth::I64) | MirType::I64 | MirType::Nat => format!(
            "extern {c_ret} {sym}(void);\nint main(void) {{ printf(\"%lld\\n\", (long long){sym}()); return 0; }}\n"
        ),
        MirType::Float => format!(
            "extern {c_ret} {sym}(void);\nint main(void) {{ printf(\"%.17g\\n\", {sym}()); return 0; }}\n"
        ),
        other => {
            return Err(format!(
                "unsupported MIR entry return type `{other:?}` in compile_mir_binary"
            ));
        }
    };
    link_mir_with_driver(&obj, &driver_c, out_bin)
}

/// Compiles `mir` to a native binary, executes `fn_name(args...)`, and returns exit status,
/// captured stdout/stderr, and the parsed `i64` return value when exit code is `0`.
pub fn run_mir_fn_i64(
    mir: &MirModule,
    fn_name: &str,
    args: &[i64],
) -> Result<MirRunResult, String> {
    let target = mir
        .functions
        .iter()
        .find(|f| f.name == fn_name)
        .ok_or_else(|| format!("function `{fn_name}` not found in MIR module"))?;
    if target.params.len() != args.len() {
        return Err(format!(
            "MIR run arity mismatch for `{fn_name}`: expected {}, got {}",
            target.params.len(),
            args.len()
        ));
    }

    let opts = MirCraneliftOptions {
        opt_level: "speed".to_string(),
        entry_fn: Some(fn_name.to_string()),
    };
    let obj = compile_mir_to_object(mir, &opts)?;
    let sym = mir_symbol_name(fn_name);
    let c_ret = c_type_for_mir(&target.ret_ty)?;

    let mut c_params = Vec::with_capacity(target.params.len());
    let mut c_args = Vec::with_capacity(args.len());
    for (p, &a) in target.params.iter().zip(args) {
        let cp = c_type_for_mir(&p.ty)?;
        if cp == "void" {
            continue;
        }
        c_params.push(cp);
        if a == i64::MIN {
            c_args.push(format!("({cp})(-9223372036854775807LL - 1LL)"));
        } else {
            c_args.push(format!("({cp}){a}LL"));
        }
    }

    let param_list = if c_params.is_empty() {
        "void".to_string()
    } else {
        c_params.join(", ")
    };
    let arg_list = c_args.join(", ");

    let driver_c = match &target.ret_ty {
        MirType::Unit => format!(
            "extern void {sym}({param_list});\nint main(void) {{ {sym}({arg_list}); return 0; }}\n"
        ),
        MirType::Bool | MirType::U8 | MirType::U32 => format!(
            "extern {c_ret} {sym}({param_list});\nint main(void) {{ printf(\"%lld\\n\", (long long){sym}({arg_list})); return 0; }}\n"
        ),
        MirType::U64 | MirType::Usize => format!(
            "extern {c_ret} {sym}({param_list});\nint main(void) {{ printf(\"%llu\\n\", (unsigned long long){sym}({arg_list})); return 0; }}\n"
        ),
        MirType::Int(IntWidth::I64) | MirType::I64 | MirType::Nat => format!(
            "extern {c_ret} {sym}({param_list});\nint main(void) {{ printf(\"%lld\\n\", (long long){sym}({arg_list})); return 0; }}\n"
        ),
        other => {
            return Err(format!(
                "run_mir_fn_i64 unsupported return type `{other:?}` for `{fn_name}`"
            ));
        }
    };

    let pid = std::process::id();
    let seq = MIR_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let bin_path = std::env::temp_dir().join(format!("qme_mir_run_{pid}_{seq}"));
    link_mir_with_driver(&obj, &driver_c, &bin_path)?;

    let output = Command::new(&bin_path).output();
    let _ = fs::remove_file(&bin_path);
    let output = output.map_err(|e| format!("failed executing MIR binary: {e}"))?;

    let exit_code = {
        #[cfg(unix)]
        {
            use std::os::unix::process::ExitStatusExt;
            output
                .status
                .code()
                .or_else(|| output.status.signal().map(|sig| 128 + sig))
                .unwrap_or(-1)
        }
        #[cfg(not(unix))]
        {
            output.status.code().unwrap_or(-1)
        }
    };
    let stdout = String::from_utf8_lossy(&output.stdout).to_string();
    let stderr = String::from_utf8_lossy(&output.stderr).to_string();
    let value_i64 = if exit_code == 0 {
        stdout.trim().parse::<i64>().ok()
    } else {
        None
    };

    Ok(MirRunResult {
        exit_code,
        stdout,
        stderr,
        value_i64,
    })
}
