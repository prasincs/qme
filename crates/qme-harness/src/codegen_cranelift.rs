//! Direct Native x86-64 Machine-Code Backend via `cranelift-object` (`#![forbid(unsafe_code)]`).
//!
//! Pipeline (ZERO `rustc` invocation):
//! `parse_program` -> fail-closed `check_program` -> `fold_comptime_program`
//! -> `erase_fn_grade0` -> Cranelift IR (`FunctionBuilder`)
//! -> ELF `.o` object bytes (`ObjectModule`) -> `cc` link into standalone native executable.
//!
//! Key guarantees:
//! - `#![forbid(unsafe_code)]`: zero `unsafe` blocks anywhere in this backend.
//! - **0 B Grade-0 overhead**: `obs { ... }`, `proof { ... }`, `spec`, `zoom`, and grade-0
//!   bindings are erased prior to Cranelift IR lowering, emitting zero Cranelift instructions
//!   and byte-for-byte identical `.o` object files (identical size & SHA-256).
//! - **Memory & Arithmetic Safety**: inline unsigned single-branch array bounds checks
//!   (`0 <= idx < len`) and integer div/rem-by-zero checks trap cleanly with exit 101
//!   (zero SIGSEGV/SIGFPE/UB).
//! - **Zero-Leak Scope Reclamation**: frame- and loop-scoped allocation marks reclaim all
//!   non-escaping heap arrays on loop iteration exit and function return (`0 B` leaked).
//! - **Native Hardware Lowering**: IEEE-754 `f64` (`sqrt_f64` -> `sqrtsd`, `abs_f64` -> `fabs`),
//!   multi-value register / `sret` tuple returns, unsigned `U8`/`U32`/`U64`/`Usize` ops,
//!   value-producing tail `if`/`else`, abort-only `defer`, and `break`/`continue`.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{
    AbiParam, Block as ClBlock, BlockArg, Function, InstBuilder, MemFlagsData, Signature,
    StackSlotData, StackSlotKind, TrapCode, Type, Value, types,
};
use cranelift_codegen::isa::CallConv;
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Variable};
use cranelift_module::{FuncId, Linkage, Module};
use cranelift_object::{ObjectBuilder, ObjectModule};
pub use qme_core::codegen_rust::IntWidth;
use qme_core::lang::ast::{
    BinOp, Block, EnumDecl, Expr, FnDecl, Item, MatchArm, Pattern, Program, Stmt, StructDecl,
    TypeExpr, TypeKind, UnOp,
};
use qme_core::lang::checker::{check_program, no_overflow_key};
use qme_core::lang::comptime::fold_comptime_program;
use qme_core::lang::eval::erase_fn_grade0;
use qme_core::lang::parser::parse_program;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;
use target_lexicon::Triple;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Tiny C runtime shim linked once into a content-addressed `.o` cache file.
/// Provides non-variadic allocation, scope-tracked zero-leak reclamation, clean bounds/div-zero
/// panic helpers, and stdout formatting for standalone native binaries so linking a Cranelift `.o`
/// only invokes `ld` via `cc` (zero C recompilation per build).
const RUNTIME_SHIM_C: &str = r#"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    int64_t len;
    int64_t elem_size;
} QmeArrayHeader;

static QmeArrayHeader** g_allocs = NULL;
static size_t g_alloc_count = 0;
static size_t g_alloc_cap = 0;
static int64_t g_live_allocs = 0;
static int64_t g_live_bytes = 0;
static int64_t g_peak_live_bytes = 0;

static void qme_rt_track_push(QmeArrayHeader* hdr) {
    if (g_alloc_count == g_alloc_cap) {
        size_t next_cap = g_alloc_cap == 0 ? 64 : g_alloc_cap * 2;
        QmeArrayHeader** next = (QmeArrayHeader**)realloc(g_allocs, next_cap * sizeof(QmeArrayHeader*));
        if (!next) abort();
        g_allocs = next;
        g_alloc_cap = next_cap;
    }
    g_allocs[g_alloc_count++] = hdr;
    g_live_allocs += 1;
    g_live_bytes += (int64_t)sizeof(QmeArrayHeader) + hdr->len * hdr->elem_size;
    if (g_live_bytes > g_peak_live_bytes) {
        g_peak_live_bytes = g_live_bytes;
    }
}

void qme_rt_array_free(void* ptr) {
    if (!ptr) return;
    QmeArrayHeader* hdr = (QmeArrayHeader*)ptr;
    g_live_allocs -= 1;
    g_live_bytes -= (int64_t)sizeof(QmeArrayHeader) + hdr->len * hdr->elem_size;
    free(hdr);
}

int64_t qme_rt_scope_mark(void) {
    return (int64_t)g_alloc_count;
}

void qme_rt_scope_release(int64_t mark) {
    size_t m = (size_t)mark;
    while (g_alloc_count > m) {
        QmeArrayHeader* hdr = g_allocs[--g_alloc_count];
        qme_rt_array_free(hdr);
    }
}

void qme_rt_scope_release_keep1(int64_t mark, void* keep) {
    size_t m = (size_t)mark;
    size_t write_idx = m;
    for (size_t i = m; i < g_alloc_count; ++i) {
        QmeArrayHeader* hdr = g_allocs[i];
        if ((void*)hdr == keep) {
            g_allocs[write_idx++] = hdr;
        } else {
            qme_rt_array_free(hdr);
        }
    }
    g_alloc_count = write_idx;
}

void qme_rt_scope_release_keep_many(int64_t mark, void* const* keeps, int64_t n_keeps) {
    size_t m = (size_t)mark;
    size_t write_idx = m;
    for (size_t i = m; i < g_alloc_count; ++i) {
        QmeArrayHeader* hdr = g_allocs[i];
        int kept = 0;
        for (int64_t k = 0; k < n_keeps; ++k) {
            if ((void*)hdr == keeps[k]) {
                kept = 1;
                break;
            }
        }
        if (kept) {
            g_allocs[write_idx++] = hdr;
        } else {
            qme_rt_array_free(hdr);
        }
    }
    g_alloc_count = write_idx;
}

void qme_rt_finish_main(int8_t entry_returns_array) {
    const char* check = getenv("QME_CHECK_LEAKS");
    if (!entry_returns_array && check && check[0] == '1') {
        if (g_live_allocs != 0 || g_live_bytes != 0) {
            fprintf(stderr, "qme runtime leak check failed: live_allocs=%lld live_bytes=%lld peak_bytes=%lld\n",
                    (long long)g_live_allocs, (long long)g_live_bytes, (long long)g_peak_live_bytes);
            exit(102);
        }
    }
    qme_rt_scope_release(0);
    if (g_allocs) {
        free(g_allocs);
        g_allocs = NULL;
        g_alloc_cap = 0;
    }
    if (check && check[0] == '1') {
        if (g_live_allocs != 0 || g_live_bytes != 0) {
            fprintf(stderr, "qme runtime leak check failed after cleanup: live_allocs=%lld live_bytes=%lld\n",
                    (long long)g_live_allocs, (long long)g_live_bytes);
            exit(102);
        }
    }
    const char* report = getenv("QME_REPORT_MEM");
    if (report && report[0] == '1') {
        fprintf(stderr, "QME_MEM live_allocs=%lld live_bytes=%lld peak_bytes=%lld\n",
                (long long)g_live_allocs, (long long)g_live_bytes, (long long)g_peak_live_bytes);
    }
}

void qme_rt_bounds_panic(int64_t idx, int64_t len) {
    fprintf(stderr, "qme runtime error: array index %lld out of bounds (len %lld)\n",
            (long long)idx, (long long)len);
    exit(101);
}

void qme_rt_div_zero_panic(void) {
    fprintf(stderr, "qme runtime error: integer division or remainder by zero\n");
    exit(101);
}

void qme_rt_int_overflow_panic(void) {
    fprintf(stderr, "qme runtime error: integer overflow\n");
    exit(101);
}

void qme_rt_div_overflow_panic(void) {
    fprintf(stderr, "qme runtime error: signed integer division or remainder overflow (MIN / -1)\n");
    exit(101);
}

int8_t qme_rt_smul_i128_ovf(
    uint64_t a_lo,
    int64_t a_hi,
    uint64_t b_lo,
    int64_t b_hi,
    uint64_t* out_lo,
    int64_t* out_hi
) {
    __int128 a = (__int128)(((unsigned __int128)(uint64_t)a_hi << 64) | (unsigned __int128)a_lo);
    __int128 b = (__int128)(((unsigned __int128)(uint64_t)b_hi << 64) | (unsigned __int128)b_lo);
    __int128 res;
    int8_t ovf = __builtin_mul_overflow(a, b, &res) ? 1 : 0;
    unsigned __int128 ur = (unsigned __int128)res;
    *out_lo = (uint64_t)ur;
    *out_hi = (int64_t)(ur >> 64);
    return ovf;
}

void qme_rt_sdiv_i128(
    uint64_t a_lo,
    int64_t a_hi,
    uint64_t b_lo,
    int64_t b_hi,
    uint64_t* out_lo,
    int64_t* out_hi
) {
    __int128 a = (__int128)(((unsigned __int128)(uint64_t)a_hi << 64) | (unsigned __int128)a_lo);
    __int128 b = (__int128)(((unsigned __int128)(uint64_t)b_hi << 64) | (unsigned __int128)b_lo);
    unsigned __int128 ur = (unsigned __int128)(a / b);
    *out_lo = (uint64_t)ur;
    *out_hi = (int64_t)(ur >> 64);
}

void qme_rt_srem_i128(
    uint64_t a_lo,
    int64_t a_hi,
    uint64_t b_lo,
    int64_t b_hi,
    uint64_t* out_lo,
    int64_t* out_hi
) {
    __int128 a = (__int128)(((unsigned __int128)(uint64_t)a_hi << 64) | (unsigned __int128)a_lo);
    __int128 b = (__int128)(((unsigned __int128)(uint64_t)b_hi << 64) | (unsigned __int128)b_lo);
    unsigned __int128 ur = (unsigned __int128)(a % b);
    *out_lo = (uint64_t)ur;
    *out_hi = (int64_t)(ur >> 64);
}

void* qme_rt_array_alloc(int64_t len, int64_t elem_size) {
    if (len < 0) {
        fprintf(stderr, "qme runtime error: negative array length %lld\n", (long long)len);
        exit(101);
    }
    if (elem_size <= 0) {
        fprintf(stderr, "qme runtime error: invalid array element size %lld\n", (long long)elem_size);
        exit(101);
    }
    uint64_t ulen = (uint64_t)len;
    uint64_t uesz = (uint64_t)elem_size;
    if (ulen > (SIZE_MAX - sizeof(QmeArrayHeader)) / uesz) {
        fprintf(stderr, "qme runtime error: array allocation size overflow (len=%lld, elem_size=%lld)\n",
                (long long)len, (long long)elem_size);
        exit(101);
    }
    size_t total = sizeof(QmeArrayHeader) + (size_t)(ulen * uesz);
    QmeArrayHeader* hdr = (QmeArrayHeader*)calloc(1, total);
    if (!hdr) {
        fprintf(stderr, "qme runtime error: array allocation failed (out of memory, bytes=%zu)\n", total);
        exit(101);
    }
    hdr->len = len;
    hdr->elem_size = elem_size;
    qme_rt_track_push(hdr);
    return (void*)hdr;
}

void* qme_rt_array_fill_i64(int64_t len, int64_t val) {
    QmeArrayHeader* hdr = (QmeArrayHeader*)qme_rt_array_alloc(len, 8);
    int64_t* data = (int64_t*)(hdr + 1);
    for (int64_t i = 0; i < len; ++i) {
        data[i] = val;
    }
    return (void*)hdr;
}

void* qme_rt_array_fill_i128(int64_t len, uint64_t lo, int64_t hi) {
    QmeArrayHeader* hdr = (QmeArrayHeader*)qme_rt_array_alloc(len, 16);
    unsigned __int128 val = ((unsigned __int128)(uint64_t)hi << 64) | (unsigned __int128)lo;
    unsigned __int128* data = (unsigned __int128*)(hdr + 1);
    for (int64_t i = 0; i < len; ++i) {
        data[i] = val;
    }
    return (void*)hdr;
}

void* qme_rt_array_fill_f64(int64_t len, double val) {
    QmeArrayHeader* hdr = (QmeArrayHeader*)qme_rt_array_alloc(len, 8);
    double* data = (double*)(hdr + 1);
    for (int64_t i = 0; i < len; ++i) {
        data[i] = val;
    }
    return (void*)hdr;
}

void* qme_rt_array_fill_i32(int64_t len, int32_t val) {
    QmeArrayHeader* hdr = (QmeArrayHeader*)qme_rt_array_alloc(len, 4);
    int32_t* data = (int32_t*)(hdr + 1);
    for (int64_t i = 0; i < len; ++i) {
        data[i] = val;
    }
    return (void*)hdr;
}

void* qme_rt_array_fill_i8(int64_t len, int8_t val) {
    QmeArrayHeader* hdr = (QmeArrayHeader*)qme_rt_array_alloc(len, 1);
    int8_t* data = (int8_t*)(hdr + 1);
    if (len > 0) {
        memset(data, (unsigned char)val, (size_t)len);
    }
    return (void*)hdr;
}

void* qme_rt_array_clone(void* src_ptr) {
    QmeArrayHeader* src = (QmeArrayHeader*)src_ptr;
    if (src->len < 0 || src->elem_size <= 0
        || (uint64_t)src->len > (SIZE_MAX - sizeof(QmeArrayHeader)) / (uint64_t)src->elem_size) {
        fprintf(stderr, "qme runtime error: array clone size overflow\n");
        exit(101);
    }
    size_t total = sizeof(QmeArrayHeader) + (size_t)((uint64_t)src->len * (uint64_t)src->elem_size);
    QmeArrayHeader* dst = (QmeArrayHeader*)malloc(total);
    if (!dst) {
        fprintf(stderr, "qme runtime error: array clone failed (out of memory)\n");
        exit(101);
    }
    memcpy(dst, src, total);
    qme_rt_track_push(dst);
    return (void*)dst;
}

void qme_rt_print_i64(int64_t v) {
    printf("%lld", (long long)v);
}

void qme_rt_print_i128(uint64_t lo, int64_t hi) {
    unsigned __int128 raw = ((unsigned __int128)(uint64_t)hi << 64) | (unsigned __int128)lo;
    int neg = hi < 0;
    unsigned __int128 mag = neg ? (0 - raw) : raw;
    char buf[64];
    int pos = (int)sizeof(buf) - 1;
    buf[pos] = '\0';
    if (mag == 0) {
        buf[--pos] = '0';
    } else {
        while (mag > 0) {
            buf[--pos] = (char)('0' + (int)(mag % 10));
            mag /= 10;
        }
    }
    if (neg) {
        buf[--pos] = '-';
    }
    fputs(&buf[pos], stdout);
}

void qme_rt_print_u64(uint64_t v) {
    printf("%llu", (unsigned long long)v);
}

void qme_rt_print_f64(double v) {
    char buf[64];
    snprintf(buf, sizeof(buf), "%.17g", v);
    fputs(buf, stdout);
    if (!strchr(buf, '.') && !strchr(buf, 'e') && !strchr(buf, 'E')
        && !strchr(buf, 'n') && !strchr(buf, 'i')) {
        fputs(".0", stdout);
    }
}

void qme_rt_print_bool(int8_t v) {
    fputs(v ? "true" : "false", stdout);
}

void qme_rt_print_unit(void) {
    fputs("()", stdout);
}

void qme_rt_print_lparen(void) {
    putchar('(');
}

void qme_rt_print_rparen(void) {
    putchar(')');
}

void qme_rt_print_comma(void) {
    fputs(", ", stdout);
}

void qme_rt_print_nl(void) {
    putchar('\n');
}
"#;

/// Configuration options for the Cranelift direct native codegen backend.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CraneliftOptions {
    /// Entry function name to wrap in `main` when `emit_main` is true.
    /// If `None`, auto-selects first zero-arg `demo_*`, then `main`, then first zero-arg fn.
    pub entry: Option<String>,
    /// Fold `comptime fn` calls before Cranelift IR lowering.
    pub fold_comptime: bool,
    /// Emit an exported `main` wrapper calling the entry function and printing its return value.
    pub emit_main: bool,
    /// Cranelift optimization level (`"none"`, `"speed"`, or `"speed_and_size"`).
    pub opt_level: String,
    /// Trap (exit 101) on integer `+`/`-`/`*`/unary `-` overflow instead of wrapping.
    /// Default `true`: only trapping keeps `qme-smt`-discharged facts true in compiled code.
    pub overflow_trap: bool,
    /// Machine integer width for Core-QME `Int` and `Nat` values (`I64` default, or `I128`).
    pub int_width: IntWidth,
}

impl Default for CraneliftOptions {
    fn default() -> Self {
        Self {
            entry: None,
            fold_comptime: true,
            emit_main: true,
            opt_level: "speed".to_string(),
            overflow_trap: true,
            int_width: IntWidth::I64,
        }
    }
}

/// Validates a Cranelift `--opt-level` CLI value.
pub fn validate_opt_level(level: &str) -> Result<&str, String> {
    match level {
        "none" | "speed" | "speed_and_size" => Ok(level),
        other => Err(format!(
            "unsupported `--opt-level` value `{other}` (expected `none`, `speed`, or `speed_and_size`)"
        )),
    }
}

/// Output artifact produced by lowering `.qme` source directly to an ELF `.o` object file.
#[derive(Debug, Clone)]
pub struct CraneliftObjectArtifact {
    pub object_bytes: Vec<u8>,
    pub sha256_hex: String,
    pub erased_obs_stmts: usize,
    pub folded_comptime_calls: usize,
    pub compiled_functions: Vec<String>,
    pub entry_fn: Option<String>,
    pub compile_ms: f64,
}

/// Output artifact produced by compiling `.qme` source via Cranelift and linking with `cc`.
#[derive(Debug, Clone)]
pub struct CraneliftBinaryArtifact {
    pub binary_path: PathBuf,
    pub object_bytes_len: usize,
    pub object_sha256_hex: String,
    pub erased_obs_stmts: usize,
    pub folded_comptime_calls: usize,
    pub entry_fn: String,
    pub compile_o_ms: f64,
    pub link_ms: f64,
    pub total_ms: f64,
}

/// Execution result of compiling and running a `.qme` file with the Cranelift backend.
#[derive(Debug, Clone)]
pub struct CraneliftRunResult {
    pub stdout: String,
    pub stderr: String,
    pub exit_code: i32,
    pub signal: Option<i32>,
    pub entry_fn: String,
    pub compile_o_ms: f64,
    pub link_ms: f64,
    pub run_ms: f64,
}

/// Compiles `.qme` source directly into native ELF `.o` object bytes using `cranelift-object`.
pub fn compile_to_object(
    source: &str,
    opts: &CraneliftOptions,
) -> Result<CraneliftObjectArtifact, String> {
    let t0 = Instant::now();
    let _ = validate_opt_level(&opts.opt_level)?;

    // 1. Parse + fail-closed static check.
    let program = parse_program(source)
        .map_err(|e| format!("parse error at {}: {}", e.span, e.message))?;
    let report = check_program(&program);
    if !report.is_ok() {
        let diag_lines: Vec<String> = report.diagnostics.iter().map(ToString::to_string).collect();
        return Err(format!(
            "static check failed ({} diagnostic(s)):\n{}",
            diag_lines.len(),
            diag_lines.join("\n")
        ));
    }

    // 2. Count Grade-0 / Obs_0 / Prop_0 constructs before erasure.
    let erased_obs_stmts = count_grade0_in_program(&program);

    // 3. Optional `comptime` folding BEFORE erasing `proof { decreases ...; }`.
    let (folded_program, folded_comptime_calls) = if opts.fold_comptime {
        let fold_report = fold_comptime_program(&program);
        if !fold_report.is_ok() {
            let diag_lines: Vec<String> = fold_report
                .diagnostics
                .iter()
                .map(ToString::to_string)
                .collect();
            return Err(format!(
                "comptime folding failed ({} diagnostic(s)):\n{}",
                diag_lines.len(),
                diag_lines.join("\n")
            ));
        }
        (fold_report.program, fold_report.folded_calls.len())
    } else {
        (program, 0)
    };

    // 4. Erase all Grade-0 constructs (`obs`, `proof`, grade-0 bindings) and drop non-Exec items.
    let mut fns: Vec<FnDecl> = Vec::new();
    for item in &folded_program.items {
        match item {
            Item::Fn(func) => {
                if !func.ret_ty.is_view() {
                    fns.push(erase_fn_grade0(func));
                }
            }
            Item::Spec(_)
            | Item::Zoom(_)
            | Item::ZoomChain(_)
            | Item::Effect(_)
            | Item::ExternFn(_)
            | Item::Struct(_)
            | Item::Enum(_) => {}
            #[allow(unreachable_patterns)]
            _ => {}
        }
    }

    // 5. Select entry function if `emit_main` is requested.
    let entry_fn_name = if opts.emit_main {
        let entry = select_entry_fn_from_slice(&fns, opts.entry.as_deref())?;
        Some(entry.name.clone())
    } else {
        None
    };

    // 6. Initialize Cranelift target ISA & ObjectModule.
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
    let ptr_ty = isa.pointer_type();

    let obj_builder = ObjectBuilder::new(
        isa,
        "qme_cranelift_module",
        cranelift_module::default_libcall_names(),
    )
    .map_err(|e| format!("ObjectBuilder::new failed: {e}"))?;
    let mut module = ObjectModule::new(obj_builder);

    // 7. Declare runtime helper imports lazily via RuntimeImports.
    let mut runtime = RuntimeImports::new(call_conv, ptr_ty);

    // 8. Pre-declare all `.qme` functions with their Cranelift signatures.
    let int_width = opts.int_width;
    let decls = TypeDecls::from_program(&folded_program);
    let mut fn_sigs: BTreeMap<String, FnSigInfo> = BTreeMap::new();
    for f in &fns {
        let mut param_tys = Vec::with_capacity(f.params.len());
        for p in &f.params {
            param_tys.push(decls.resolve(&p.ty)?);
        }
        let ret_ty = decls.resolve(&f.ret_ty)?;
        let mut ret_flat = Vec::new();
        ret_ty.flatten_ir_types(ptr_ty, int_width, &mut ret_flat);
        let uses_sret = ret_uses_sret(&ret_flat);

        let mut sig = Signature::new(call_conv);
        if uses_sret {
            sig.params.push(AbiParam::new(ptr_ty));
        }
        for pt in &param_tys {
            let mut flat = Vec::new();
            pt.flatten_ir_types(ptr_ty, int_width, &mut flat);
            let mut abi_flat = Vec::new();
            flatten_abi_types(&flat, &mut abi_flat);
            for t in abi_flat {
                sig.params.push(AbiParam::new(t));
            }
        }
        if !uses_sret {
            let mut abi_ret = Vec::new();
            flatten_abi_types(&ret_flat, &mut abi_ret);
            for t in abi_ret {
                sig.returns.push(AbiParam::new(t));
            }
        }

        let symbol = format!("qme_fn_{}", f.name);
        let linkage = if opts.emit_main {
            Linkage::Local
        } else {
            Linkage::Export
        };
        let func_id = module
            .declare_function(&symbol, linkage, &sig)
            .map_err(|e| format!("declare_function `{}` failed: {e}", f.name))?;

        fn_sigs.insert(
            f.name.clone(),
            FnSigInfo {
                func_id,
                param_tys,
                ret_ty,
                uses_sret,
            },
        );
    }

    // 8b. Compute which functions may allocate or return freshly-allocated Arrays so
    // non-allocating leaf functions emit ZERO scope-mark overhead.
    let allocating_fns = compute_allocating_fns(&fns, &fn_sigs);

    // 9. Compile every `.qme` function body into Cranelift IR and define it in the ObjectModule.
    let mut ctx = module.make_context();
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut compiled_functions = Vec::with_capacity(fns.len());

    for f in &fns {
        let sig_info = fn_sigs
            .get(&f.name)
            .ok_or_else(|| format!("missing declared signature for `{}`", f.name))?;
        let mut sig = Signature::new(call_conv);
        if sig_info.uses_sret {
            sig.params.push(AbiParam::new(ptr_ty));
        }
        for pt in &sig_info.param_tys {
            let mut flat = Vec::new();
            pt.flatten_ir_types(ptr_ty, int_width, &mut flat);
            let mut abi_flat = Vec::new();
            flatten_abi_types(&flat, &mut abi_flat);
            for t in abi_flat {
                sig.params.push(AbiParam::new(t));
            }
        }
        if !sig_info.uses_sret {
            let mut ret_flat = Vec::new();
            sig_info
                .ret_ty
                .flatten_ir_types(ptr_ty, int_width, &mut ret_flat);
            let mut abi_ret = Vec::new();
            flatten_abi_types(&ret_flat, &mut abi_ret);
            for t in abi_ret {
                sig.returns.push(AbiParam::new(t));
            }
        }

        ctx.func = Function::with_name_signature(
            cranelift_codegen::ir::UserFuncName::user(0, sig_info.func_id.as_u32()),
            sig,
        );

        let needs_scope_mark = allocating_fns.contains(&f.name);
        {
            let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);
            let mut lowerer = FnLowerer {
                builder: &mut builder,
                module: &mut module,
                runtime: &mut runtime,
                fn_sigs: &fn_sigs,
                decls: &decls,
                allocating_fns: &allocating_fns,
                ptr_ty,
                int_width,
                ret_ty: sig_info.ret_ty.clone(),
                sret_ptr: None,
                fn_scope_mark: None,
                scopes: Vec::new(),
                loop_stack: Vec::new(),
                terminated: false,
                overflow_trap: opts.overflow_trap,
                proven_no_overflow: &report.proven_no_overflow,
            };
            lowerer.lower_fn(f, &sig_info.param_tys, sig_info.uses_sret, needs_scope_mark)?;
            builder.seal_all_blocks();
            builder.finalize(module.isa().frontend_config());
        }

        module
            .define_function(sig_info.func_id, &mut ctx)
            .map_err(|e| format!("cranelift define_function `{}` failed: {e:?}", f.name))?;
        module.clear_context(&mut ctx);
        compiled_functions.push(f.name.clone());
    }

    // 10. If `emit_main`, emit exported C-ABI `main() -> i32` calling the entry function & printing its result.
    if let Some(ref entry_name) = entry_fn_name {
        emit_main_wrapper(
            &mut module,
            &mut ctx,
            &mut fb_ctx,
            &mut runtime,
            &fn_sigs,
            call_conv,
            ptr_ty,
            int_width,
            entry_name,
        )?;
    }

    // 11. Emit ELF `.o` bytes and compute deterministic SHA-256.
    let product = module.finish();
    let object_bytes = product
        .emit()
        .map_err(|e| format!("cranelift object emit failed: {e}"))?;
    let sha256_hex = sha256_hex(&object_bytes);
    let compile_ms = t0.elapsed().as_secs_f64() * 1000.0;

    Ok(CraneliftObjectArtifact {
        object_bytes,
        sha256_hex,
        erased_obs_stmts,
        folded_comptime_calls,
        compiled_functions,
        entry_fn: entry_fn_name,
        compile_ms,
    })
}

/// Ensures the tiny C runtime shim `.o` is compiled once and cached in the temp directory.
/// Uses atomic write-and-rename so parallel test invocations never race.
pub fn ensure_runtime_shim_object() -> Result<PathBuf, String> {
    let hash = &sha256_hex(RUNTIME_SHIM_C.as_bytes())[..16];
    let cache_obj = std::env::temp_dir().join(format!("qme_cranelift_rt_{hash}.o"));
    if cache_obj.is_file() {
        return Ok(cache_obj);
    }

    let pid = std::process::id();
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_c = std::env::temp_dir().join(format!("qme_cranelift_rt_{hash}_{pid}_{seq}.c"));
    let tmp_o = std::env::temp_dir().join(format!("qme_cranelift_rt_{hash}_{pid}_{seq}.o"));

    fs::write(&tmp_c, RUNTIME_SHIM_C)
        .map_err(|e| format!("failed writing runtime shim `{}`: {e}", tmp_c.display()))?;

    let out = Command::new("cc")
        .arg("-O2")
        .arg("-fPIC")
        .arg("-c")
        .arg(&tmp_c)
        .arg("-o")
        .arg(&tmp_o)
        .output();
    let _ = fs::remove_file(&tmp_c);

    let out = out.map_err(|e| format!("failed spawning `cc` for runtime shim: {e}"))?;
    if !out.status.success() {
        let _ = fs::remove_file(&tmp_o);
        return Err(format!(
            "cc runtime shim failed (exit {:?}):\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        ));
    }

    // Atomic rename into shared cache path; if another process beat us, remove our temp copy.
    if fs::rename(&tmp_o, &cache_obj).is_err() {
        let _ = fs::remove_file(&tmp_o);
    }
    if cache_obj.is_file() {
        Ok(cache_obj)
    } else {
        Err(format!(
            "runtime shim cache `{}` missing after compile",
            cache_obj.display()
        ))
    }
}

/// Compiles `.qme` source via `cranelift-object` and links a standalone native executable with `cc`
/// (ZERO `rustc` invocation).
pub fn compile_to_native_binary(
    source: &str,
    opts: &CraneliftOptions,
    out_bin: &Path,
) -> Result<CraneliftBinaryArtifact, String> {
    let rt_obj = ensure_runtime_shim_object()?;
    let t_total = Instant::now();

    let mut obj_opts = opts.clone();
    obj_opts.emit_main = true;
    let obj = compile_to_object(source, &obj_opts)?;
    let entry_fn = obj
        .entry_fn
        .clone()
        .ok_or_else(|| "no entry function selected for native binary".to_string())?;

    if let Some(parent) = out_bin.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed creating output dir `{}`: {e}", parent.display()))?;
    }

    let pid = std::process::id();
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_o = std::env::temp_dir().join(format!("qme_cl_{pid}_{seq}.o"));
    fs::write(&tmp_o, &obj.object_bytes)
        .map_err(|e| format!("failed writing temp object `{}`: {e}", tmp_o.display()))?;

    let t_link = Instant::now();
    let mut link_cmd = Command::new("cc");
    if Path::new("/usr/bin/ld.gold").is_file() {
        link_cmd.arg("-fuse-ld=gold");
    }
    let link_out = link_cmd
        .arg(&tmp_o)
        .arg(&rt_obj)
        .arg("-o")
        .arg(out_bin)
        .output();
    let _ = fs::remove_file(&tmp_o);
    let link_ms = t_link.elapsed().as_secs_f64() * 1000.0;

    let link_out = link_out.map_err(|e| format!("failed spawning `cc` linker: {e}"))?;
    if !link_out.status.success() {
        return Err(format!(
            "cc link failed (exit {:?}):\nstdout:\n{}\nstderr:\n{}",
            link_out.status.code(),
            String::from_utf8_lossy(&link_out.stdout),
            String::from_utf8_lossy(&link_out.stderr)
        ));
    }

    let total_ms = t_total.elapsed().as_secs_f64() * 1000.0;
    Ok(CraneliftBinaryArtifact {
        binary_path: out_bin.to_path_buf(),
        object_bytes_len: obj.object_bytes.len(),
        object_sha256_hex: obj.sha256_hex,
        erased_obs_stmts: obj.erased_obs_stmts,
        folded_comptime_calls: obj.folded_comptime_calls,
        entry_fn,
        compile_o_ms: obj.compile_ms,
        link_ms,
        total_ms,
    })
}

/// Compiles `.qme` source with Cranelift to a temporary executable, runs it, and cleans up.
pub fn compile_and_run_cranelift(
    source: &str,
    entry: Option<&str>,
) -> Result<CraneliftRunResult, String> {
    let opts = CraneliftOptions {
        entry: entry.map(ToString::to_string),
        ..CraneliftOptions::default()
    };
    compile_and_run_cranelift_with_opts(source, &opts, &[])
}

/// Compiles `.qme` source with explicit [`CraneliftOptions`] and optional environment variables,
/// runs the resulting native executable, and reports exact exit code and Unix signal (never masking signals).
pub fn compile_and_run_cranelift_with_opts(
    source: &str,
    opts: &CraneliftOptions,
    envs: &[(&str, &str)],
) -> Result<CraneliftRunResult, String> {
    let pid = std::process::id();
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_bin = std::env::temp_dir().join(format!("qme_cl_run_{pid}_{seq}"));

    let bin = compile_to_native_binary(source, opts, &tmp_bin)?;

    let t_run = Instant::now();
    let mut cmd = Command::new(&tmp_bin);
    for &(k, v) in envs {
        cmd.env(k, v);
    }
    let output = cmd.output();
    let run_ms = t_run.elapsed().as_secs_f64() * 1000.0;
    let _ = fs::remove_file(&tmp_bin);

    let output = output.map_err(|e| format!("failed executing compiled binary: {e}"))?;
    let signal = extract_unix_signal(&output.status);
    let exit_code = match (output.status.code(), signal) {
        (Some(code), _) => code,
        (None, Some(sig)) => 128 + sig,
        (None, None) => 1,
    };

    Ok(CraneliftRunResult {
        stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
        exit_code,
        signal,
        entry_fn: bin.entry_fn,
        compile_o_ms: bin.compile_o_ms,
        link_ms: bin.link_ms,
        run_ms,
    })
}

#[cfg(unix)]
fn extract_unix_signal(status: &std::process::ExitStatus) -> Option<i32> {
    use std::os::unix::process::ExitStatusExt;
    status.signal()
}

#[cfg(not(unix))]
fn extract_unix_signal(_status: &std::process::ExitStatus) -> Option<i32> {
    None
}

// ============================================================================
// Internal Types, Signatures, & Runtime Imports
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum ClType {
    Unit,
    Bool,
    U8,
    U32,
    U64,
    Int,
    Float,
    Array(Box<ClType>),
    Tuple(Vec<ClType>),
    /// A `struct` or `enum`. Its value is the flat sequence `layout`, exactly like a tuple:
    /// a struct's fields in declaration order; an enum's tag (`U64`, the variant's index)
    /// followed by the fields of every variant. Only the active variant's fields are
    /// meaningful; the rest hold defaults (zero, or a null array pointer never dereferenced).
    Nominal {
        name: String,
        shape: Shape,
        layout: Vec<ClType>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Shape {
    /// Field names, parallel to the layout.
    Struct(Vec<String>),
    Enum(Vec<EnumArm>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct EnumArm {
    name: String,
    /// Index in the layout of this variant's first field.
    first: usize,
    arity: usize,
}

/// The program's `struct` and `enum` declarations, used to resolve source types.
struct TypeDecls {
    structs: BTreeMap<String, StructDecl>,
    enums: BTreeMap<String, EnumDecl>,
}

impl TypeDecls {
    fn from_program(program: &Program) -> Self {
        let mut decls = Self { structs: BTreeMap::new(), enums: BTreeMap::new() };
        for item in &program.items {
            match item {
                Item::Struct(s) => drop(decls.structs.insert(s.name.clone(), s.clone())),
                Item::Enum(e) => drop(decls.enums.insert(e.name.clone(), e.clone())),
                _ => {}
            }
        }
        decls
    }

    fn resolve(&self, ty: &TypeExpr) -> Result<ClType, String> {
        self.resolve_in(ty, &BTreeMap::new(), &mut Vec::new())
    }

    /// `params` binds the type parameters of the declaration being expanded; `open` lists the
    /// declarations currently being expanded, to reject recursive types (they need boxing).
    fn resolve_in(
        &self,
        ty: &TypeExpr,
        params: &BTreeMap<String, ClType>,
        open: &mut Vec<String>,
    ) -> Result<ClType, String> {
        match &ty.kind {
            TypeKind::Unit => Ok(ClType::Unit),
            TypeKind::Bool => Ok(ClType::Bool),
            TypeKind::U8 => Ok(ClType::U8),
            TypeKind::U32 => Ok(ClType::U32),
            TypeKind::U64 | TypeKind::Usize => Ok(ClType::U64),
            TypeKind::Int | TypeKind::I64 | TypeKind::Nat => Ok(ClType::Int),
            TypeKind::Float => Ok(ClType::Float),
            TypeKind::Refined { base, .. } => self.resolve_in(base, params, open),
            TypeKind::Tuple(elems) => Ok(ClType::Tuple(
                elems
                    .iter()
                    .map(|e| self.resolve_in(e, params, open))
                    .collect::<Result<_, _>>()?,
            )),
            TypeKind::Named { name, type_args, .. } if name == "Array" => {
                let elem = match type_args.first() {
                    Some(t) => self.resolve_in(t, params, open)?,
                    None => ClType::Int,
                };
                // An element is stored inline, field by field. One that itself holds an array
                // would hide that array from the scope-release bookkeeping.
                if matches!(elem, ClType::Tuple(_) | ClType::Nominal { .. }) && elem.contains_array() {
                    return Err(format!(
                        "arrays whose elements contain arrays (`{elem:?}`) are not supported by \
                         the Cranelift backend"
                    ));
                }
                Ok(ClType::Array(Box::new(elem)))
            }
            TypeKind::Named { name, type_args, .. } => {
                if type_args.is_empty()
                    && let Some(bound) = params.get(name)
                {
                    return Ok(bound.clone());
                }
                let args = type_args
                    .iter()
                    .map(|t| self.resolve_in(t, params, open))
                    .collect::<Result<Vec<_>, _>>()?;
                self.nominal(name, &args, open)
            }
            other => Err(format!("unsupported type `{other:?}` in Cranelift backend")),
        }
    }

    /// The struct or enum `name` instantiated with `args`.
    fn nominal(&self, name: &str, args: &[ClType], open: &mut Vec<String>) -> Result<ClType, String> {
        let type_params = match (self.structs.get(name), self.enums.get(name)) {
            (Some(s), _) => &s.type_params,
            (None, Some(e)) => &e.type_params,
            (None, None) => {
                return Err(format!("unsupported type `{name}` in Cranelift backend"));
            }
        };
        if type_params.len() != args.len() {
            return Err(format!(
                "cannot infer the type arguments of generic `{name}` here in the Cranelift \
                 backend; annotate the binding or parameter"
            ));
        }
        if open.iter().any(|n| n == name) {
            return Err(format!(
                "recursive type `{name}` is not supported by the Cranelift backend (needs boxing)"
            ));
        }
        let bound: BTreeMap<String, ClType> =
            type_params.iter().cloned().zip(args.iter().cloned()).collect();
        open.push(name.to_string());
        let built = (|| {
            if let Some(decl) = self.structs.get(name) {
                let layout = decl
                    .fields
                    .iter()
                    .map(|f| self.resolve_in(&f.ty, &bound, open))
                    .collect::<Result<Vec<_>, _>>()?;
                let names = decl.fields.iter().map(|f| f.name.clone()).collect();
                return Ok((Shape::Struct(names), layout));
            }
            let decl = &self.enums[name];
            let mut layout = vec![ClType::U64];
            let mut arms = Vec::with_capacity(decl.variants.len());
            for v in &decl.variants {
                arms.push(EnumArm { name: v.name.clone(), first: layout.len(), arity: v.fields.len() });
                for f in &v.fields {
                    layout.push(self.resolve_in(f, &bound, open)?);
                }
            }
            Ok::<_, String>((Shape::Enum(arms), layout))
        })();
        open.pop();
        let (shape, layout) = built?;
        Ok(ClType::Nominal { name: name.to_string(), shape, layout })
    }
}

impl ClType {
    fn is_int_like(&self) -> bool {
        matches!(self, Self::Int | Self::U8 | Self::U32 | Self::U64)
    }

    fn is_unsigned(&self) -> bool {
        matches!(self, Self::U8 | Self::U32 | Self::U64)
    }

    fn contains_array(&self) -> bool {
        match self {
            Self::Array(_) => true,
            Self::Tuple(elems) | Self::Nominal { layout: elems, .. } => {
                elems.iter().any(Self::contains_array)
            }
            _ => false,
        }
    }

    fn ir_scalar_type(&self, ptr_ty: Type, int_width: IntWidth) -> Result<Type, String> {
        match self {
            Self::Bool | Self::U8 => Ok(types::I8),
            Self::U32 => Ok(types::I32),
            Self::Int => Ok(int_ir_type(int_width)),
            Self::U64 => Ok(types::I64),
            Self::Float => Ok(types::F64),
            Self::Array(_) => Ok(ptr_ty),
            Self::Unit | Self::Tuple(_) | Self::Nominal { .. } => {
                Err(format!("type `{self:?}` is not a single Cranelift scalar"))
            }
        }
    }

    fn flatten_ir_types(&self, ptr_ty: Type, int_width: IntWidth, out: &mut Vec<Type>) {
        match self {
            Self::Unit => {}
            Self::Bool | Self::U8 => out.push(types::I8),
            Self::U32 => out.push(types::I32),
            Self::Int => out.push(int_ir_type(int_width)),
            Self::U64 => out.push(types::I64),
            Self::Float => out.push(types::F64),
            Self::Array(_) => out.push(ptr_ty),
            Self::Tuple(elems) | Self::Nominal { layout: elems, .. } => {
                for e in elems {
                    e.flatten_ir_types(ptr_ty, int_width, out);
                }
            }
        }
    }

    fn elem_size_bytes(&self, int_width: IntWidth) -> i64 {
        match self {
            Self::Unit | Self::Bool | Self::U8 => 1,
            Self::U32 => 4,
            Self::Int => match int_width {
                IntWidth::I64 => 8,
                IntWidth::I128 => 16,
            },
            Self::U64 | Self::Float | Self::Array(_) => 8,
            Self::Tuple(_) | Self::Nominal { .. } => self.inline_layout(int_width).1.max(1),
        }
    }

    /// Byte offset of every scalar of this type when stored inline in an array element, in
    /// flattening order, and the element's size. Each scalar is aligned to its own size.
    fn inline_layout(&self, int_width: IntWidth) -> (Vec<i32>, i64) {
        fn walk(ty: &ClType, int_width: IntWidth, at: &mut i64, align: &mut i64, out: &mut Vec<i32>) {
            match ty {
                ClType::Unit => {}
                ClType::Tuple(elems) | ClType::Nominal { layout: elems, .. } => {
                    for e in elems {
                        walk(e, int_width, at, align, out);
                    }
                }
                scalar => {
                    let size = scalar.elem_size_bytes(int_width);
                    *at = (*at + size - 1) / size * size;
                    out.push(*at as i32);
                    *at += size;
                    *align = (*align).max(size);
                }
            }
        }
        let (mut at, mut align, mut offsets) = (0, 1, Vec::new());
        walk(self, int_width, &mut at, &mut align, &mut offsets);
        (offsets, (at + align - 1) / align * align)
    }
}

fn int_ir_type(int_width: IntWidth) -> Type {
    match int_width {
        IntWidth::I64 => types::I64,
        IntWidth::I128 => types::I128,
    }
}

fn emit_i128_const(builder: &mut FunctionBuilder<'_>, val: i128) -> Value {
    let lo = builder.ins().iconst(types::I64, val as u64 as i64);
    let hi = builder.ins().iconst(types::I64, (val >> 64) as u64 as i64);
    builder.ins().iconcat(lo, hi)
}

fn emit_int_const(builder: &mut FunctionBuilder<'_>, ir_ty: Type, val: i128) -> Value {
    if ir_ty == types::I128 {
        emit_i128_const(builder, val)
    } else {
        builder.ins().iconst(ir_ty, val as i64)
    }
}

fn ret_uses_sret(ret_flat: &[Type]) -> bool {
    let words: usize = ret_flat.iter().map(|t| if t.bits() > 64 { 2 } else { 1 }).sum();
    words > 2
}

/// Computes aligned byte offsets and total stack-slot size for flattened scalar values.
/// For `<= 64`-bit scalars this matches the legacy 8-byte stride exactly; `I128` gets 16-byte
/// size and alignment.
fn layout_flat_types(flat: &[Type]) -> (Vec<i32>, u32) {
    let mut offsets = Vec::with_capacity(flat.len());
    let mut cursor: u32 = 0;
    let mut max_align: u32 = 8;
    for &ty in flat {
        let size = ty.bytes().max(8);
        let align = if size >= 16 { 16 } else { 8 };
        if align > max_align {
            max_align = align;
        }
        cursor = cursor.next_multiple_of(align);
        offsets.push(cursor as i32);
        cursor += size;
    }
    let total = cursor.next_multiple_of(max_align).max(8);
    (offsets, total)
}

/// Splits `types::I128` into two `types::I64` ABI words so Cranelift x86-64 never requires LLVM
/// ABI extensions for function arguments or non-sret return values.
fn flatten_abi_types(flat: &[Type], out: &mut Vec<Type>) {
    for &ty in flat {
        if ty == types::I128 {
            out.push(types::I64);
            out.push(types::I64);
        } else {
            out.push(ty);
        }
    }
}

fn split_abi_values(builder: &mut FunctionBuilder<'_>, flat_vals: &[Value]) -> Vec<Value> {
    let mut out = Vec::with_capacity(flat_vals.len());
    for &v in flat_vals {
        if builder.func.dfg.value_type(v) == types::I128 {
            let (lo, hi) = builder.ins().isplit(v);
            out.push(lo);
            out.push(hi);
        } else {
            out.push(v);
        }
    }
    out
}

fn join_abi_values(
    builder: &mut FunctionBuilder<'_>,
    flat_tys: &[Type],
    abi_vals: &[Value],
) -> Result<Vec<Value>, String> {
    let mut out = Vec::with_capacity(flat_tys.len());
    let mut cursor = 0usize;
    for &ty in flat_tys {
        if ty == types::I128 {
            let lo = *abi_vals
                .get(cursor)
                .ok_or_else(|| "missing low I64 ABI word for I128".to_string())?;
            let hi = *abi_vals
                .get(cursor + 1)
                .ok_or_else(|| "missing high I64 ABI word for I128".to_string())?;
            cursor += 2;
            out.push(builder.ins().iconcat(lo, hi));
        } else {
            let v = *abi_vals
                .get(cursor)
                .ok_or_else(|| "missing flattened ABI value".to_string())?;
            cursor += 1;
            out.push(v);
        }
    }
    Ok(out)
}

fn sadd_overflow_i128(builder: &mut FunctionBuilder<'_>, a: Value, b: Value) -> (Value, Value) {
    let sum = builder.ins().iadd(a, b);
    let t1 = builder.ins().bxor(a, sum);
    let t2 = builder.ins().bxor(b, sum);
    let both = builder.ins().band(t1, t2);
    let zero = emit_i128_const(builder, 0);
    let ovf = builder.ins().icmp(IntCC::SignedLessThan, both, zero);
    (sum, ovf)
}

fn ssub_overflow_i128(builder: &mut FunctionBuilder<'_>, a: Value, b: Value) -> (Value, Value) {
    let diff = builder.ins().isub(a, b);
    let t1 = builder.ins().bxor(a, b);
    let t2 = builder.ins().bxor(a, diff);
    let both = builder.ins().band(t1, t2);
    let zero = emit_i128_const(builder, 0);
    let ovf = builder.ins().icmp(IntCC::SignedLessThan, both, zero);
    (diff, ovf)
}

#[derive(Debug, Clone)]
enum ClVal {
    Unit,
    Scalar(Value),
    Tuple(Vec<ClVal>),
}

impl ClVal {
    fn as_scalar(&self) -> Result<Value, String> {
        match self {
            Self::Scalar(v) => Ok(*v),
            other => Err(format!("expected scalar Cranelift value, got {other:?}")),
        }
    }

    fn flatten_values(&self, out: &mut Vec<Value>) {
        match self {
            Self::Unit => {}
            Self::Scalar(v) => out.push(*v),
            Self::Tuple(elems) => {
                for e in elems {
                    e.flatten_values(out);
                }
            }
        }
    }

    fn collect_array_ptrs(&self, ty: &ClType, out: &mut Vec<Value>) {
        match (ty, self) {
            (ClType::Array(_), Self::Scalar(v)) => out.push(*v),
            (ClType::Tuple(ts) | ClType::Nominal { layout: ts, .. }, Self::Tuple(vs)) => {
                for (t, v) in ts.iter().zip(vs.iter()) {
                    v.collect_array_ptrs(t, out);
                }
            }
            _ => {}
        }
    }

    fn unflatten(ty: &ClType, flat: &[Value], cursor: &mut usize) -> Result<Self, String> {
        match ty {
            ClType::Unit => Ok(Self::Unit),
            ClType::Bool
            | ClType::U8
            | ClType::U32
            | ClType::U64
            | ClType::Int
            | ClType::Float
            | ClType::Array(_) => {
                let v = *flat
                    .get(*cursor)
                    .ok_or_else(|| "missing flattened Cranelift value".to_string())?;
                *cursor += 1;
                Ok(Self::Scalar(v))
            }
            ClType::Tuple(elems) | ClType::Nominal { layout: elems, .. } => {
                let mut out = Vec::with_capacity(elems.len());
                for e in elems {
                    out.push(Self::unflatten(e, flat, cursor)?);
                }
                Ok(Self::Tuple(out))
            }
        }
    }
}

#[derive(Debug, Clone)]
enum VarSlot {
    Unit,
    Scalar(Variable),
    Tuple(Vec<VarSlot>),
}

#[derive(Debug, Clone)]
struct FnSigInfo {
    func_id: FuncId,
    param_tys: Vec<ClType>,
    ret_ty: ClType,
    uses_sret: bool,
}

#[derive(Debug, Clone)]
struct LoopFrame {
    continue_blk: ClBlock,
    break_blk: ClBlock,
    scope_mark: Option<Value>,
    outer_array_slots: Vec<(ClType, VarSlot)>,
}

struct RuntimeImports {
    call_conv: CallConv,
    ptr_ty: Type,
    cache: BTreeMap<&'static str, FuncId>,
}

impl RuntimeImports {
    fn new(call_conv: CallConv, ptr_ty: Type) -> Self {
        Self {
            call_conv,
            ptr_ty,
            cache: BTreeMap::new(),
        }
    }

    fn get_or_declare(
        &mut self,
        module: &mut ObjectModule,
        name: &'static str,
        params: &[Type],
        returns: &[Type],
    ) -> Result<FuncId, String> {
        if let Some(&id) = self.cache.get(name) {
            return Ok(id);
        }
        let mut sig = Signature::new(self.call_conv);
        for &p in params {
            sig.params.push(AbiParam::new(p));
        }
        for &r in returns {
            sig.returns.push(AbiParam::new(r));
        }
        let id = module
            .declare_function(name, Linkage::Import, &sig)
            .map_err(|e| format!("declare runtime import `{name}` failed: {e}"))?;
        self.cache.insert(name, id);
        Ok(id)
    }

    fn scope_mark(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(module, "qme_rt_scope_mark", &[], &[types::I64])
    }

    fn scope_release(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(module, "qme_rt_scope_release", &[types::I64], &[])
    }

    fn scope_release_keep1(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(
            module,
            "qme_rt_scope_release_keep1",
            &[types::I64, self.ptr_ty],
            &[],
        )
    }

    fn scope_release_keep_many(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(
            module,
            "qme_rt_scope_release_keep_many",
            &[types::I64, self.ptr_ty, types::I64],
            &[],
        )
    }

    fn finish_main(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(module, "qme_rt_finish_main", &[types::I8], &[])
    }

    fn bounds_panic(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(
            module,
            "qme_rt_bounds_panic",
            &[types::I64, types::I64],
            &[],
        )
    }

    fn div_zero_panic(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(module, "qme_rt_div_zero_panic", &[], &[])
    }

    fn int_overflow_panic(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(module, "qme_rt_int_overflow_panic", &[], &[])
    }

    fn div_overflow_panic(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(module, "qme_rt_div_overflow_panic", &[], &[])
    }

    fn smul_i128_ovf(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(
            module,
            "qme_rt_smul_i128_ovf",
            &[
                types::I64,
                types::I64,
                types::I64,
                types::I64,
                self.ptr_ty,
                self.ptr_ty,
            ],
            &[types::I8],
        )
    }

    fn sdiv_i128(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(
            module,
            "qme_rt_sdiv_i128",
            &[
                types::I64,
                types::I64,
                types::I64,
                types::I64,
                self.ptr_ty,
                self.ptr_ty,
            ],
            &[],
        )
    }

    fn srem_i128(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(
            module,
            "qme_rt_srem_i128",
            &[
                types::I64,
                types::I64,
                types::I64,
                types::I64,
                self.ptr_ty,
                self.ptr_ty,
            ],
            &[],
        )
    }

    fn array_alloc(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(
            module,
            "qme_rt_array_alloc",
            &[types::I64, types::I64],
            &[self.ptr_ty],
        )
    }

    fn array_fill_i64(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(
            module,
            "qme_rt_array_fill_i64",
            &[types::I64, types::I64],
            &[self.ptr_ty],
        )
    }

    fn array_fill_i128(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(
            module,
            "qme_rt_array_fill_i128",
            &[types::I64, types::I64, types::I64],
            &[self.ptr_ty],
        )
    }

    fn array_fill_f64(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(
            module,
            "qme_rt_array_fill_f64",
            &[types::I64, types::F64],
            &[self.ptr_ty],
        )
    }

    fn array_fill_i32(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(
            module,
            "qme_rt_array_fill_i32",
            &[types::I64, types::I32],
            &[self.ptr_ty],
        )
    }

    fn array_fill_i8(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(
            module,
            "qme_rt_array_fill_i8",
            &[types::I64, types::I8],
            &[self.ptr_ty],
        )
    }

    fn array_clone(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(module, "qme_rt_array_clone", &[self.ptr_ty], &[self.ptr_ty])
    }

    fn print_i64(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(module, "qme_rt_print_i64", &[types::I64], &[])
    }

    fn print_i128(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(
            module,
            "qme_rt_print_i128",
            &[types::I64, types::I64],
            &[],
        )
    }

    fn print_u64(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(module, "qme_rt_print_u64", &[types::I64], &[])
    }

    fn print_f64(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(module, "qme_rt_print_f64", &[types::F64], &[])
    }

    fn print_bool(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(module, "qme_rt_print_bool", &[types::I8], &[])
    }

    fn print_unit(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(module, "qme_rt_print_unit", &[], &[])
    }

    fn print_lparen(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(module, "qme_rt_print_lparen", &[], &[])
    }

    fn print_rparen(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(module, "qme_rt_print_rparen", &[], &[])
    }

    fn print_comma(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(module, "qme_rt_print_comma", &[], &[])
    }

    fn print_nl(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(module, "qme_rt_print_nl", &[], &[])
    }
}

// ============================================================================
// Allocation Analysis (Zero Scope-Mark Overhead for Non-Allocating Functions)
// ============================================================================

fn compute_allocating_fns(
    fns: &[FnDecl],
    fn_sigs: &BTreeMap<String, FnSigInfo>,
) -> BTreeSet<String> {
    let mut allocs = BTreeSet::new();
    loop {
        let mut changed = false;
        for f in fns {
            if allocs.contains(&f.name) {
                continue;
            }
            if block_may_alloc(&f.body, &allocs, fn_sigs) {
                allocs.insert(f.name.clone());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    allocs
}

fn block_may_alloc(
    block: &Block,
    alloc_fns: &BTreeSet<String>,
    fn_sigs: &BTreeMap<String, FnSigInfo>,
) -> bool {
    for stmt in &block.stmts {
        if stmt_may_alloc(stmt, alloc_fns, fn_sigs) {
            return true;
        }
    }
    block
        .tail_expr
        .as_deref()
        .is_some_and(|e| expr_may_alloc(e, alloc_fns, fn_sigs))
}

#[deny(clippy::wildcard_enum_match_arm)]
fn stmt_may_alloc(
    stmt: &Stmt,
    alloc_fns: &BTreeSet<String>,
    fn_sigs: &BTreeMap<String, FnSigInfo>,
) -> bool {
    match stmt {
        Stmt::Let { value, .. }
        | Stmt::LetTuple { value, .. }
        | Stmt::Assign { value, .. }
        | Stmt::FieldAssign { value, .. }
        | Stmt::Return { value, .. } => expr_may_alloc(value, alloc_fns, fn_sigs),
        Stmt::IndexAssign { index, value, .. } => {
            expr_may_alloc(index, alloc_fns, fn_sigs) || expr_may_alloc(value, alloc_fns, fn_sigs)
        }
        Stmt::If {
            cond,
            then_block,
            else_block,
            ..
        } => {
            expr_may_alloc(cond, alloc_fns, fn_sigs)
                || block_may_alloc(then_block, alloc_fns, fn_sigs)
                || else_block
                    .as_ref()
                    .is_some_and(|eb| block_may_alloc(eb, alloc_fns, fn_sigs))
        }
        Stmt::While { cond, body, .. } => {
            expr_may_alloc(cond, alloc_fns, fn_sigs) || block_may_alloc(body, alloc_fns, fn_sigs)
        }
        Stmt::For {
            start, end, body, ..
        } => {
            expr_may_alloc(start, alloc_fns, fn_sigs)
                || expr_may_alloc(end, alloc_fns, fn_sigs)
                || block_may_alloc(body, alloc_fns, fn_sigs)
        }
        Stmt::Defer { cleanup, body, .. } => {
            expr_may_alloc(cleanup, alloc_fns, fn_sigs) || block_may_alloc(body, alloc_fns, fn_sigs)
        }
        Stmt::Loop { body, .. } => block_may_alloc(body, alloc_fns, fn_sigs),
        Stmt::Expr { expr, .. } => expr_may_alloc(expr, alloc_fns, fn_sigs),
        Stmt::Break { .. }
        | Stmt::Continue { .. }
        | Stmt::ProofBlock { .. }
        | Stmt::ObsBlock { .. } => false,
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn expr_may_alloc(
    expr: &Expr,
    alloc_fns: &BTreeSet<String>,
    fn_sigs: &BTreeMap<String, FnSigInfo>,
) -> bool {
    match expr {
        Expr::Unit(_)
        | Expr::Int(_, _)
        | Expr::Float(_, _)
        | Expr::Bool(_, _)
        | Expr::Str(_, _)
        | Expr::Var(_, _)
        | Expr::ObsProbe { .. }
        | Expr::ObsDiagram { .. }
        | Expr::DefEq { .. }
        | Expr::Forall { .. }
        | Expr::Exists { .. } => false,
        Expr::ArrayLit(..)
        | Expr::StructLit { .. }
        | Expr::Closure { .. }
        | Expr::Thunk { .. }
        | Expr::Lazy { .. }
        | Expr::Perform { .. } => true,
        Expr::Call { callee, args, .. } => {
            if matches!(callee.as_str(), "Array::fill" | "Array::clone") {
                return true;
            }
            if alloc_fns.contains(callee)
                || fn_sigs
                    .get(callee)
                    .is_some_and(|s| s.ret_ty.contains_array())
            {
                return true;
            }
            args.iter().any(|a| expr_may_alloc(a, alloc_fns, fn_sigs))
        }
        Expr::MethodCall { receiver, args, .. } => {
            expr_may_alloc(receiver, alloc_fns, fn_sigs)
                || args.iter().any(|a| expr_may_alloc(a, alloc_fns, fn_sigs))
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_may_alloc(lhs, alloc_fns, fn_sigs) || expr_may_alloc(rhs, alloc_fns, fn_sigs)
        }
        Expr::Unary { operand, .. } => expr_may_alloc(operand, alloc_fns, fn_sigs),
        Expr::Field { base, .. } => expr_may_alloc(base, alloc_fns, fn_sigs),
        Expr::Index { base, index, .. } => {
            expr_may_alloc(base, alloc_fns, fn_sigs) || expr_may_alloc(index, alloc_fns, fn_sigs)
        }
        Expr::Tuple(elems, _) => elems.iter().any(|e| expr_may_alloc(e, alloc_fns, fn_sigs)),
        Expr::Region { body, .. } | Expr::Block(body) => block_may_alloc(body, alloc_fns, fn_sigs),
        Expr::Provide { clauses, body, .. } => {
            clauses
                .iter()
                .any(|c| block_may_alloc(&c.body, alloc_fns, fn_sigs))
                || block_may_alloc(body, alloc_fns, fn_sigs)
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            expr_may_alloc(scrutinee, alloc_fns, fn_sigs)
                || arms.iter().any(|arm| {
                    arm.guard
                        .as_ref()
                        .is_some_and(|g| expr_may_alloc(g, alloc_fns, fn_sigs))
                        || expr_may_alloc(&arm.body, alloc_fns, fn_sigs)
                })
        }
    }
}

/// Recursively checks whether `block` (including any nested `Expr::Block`, `Expr::Region`,
/// `Stmt::Let`, `Stmt::Expr`, `tail_expr`, etc.) assigns to any variable in `outer_array_vars`.
fn block_assigns_any(block: &Block, outer_array_vars: &BTreeSet<String>) -> bool {
    if outer_array_vars.is_empty() {
        return false;
    }
    for stmt in &block.stmts {
        if stmt_assigns_any(stmt, outer_array_vars) {
            return true;
        }
    }
    block
        .tail_expr
        .as_deref()
        .is_some_and(|e| expr_assigns_any(e, outer_array_vars))
}

#[deny(clippy::wildcard_enum_match_arm)]
fn stmt_assigns_any(stmt: &Stmt, outer_array_vars: &BTreeSet<String>) -> bool {
    match stmt {
        Stmt::Assign { name, value, .. } => {
            outer_array_vars.contains(name) || expr_assigns_any(value, outer_array_vars)
        }
        Stmt::FieldAssign { target, value, .. } => {
            outer_array_vars.contains(target) || expr_assigns_any(value, outer_array_vars)
        }
        Stmt::Let { value, .. }
        | Stmt::LetTuple { value, .. }
        | Stmt::Return { value, .. } => expr_assigns_any(value, outer_array_vars),
        Stmt::IndexAssign {
            target,
            index,
            value,
            ..
        } => {
            outer_array_vars.contains(target)
                || expr_assigns_any(index, outer_array_vars)
                || expr_assigns_any(value, outer_array_vars)
        }
        Stmt::If {
            cond,
            then_block,
            else_block,
            ..
        } => {
            expr_assigns_any(cond, outer_array_vars)
                || block_assigns_any(then_block, outer_array_vars)
                || else_block
                    .as_ref()
                    .is_some_and(|eb| block_assigns_any(eb, outer_array_vars))
        }
        Stmt::While { cond, body, .. } => {
            expr_assigns_any(cond, outer_array_vars) || block_assigns_any(body, outer_array_vars)
        }
        Stmt::For {
            start, end, body, ..
        } => {
            expr_assigns_any(start, outer_array_vars)
                || expr_assigns_any(end, outer_array_vars)
                || block_assigns_any(body, outer_array_vars)
        }
        Stmt::Defer { cleanup, body, .. } => {
            expr_assigns_any(cleanup, outer_array_vars)
                || block_assigns_any(body, outer_array_vars)
        }
        Stmt::Loop { body, .. } => block_assigns_any(body, outer_array_vars),
        Stmt::Expr { expr, .. } => expr_assigns_any(expr, outer_array_vars),
        Stmt::Break { .. }
        | Stmt::Continue { .. }
        | Stmt::ProofBlock { .. }
        | Stmt::ObsBlock { .. } => false,
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn expr_assigns_any(expr: &Expr, outer_array_vars: &BTreeSet<String>) -> bool {
    match expr {
        Expr::Unit(_)
        | Expr::Int(_, _)
        | Expr::Float(_, _)
        | Expr::Bool(_, _)
        | Expr::Str(_, _)
        | Expr::Var(_, _)
        | Expr::ObsProbe { .. }
        | Expr::ObsDiagram { .. }
        | Expr::DefEq { .. }
        | Expr::Forall { .. }
        | Expr::Exists { .. } => false,
        Expr::Binary { lhs, rhs, .. } => {
            expr_assigns_any(lhs, outer_array_vars) || expr_assigns_any(rhs, outer_array_vars)
        }
        Expr::Unary { operand, .. } => expr_assigns_any(operand, outer_array_vars),
        Expr::Call { args, .. } | Expr::Perform { args, .. } => {
            args.iter().any(|a| expr_assigns_any(a, outer_array_vars))
        }
        Expr::MethodCall { receiver, args, .. } => {
            expr_assigns_any(receiver, outer_array_vars)
                || args.iter().any(|a| expr_assigns_any(a, outer_array_vars))
        }
        Expr::Field { base, .. } => expr_assigns_any(base, outer_array_vars),
        Expr::Index { base, index, .. } => {
            expr_assigns_any(base, outer_array_vars) || expr_assigns_any(index, outer_array_vars)
        }
        Expr::Tuple(elems, _) | Expr::ArrayLit(elems, _) => {
            elems.iter().any(|e| expr_assigns_any(e, outer_array_vars))
        }
        Expr::StructLit { fields, base, .. } => {
            base.as_deref()
                .is_some_and(|b| expr_assigns_any(b, outer_array_vars))
                || fields
                    .iter()
                    .any(|(_, e)| expr_assigns_any(e, outer_array_vars))
        }
        Expr::Closure { body, .. } | Expr::Thunk { body, .. } | Expr::Lazy { body, .. } => {
            expr_assigns_any(body, outer_array_vars)
        }
        Expr::Region { body, .. } | Expr::Block(body) => block_assigns_any(body, outer_array_vars),
        Expr::Provide { clauses, body, .. } => {
            clauses
                .iter()
                .any(|c| block_assigns_any(&c.body, outer_array_vars))
                || block_assigns_any(body, outer_array_vars)
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            expr_assigns_any(scrutinee, outer_array_vars)
                || arms.iter().any(|arm| {
                    arm.guard
                        .as_ref()
                        .is_some_and(|g| expr_assigns_any(g, outer_array_vars))
                        || expr_assigns_any(&arm.body, outer_array_vars)
                })
        }
    }
}

// ============================================================================
// Function Lowering (AST -> Cranelift IR)
// ============================================================================

struct FnLowerer<'a, 'b> {
    builder: &'a mut FunctionBuilder<'b>,
    module: &'a mut ObjectModule,
    runtime: &'a mut RuntimeImports,
    fn_sigs: &'a BTreeMap<String, FnSigInfo>,
    decls: &'a TypeDecls,
    allocating_fns: &'a BTreeSet<String>,
    ptr_ty: Type,
    int_width: IntWidth,
    ret_ty: ClType,
    sret_ptr: Option<Value>,
    fn_scope_mark: Option<Value>,
    scopes: Vec<BTreeMap<String, (ClType, VarSlot)>>,
    loop_stack: Vec<LoopFrame>,
    terminated: bool,
    overflow_trap: bool,
    proven_no_overflow: &'a BTreeSet<String>,
}

impl FnLowerer<'_, '_> {
    fn int_ir_ty(&self) -> Type {
        int_ir_type(self.int_width)
    }

    fn push_scope(&mut self) {
        self.scopes.push(BTreeMap::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn lookup_var(&self, name: &str) -> Option<(ClType, VarSlot)> {
        for scope in self.scopes.iter().rev() {
            if let Some(entry) = scope.get(name) {
                return Some(entry.clone());
            }
        }
        None
    }

    fn current_array_var_names(&self) -> BTreeSet<String> {
        let mut names = BTreeSet::new();
        for scope in &self.scopes {
            for (k, (ty, _)) in scope {
                if ty.contains_array() {
                    names.insert(k.clone());
                }
            }
        }
        names
    }

    fn current_outer_array_slots(&self) -> Vec<(ClType, VarSlot)> {
        let mut slots = Vec::new();
        for scope in &self.scopes {
            for (ty, slot) in scope.values() {
                if ty.contains_array() {
                    slots.push((ty.clone(), slot.clone()));
                }
            }
        }
        slots
    }

    fn emit_scope_mark(&mut self) -> Result<Value, String> {
        let id = self.runtime.scope_mark(self.module)?;
        let fref = self.module.declare_func_in_func(id, self.builder.func);
        let call = self.builder.ins().call(fref, &[]);
        Ok(self.builder.inst_results(call)[0])
    }

    fn emit_scope_release(&mut self, mark: Value) -> Result<(), String> {
        let id = self.runtime.scope_release(self.module)?;
        let fref = self.module.declare_func_in_func(id, self.builder.func);
        self.builder.ins().call(fref, &[mark]);
        Ok(())
    }

    fn emit_scope_release_keep_ptrs(
        &mut self,
        mark: Value,
        keep_ptrs: &[Value],
    ) -> Result<(), String> {
        match keep_ptrs.len() {
            0 => self.emit_scope_release(mark),
            1 => {
                let id = self.runtime.scope_release_keep1(self.module)?;
                let fref = self.module.declare_func_in_func(id, self.builder.func);
                self.builder.ins().call(fref, &[mark, keep_ptrs[0]]);
                Ok(())
            }
            n => {
                let slot = self.builder.create_sized_stack_slot(StackSlotData::new(
                    StackSlotKind::ExplicitSlot,
                    (n as u32) * 8,
                    3,
                ));
                let base = self.builder.ins().stack_addr(self.ptr_ty, slot, 0);
                for (i, ptr) in keep_ptrs.iter().enumerate() {
                    self.builder
                        .ins()
                        .store(MemFlagsData::trusted(), *ptr, base, (i as i32) * 8);
                }
                let count = self.builder.ins().iconst(types::I64, n as i64);
                let id = self.runtime.scope_release_keep_many(self.module)?;
                let fref = self.module.declare_func_in_func(id, self.builder.func);
                self.builder.ins().call(fref, &[mark, base, count]);
                Ok(())
            }
        }
    }

    fn emit_scope_release_preserving_slots(
        &mut self,
        mark: Value,
        outer_slots: &[(ClType, VarSlot)],
    ) -> Result<(), String> {
        let mut keep_ptrs = Vec::new();
        for (ty, slot) in outer_slots {
            let val = self.read_slot(slot);
            val.collect_array_ptrs(ty, &mut keep_ptrs);
        }
        self.emit_scope_release_keep_ptrs(mark, &keep_ptrs)
    }

    fn emit_fn_scope_release_for_return(&mut self, ret_val: &ClVal) -> Result<(), String> {
        let Some(mark) = self.fn_scope_mark else {
            return Ok(());
        };
        let mut keep_ptrs = Vec::new();
        ret_val.collect_array_ptrs(&self.ret_ty, &mut keep_ptrs);
        self.emit_scope_release_keep_ptrs(mark, &keep_ptrs)
    }

    fn alloc_slot(&mut self, ty: &ClType) -> Result<VarSlot, String> {
        match ty {
            ClType::Unit => Ok(VarSlot::Unit),
            ClType::Bool
            | ClType::U8
            | ClType::U32
            | ClType::U64
            | ClType::Int
            | ClType::Float
            | ClType::Array(_) => {
                let ir_ty = ty.ir_scalar_type(self.ptr_ty, self.int_width)?;
                let var = self.builder.declare_var(ir_ty);
                Ok(VarSlot::Scalar(var))
            }
            ClType::Tuple(elems) | ClType::Nominal { layout: elems, .. } => {
                let mut slots = Vec::with_capacity(elems.len());
                for e in elems {
                    slots.push(self.alloc_slot(e)?);
                }
                Ok(VarSlot::Tuple(slots))
            }
        }
    }

    fn write_slot(&mut self, slot: &VarSlot, val: &ClVal) -> Result<(), String> {
        match (slot, val) {
            (VarSlot::Unit, ClVal::Unit) => Ok(()),
            (VarSlot::Scalar(var), ClVal::Scalar(v)) => {
                self.builder.def_var(*var, *v);
                Ok(())
            }
            (VarSlot::Tuple(slots), ClVal::Tuple(vals)) if slots.len() == vals.len() => {
                for (s, v) in slots.iter().zip(vals.iter()) {
                    self.write_slot(s, v)?;
                }
                Ok(())
            }
            _ => Err(format!(
                "variable slot/value mismatch: slot={slot:?}, val={val:?}"
            )),
        }
    }

    fn read_slot(&mut self, slot: &VarSlot) -> ClVal {
        match slot {
            VarSlot::Unit => ClVal::Unit,
            VarSlot::Scalar(var) => ClVal::Scalar(self.builder.use_var(*var)),
            VarSlot::Tuple(slots) => {
                ClVal::Tuple(slots.iter().map(|s| self.read_slot(s)).collect())
            }
        }
    }

    fn declare_binding(&mut self, name: &str, ty: ClType, val: &ClVal) -> Result<(), String> {
        if name == "_" {
            return Ok(());
        }
        let slot = self.alloc_slot(&ty)?;
        self.write_slot(&slot, val)?;
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name.to_string(), (ty, slot));
        }
        Ok(())
    }

    fn emit_return_val(&mut self, val: &ClVal) -> Result<(), String> {
        self.emit_fn_scope_release_for_return(val)?;
        let mut flat = Vec::new();
        val.flatten_values(&mut flat);
        if let Some(sret) = self.sret_ptr {
            let mut flat_tys = Vec::new();
            self.ret_ty
                .flatten_ir_types(self.ptr_ty, self.int_width, &mut flat_tys);
            let (offsets, _) = layout_flat_types(&flat_tys);
            for (v, off) in flat.iter().zip(offsets.iter()) {
                self.builder
                    .ins()
                    .store(MemFlagsData::trusted(), *v, sret, *off);
            }
            self.builder.ins().return_(&[]);
        } else {
            let abi_ret = split_abi_values(self.builder, &flat);
            self.builder.ins().return_(&abi_ret);
        }
        self.terminated = true;
        Ok(())
    }

    fn lower_fn(
        &mut self,
        f: &FnDecl,
        param_tys: &[ClType],
        uses_sret: bool,
        needs_scope_mark: bool,
    ) -> Result<(), String> {
        let entry_block = self.builder.create_block();
        self.builder
            .append_block_params_for_function_params(entry_block);
        self.builder.switch_to_block(entry_block);
        self.builder.seal_block(entry_block);
        self.terminated = false;

        if needs_scope_mark {
            self.fn_scope_mark = Some(self.emit_scope_mark()?);
        }

        self.push_scope();

        // Bind function parameters from entry block params (skipping hidden sret pointer if present).
        let block_params: Vec<Value> = self.builder.block_params(entry_block).to_vec();
        let abi_params = if uses_sret {
            self.sret_ptr = Some(block_params[0]);
            &block_params[1..]
        } else {
            &block_params[..]
        };
        let mut flat_param_tys = Vec::new();
        for p_ty in param_tys {
            p_ty.flatten_ir_types(self.ptr_ty, self.int_width, &mut flat_param_tys);
        }
        let joined_params = join_abi_values(self.builder, &flat_param_tys, abi_params)?;
        let mut cursor = 0usize;
        for (p, p_ty) in f.params.iter().zip(param_tys.iter()) {
            let val = ClVal::unflatten(p_ty, &joined_params, &mut cursor)?;
            self.declare_binding(&p.name, p_ty.clone(), &val)?;
        }

        let tail = self.lower_block(&f.body, Some(&self.ret_ty.clone()))?;
        if !self.terminated {
            if let Some((t_ty, t_val)) = tail {
                let coerced = self.coerce_val(t_val, &t_ty, &self.ret_ty.clone())?;
                self.emit_return_val(&coerced)?;
            } else if self.ret_ty == ClType::Unit {
                self.emit_return_val(&ClVal::Unit)?;
            } else {
                // Fallback default return on unreachable fallthrough after `while true`.
                let zero_val = self.emit_default_val(&self.ret_ty.clone())?;
                self.emit_return_val(&zero_val)?;
            }
        }

        self.pop_scope();
        Ok(())
    }

    fn emit_default_val(&mut self, ty: &ClType) -> Result<ClVal, String> {
        match ty {
            ClType::Unit => Ok(ClVal::Unit),
            ClType::Bool | ClType::U8 => Ok(ClVal::Scalar(self.builder.ins().iconst(types::I8, 0))),
            ClType::U32 => Ok(ClVal::Scalar(self.builder.ins().iconst(types::I32, 0))),
            ClType::Int => Ok(ClVal::Scalar(emit_int_const(
                self.builder,
                self.int_ir_ty(),
                0,
            ))),
            ClType::U64 => Ok(ClVal::Scalar(self.builder.ins().iconst(types::I64, 0))),
            ClType::Float => Ok(ClVal::Scalar(self.builder.ins().f64const(0.0))),
            ClType::Array(_) => Ok(ClVal::Scalar(self.builder.ins().iconst(self.ptr_ty, 0))),
            ClType::Tuple(elems) | ClType::Nominal { layout: elems, .. } => {
                let mut out = Vec::with_capacity(elems.len());
                for e in elems {
                    out.push(self.emit_default_val(e)?);
                }
                Ok(ClVal::Tuple(out))
            }
        }
    }

    fn lower_block(
        &mut self,
        block: &Block,
        expected_tail_ty: Option<&ClType>,
    ) -> Result<Option<(ClType, ClVal)>, String> {
        self.push_scope();
        let tail_is_stmt = block.tail_expr.is_none()
            && block.stmts.last().is_some_and(|s| {
                matches!(
                    s,
                    Stmt::If {
                        else_block: Some(_),
                        ..
                    } | Stmt::Defer { .. }
                )
            });

        let prefix_len = if tail_is_stmt {
            block.stmts.len().saturating_sub(1)
        } else {
            block.stmts.len()
        };

        for stmt in &block.stmts[..prefix_len] {
            if self.terminated {
                break;
            }
            self.lower_stmt(stmt)?;
        }

        let result = if !self.terminated {
            if let Some(tail) = &block.tail_expr {
                Some(self.lower_expr(tail, expected_tail_ty)?)
            } else if tail_is_stmt {
                match block.stmts.last() {
                    Some(Stmt::If {
                        cond,
                        then_block,
                        else_block: Some(eb),
                        ..
                    }) => self.lower_if_value(cond, then_block, eb, expected_tail_ty)?,
                    Some(Stmt::Defer { body, .. }) => self.lower_block(body, expected_tail_ty)?,
                    _ => None,
                }
            } else {
                None
            }
        } else {
            None
        };

        self.pop_scope();
        Ok(result)
    }

    /// Lowers a value-producing `if cond { then_block } else { else_block }` by merging
    /// branch values through Cranelift block parameters on `merge_cl`.
    fn lower_if_value(
        &mut self,
        cond: &Expr,
        then_block: &Block,
        else_block: &Block,
        expected_ty: Option<&ClType>,
    ) -> Result<Option<(ClType, ClVal)>, String> {
        let (cond_ty, cond_val) = self.lower_expr(cond, Some(&ClType::Bool))?;
        let cond_i8 = self.coerce_to_bool(cond_val.as_scalar()?, &cond_ty)?;

        let then_cl = self.builder.create_block();
        let else_cl = self.builder.create_block();
        let merge_cl = self.builder.create_block();

        self.builder
            .ins()
            .brif(cond_i8, then_cl, &[], else_cl, &[]);
        self.builder.seal_block(then_cl);
        self.builder.seal_block(else_cl);

        let mut merged_ty: Option<ClType> = expected_ty.cloned();
        let mut params_added = false;

        if let Some(ref ty) = merged_ty {
            let mut flat_tys = Vec::new();
            ty.flatten_ir_types(self.ptr_ty, self.int_width, &mut flat_tys);
            for ir_ty in flat_tys {
                self.builder.append_block_param(merge_cl, ir_ty);
            }
            params_added = true;
        }

        // Lower `then` branch.
        self.builder.switch_to_block(then_cl);
        self.terminated = false;
        let then_opt = self.lower_block(then_block, merged_ty.as_ref())?;
        let then_falls = !self.terminated;
        if then_falls {
            let (t_ty, t_val) = then_opt.unwrap_or((ClType::Unit, ClVal::Unit));
            if merged_ty.is_none() {
                merged_ty = Some(t_ty.clone());
            }
            let target_ty = merged_ty.clone().unwrap_or(ClType::Unit);
            if !params_added {
                let mut flat_tys = Vec::new();
                target_ty.flatten_ir_types(self.ptr_ty, self.int_width, &mut flat_tys);
                for ir_ty in flat_tys {
                    self.builder.append_block_param(merge_cl, ir_ty);
                }
                params_added = true;
            }
            let coerced = self.coerce_val(t_val, &t_ty, &target_ty)?;
            let mut flat = Vec::new();
            coerced.flatten_values(&mut flat);
            let args: Vec<BlockArg> = flat.into_iter().map(BlockArg::Value).collect();
            self.builder.ins().jump(merge_cl, &args);
        }

        // Lower `else` branch.
        self.builder.switch_to_block(else_cl);
        self.terminated = false;
        let else_opt = self.lower_block(else_block, merged_ty.as_ref())?;
        let else_falls = !self.terminated;
        if else_falls {
            let (e_ty, e_val) = else_opt.unwrap_or((ClType::Unit, ClVal::Unit));
            if merged_ty.is_none() {
                merged_ty = Some(e_ty.clone());
            }
            let target_ty = merged_ty.clone().unwrap_or(ClType::Unit);
            if !params_added {
                let mut flat_tys = Vec::new();
                target_ty.flatten_ir_types(self.ptr_ty, self.int_width, &mut flat_tys);
                for ir_ty in flat_tys {
                    self.builder.append_block_param(merge_cl, ir_ty);
                }
            }
            let coerced = self.coerce_val(e_val, &e_ty, &target_ty)?;
            let mut flat = Vec::new();
            coerced.flatten_values(&mut flat);
            let args: Vec<BlockArg> = flat.into_iter().map(BlockArg::Value).collect();
            self.builder.ins().jump(merge_cl, &args);
        }

        self.builder.seal_block(merge_cl);
        if then_falls || else_falls {
            self.builder.switch_to_block(merge_cl);
            self.terminated = false;
            let res_ty = merged_ty.unwrap_or(ClType::Unit);
            let params: Vec<Value> = self.builder.block_params(merge_cl).to_vec();
            let mut cursor = 0usize;
            let merged_val = ClVal::unflatten(&res_ty, &params, &mut cursor)?;
            Ok(Some((res_ty, merged_val)))
        } else {
            self.terminated = true;
            Ok(None)
        }
    }

    fn lower_stmt(&mut self, stmt: &Stmt) -> Result<(), String> {
        match stmt {
            Stmt::ObsBlock { .. } | Stmt::ProofBlock { .. } => {
                // Grade-0 erasure guarantee: emit ZERO Cranelift instructions.
                Ok(())
            }
            Stmt::Let {
                name,
                grade,
                ty,
                value,
                ..
            } => {
                if grade.is_erased() || ty.as_ref().is_some_and(TypeExpr::is_view) {
                    return Ok(());
                }
                let hint = match ty {
                    Some(t) => Some(self.decls.resolve(t)?),
                    None => None,
                };
                let (val_ty, val) = self.lower_expr(value, hint.as_ref())?;
                let target_ty = hint.unwrap_or_else(|| val_ty.clone());
                let coerced = self.coerce_val(val, &val_ty, &target_ty)?;
                self.declare_binding(name, target_ty, &coerced)
            }
            Stmt::LetTuple {
                bindings,
                grade,
                ty,
                value,
                ..
            } => {
                if grade.is_erased() || ty.as_ref().is_some_and(TypeExpr::is_view) {
                    return Ok(());
                }
                let hint = match ty {
                    Some(t) => Some(self.decls.resolve(t)?),
                    None => None,
                };
                let (val_ty, val) = self.lower_expr(value, hint.as_ref())?;
                let (elem_tys, elem_vals) = match (val_ty, val) {
                    (ClType::Tuple(ts), ClVal::Tuple(vs)) if ts.len() == bindings.len() => (ts, vs),
                    (other_ty, _) => {
                        return Err(format!(
                            "let-tuple expected {}-element tuple, got `{other_ty:?}`",
                            bindings.len()
                        ));
                    }
                };
                for ((b, et), ev) in bindings.iter().zip(elem_tys).zip(elem_vals) {
                    self.declare_binding(&b.name, et, &ev)?;
                }
                Ok(())
            }
            Stmt::FieldAssign { target, field, value, .. } => {
                let (var_ty, slot) = self
                    .lookup_var(target)
                    .ok_or_else(|| format!("field assign to unknown variable `{target}`"))?;
                let (
                    ClType::Nominal { shape: Shape::Struct(names), layout, .. },
                    VarSlot::Tuple(slots),
                ) = (&var_ty, &slot)
                else {
                    return Err(format!("field assign on non-struct `{target}`"));
                };
                let idx = names
                    .iter()
                    .position(|n| n == field)
                    .ok_or_else(|| format!("`{target}` has no field `{field}`"))?;
                let (val_ty, val) = self.lower_expr(value, Some(&layout[idx]))?;
                let coerced = self.coerce_val(val, &val_ty, &layout[idx])?;
                self.write_slot(&slots[idx], &coerced)
            }
            Stmt::Assign { name, value, .. } => {
                let (var_ty, slot) = self
                    .lookup_var(name)
                    .ok_or_else(|| format!("assign to unknown variable `{name}`"))?;
                let (val_ty, val) = self.lower_expr(value, Some(&var_ty))?;
                let coerced = self.coerce_val(val, &val_ty, &var_ty)?;
                self.write_slot(&slot, &coerced)
            }
            Stmt::IndexAssign {
                target,
                index,
                value,
                ..
            } => {
                let (arr_ty, slot) = self
                    .lookup_var(target)
                    .ok_or_else(|| format!("index assign to unknown array `{target}`"))?;
                let elem_ty = match &arr_ty {
                    ClType::Array(et) => (**et).clone(),
                    other => {
                        return Err(format!(
                            "index assign target `{target}` is not an Array (got {other:?})"
                        ));
                    }
                };
                let arr_ptr = self.read_slot(&slot).as_scalar()?;
                let (idx_ty, idx_val) = self.lower_expr(index, Some(&ClType::Int))?;
                let idx_s = idx_val.as_scalar()?;
                let (val_ty, val) = self.lower_expr(value, Some(&elem_ty))?;
                let coerced = self.coerce_val(val, &val_ty, &elem_ty)?;
                self.emit_array_store(arr_ptr, idx_s, &idx_ty, &elem_ty, &coerced)
            }
            Stmt::Return { value, .. } => {
                let target_ret = self.ret_ty.clone();
                let (val_ty, val) = self.lower_expr(value, Some(&target_ret))?;
                let coerced = self.coerce_val(val, &val_ty, &target_ret)?;
                self.emit_return_val(&coerced)
            }
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                let (cond_ty, cond_val) = self.lower_expr(cond, Some(&ClType::Bool))?;
                let cond_i8 = self.coerce_to_bool(cond_val.as_scalar()?, &cond_ty)?;

                let then_cl = self.builder.create_block();
                let else_cl = self.builder.create_block();
                let merge_cl = self.builder.create_block();

                self.builder
                    .ins()
                    .brif(cond_i8, then_cl, &[], else_cl, &[]);
                self.builder.seal_block(then_cl);
                self.builder.seal_block(else_cl);

                // Lower `then` branch.
                self.builder.switch_to_block(then_cl);
                self.terminated = false;
                let _ = self.lower_block(then_block, None)?;
                let then_falls = !self.terminated;
                if then_falls {
                    self.builder.ins().jump(merge_cl, &[]);
                }

                // Lower `else` branch.
                self.builder.switch_to_block(else_cl);
                self.terminated = false;
                if let Some(eb) = else_block {
                    let _ = self.lower_block(eb, None)?;
                }
                let else_falls = !self.terminated;
                if else_falls {
                    self.builder.ins().jump(merge_cl, &[]);
                }

                self.builder.seal_block(merge_cl);
                if then_falls || else_falls {
                    self.builder.switch_to_block(merge_cl);
                    self.terminated = false;
                } else {
                    self.terminated = true;
                }
                Ok(())
            }
            Stmt::While { cond, body, .. } => {
                let outer_arr_names = self.current_array_var_names();
                let body_allocs = self.fn_scope_mark.is_some()
                    && block_may_alloc(body, self.allocating_fns, self.fn_sigs);
                let outer_array_slots = if body_allocs && block_assigns_any(body, &outer_arr_names)
                {
                    self.current_outer_array_slots()
                } else {
                    Vec::new()
                };
                let pre_loop_mark = if body_allocs {
                    Some(self.emit_scope_mark()?)
                } else {
                    None
                };

                let header_cl = self.builder.create_block();
                let body_cl = self.builder.create_block();
                let exit_cl = self.builder.create_block();

                self.builder.ins().jump(header_cl, &[]);

                self.builder.switch_to_block(header_cl);
                self.terminated = false;
                let (cond_ty, cond_val) = self.lower_expr(cond, Some(&ClType::Bool))?;
                let cond_i8 = self.coerce_to_bool(cond_val.as_scalar()?, &cond_ty)?;
                self.builder
                    .ins()
                    .brif(cond_i8, body_cl, &[], exit_cl, &[]);
                self.builder.seal_block(body_cl);

                self.builder.switch_to_block(body_cl);
                self.terminated = false;
                self.loop_stack.push(LoopFrame {
                    continue_blk: header_cl,
                    break_blk: exit_cl,
                    scope_mark: pre_loop_mark,
                    outer_array_slots: outer_array_slots.clone(),
                });
                let body_res = self.lower_block(body, None);
                self.loop_stack.pop();
                let _ = body_res?;
                if !self.terminated {
                    if let Some(m) = pre_loop_mark {
                        self.emit_scope_release_preserving_slots(m, &outer_array_slots)?;
                    }
                    self.builder.ins().jump(header_cl, &[]);
                }

                self.builder.seal_block(header_cl);
                self.builder.seal_block(exit_cl);
                self.builder.switch_to_block(exit_cl);
                self.terminated = false;
                Ok(())
            }
            Stmt::For {
                var,
                start,
                end,
                inclusive,
                body,
                ..
            } => {
                let outer_arr_names = self.current_array_var_names();
                let body_allocs = self.fn_scope_mark.is_some()
                    && block_may_alloc(body, self.allocating_fns, self.fn_sigs);
                let outer_array_slots = if body_allocs && block_assigns_any(body, &outer_arr_names)
                {
                    self.current_outer_array_slots()
                } else {
                    Vec::new()
                };

                let (start_ty, start_val) = self.lower_expr(start, Some(&ClType::Int))?;
                let start_i64 = self.coerce_int(start_val.as_scalar()?, &start_ty, &ClType::Int)?;
                let (end_ty, end_val) = self.lower_expr(end, Some(&ClType::Int))?;
                let end_i64 = self.coerce_int(end_val.as_scalar()?, &end_ty, &ClType::Int)?;

                let pre_loop_mark = if body_allocs {
                    Some(self.emit_scope_mark()?)
                } else {
                    None
                };

                let iter_var = self.builder.declare_var(self.int_ir_ty());
                self.builder.def_var(iter_var, start_i64);

                let header_cl = self.builder.create_block();
                let body_cl = self.builder.create_block();
                let step_cl = self.builder.create_block();
                let exit_cl = self.builder.create_block();

                self.builder.ins().jump(header_cl, &[]);

                self.builder.switch_to_block(header_cl);
                self.terminated = false;
                let cur = self.builder.use_var(iter_var);
                let cc = if *inclusive {
                    IntCC::SignedLessThanOrEqual
                } else {
                    IntCC::SignedLessThan
                };
                let cond = self.builder.ins().icmp(cc, cur, end_i64);
                self.builder.ins().brif(cond, body_cl, &[], exit_cl, &[]);
                self.builder.seal_block(body_cl);

                self.builder.switch_to_block(body_cl);
                self.terminated = false;
                self.push_scope();
                if var != "_"
                    && let Some(scope) = self.scopes.last_mut()
                {
                    scope.insert(var.clone(), (ClType::Int, VarSlot::Scalar(iter_var)));
                }
                self.loop_stack.push(LoopFrame {
                    continue_blk: step_cl,
                    break_blk: exit_cl,
                    scope_mark: pre_loop_mark,
                    outer_array_slots: outer_array_slots.clone(),
                });
                let body_res = self.lower_block(body, None);
                self.loop_stack.pop();
                self.pop_scope();
                let _ = body_res?;

                if !self.terminated {
                    if let Some(m) = pre_loop_mark {
                        self.emit_scope_release_preserving_slots(m, &outer_array_slots)?;
                    }
                    self.builder.ins().jump(step_cl, &[]);
                }
                self.builder.seal_block(step_cl);
                self.builder.switch_to_block(step_cl);
                self.terminated = false;
                let cur_end = self.builder.use_var(iter_var);
                let next = self.builder.ins().iadd_imm_s(cur_end, 1);
                self.builder.def_var(iter_var, next);
                self.builder.ins().jump(header_cl, &[]);

                self.builder.seal_block(header_cl);
                self.builder.seal_block(exit_cl);
                self.builder.switch_to_block(exit_cl);
                self.terminated = false;
                Ok(())
            }
            Stmt::Loop { body, .. } => {
                let outer_arr_names = self.current_array_var_names();
                let body_allocs = self.fn_scope_mark.is_some()
                    && block_may_alloc(body, self.allocating_fns, self.fn_sigs);
                let outer_array_slots = if body_allocs && block_assigns_any(body, &outer_arr_names)
                {
                    self.current_outer_array_slots()
                } else {
                    Vec::new()
                };
                let pre_loop_mark = if body_allocs {
                    Some(self.emit_scope_mark()?)
                } else {
                    None
                };

                let header_cl = self.builder.create_block();
                let exit_cl = self.builder.create_block();
                self.builder.ins().jump(header_cl, &[]);

                self.builder.switch_to_block(header_cl);
                self.terminated = false;
                self.loop_stack.push(LoopFrame {
                    continue_blk: header_cl,
                    break_blk: exit_cl,
                    scope_mark: pre_loop_mark,
                    outer_array_slots: outer_array_slots.clone(),
                });
                let body_res = self.lower_block(body, None);
                self.loop_stack.pop();
                let _ = body_res?;
                if !self.terminated {
                    if let Some(m) = pre_loop_mark {
                        self.emit_scope_release_preserving_slots(m, &outer_array_slots)?;
                    }
                    self.builder.ins().jump(header_cl, &[]);
                }

                self.builder.seal_block(header_cl);
                self.builder.seal_block(exit_cl);
                self.builder.switch_to_block(exit_cl);
                self.terminated = false;
                Ok(())
            }
            Stmt::Break { .. } => {
                let Some(frame) = self.loop_stack.last().cloned() else {
                    return Err("`break` outside loop in Cranelift backend".to_string());
                };
                if let Some(m) = frame.scope_mark {
                    self.emit_scope_release_preserving_slots(m, &frame.outer_array_slots)?;
                }
                self.builder.ins().jump(frame.break_blk, &[]);
                self.terminated = true;
                Ok(())
            }
            Stmt::Continue { .. } => {
                let Some(frame) = self.loop_stack.last().cloned() else {
                    return Err("`continue` outside loop in Cranelift backend".to_string());
                };
                if let Some(m) = frame.scope_mark {
                    self.emit_scope_release_preserving_slots(m, &frame.outer_array_slots)?;
                }
                self.builder.ins().jump(frame.continue_blk, &[]);
                self.terminated = true;
                Ok(())
            }
            Stmt::Defer { body, .. } => {
                // Core-QME `defer` (ADR-019) is abort-only: cleanup NEVER executes on normal exit.
                let _ = self.lower_block(body, None)?;
                Ok(())
            }
            Stmt::Expr { expr, .. } => {
                let _ = self.lower_expr(expr, None)?;
                Ok(())
            }
        }
    }

    fn lower_expr(
        &mut self,
        expr: &Expr,
        hint: Option<&ClType>,
    ) -> Result<(ClType, ClVal), String> {
        match expr {
            Expr::Unit(_)
            | Expr::ObsProbe { .. }
            | Expr::ObsDiagram { .. }
            | Expr::DefEq { .. } => Ok((ClType::Unit, ClVal::Unit)),
            Expr::Bool(b, _) => {
                let v = self.builder.ins().iconst(types::I8, i64::from(*b));
                Ok((ClType::Bool, ClVal::Scalar(v)))
            }
            Expr::Int(n, _) => {
                let target_ty = match hint {
                    Some(t) if int_fits(*n, t, self.int_width) => t.clone(),
                    _ if int_fits(*n, &ClType::Int, self.int_width) => ClType::Int,
                    _ => ClType::U64,
                };
                let ir_ty = target_ty.ir_scalar_type(self.ptr_ty, self.int_width)?;
                // Full-width I128 literals use iconcat; <=64-bit literals preserve full U64 bit pattern.
                let v = emit_int_const(self.builder, ir_ty, *n);
                Ok((target_ty, ClVal::Scalar(v)))
            }
            Expr::Float(s, _) => {
                let f: f64 = s
                    .parse()
                    .map_err(|e| format!("invalid float literal `{s}`: {e}"))?;
                let v = self.builder.ins().f64const(f);
                Ok((ClType::Float, ClVal::Scalar(v)))
            }
            Expr::Var(name, _) => {
                let Some((ty, slot)) = self.lookup_var(name) else {
                    if self.is_enum_path(name) {
                        return self.lower_enum_ctor(name, &[], hint);
                    }
                    return Err(format!("unknown variable `{name}` in Cranelift lowering"));
                };
                let val = self.read_slot(&slot);
                Ok((ty, val))
            }
            Expr::Match { scrutinee, arms, .. } => self.lower_match(scrutinee, arms, hint),
            Expr::StructLit { name, fields, base, .. } => {
                let ty = self.nominal_type(name, hint)?;
                let ClType::Nominal { shape: Shape::Struct(names), layout, .. } = &ty else {
                    return Err(format!("`{name}` is not a struct"));
                };
                let mut vals: Vec<Option<ClVal>> = match base {
                    Some(b) => {
                        let (b_ty, b_val) = self.lower_expr(b, Some(&ty))?;
                        match self.coerce_val(b_val, &b_ty, &ty)? {
                            ClVal::Tuple(vs) => vs.into_iter().map(Some).collect(),
                            other => return Err(format!("struct base lowered to `{other:?}`")),
                        }
                    }
                    None => vec![None; layout.len()],
                };
                for (fname, e) in fields {
                    let idx = names
                        .iter()
                        .position(|n| n == fname)
                        .ok_or_else(|| format!("struct `{name}` has no field `{fname}`"))?;
                    let (t, v) = self.lower_expr(e, Some(&layout[idx]))?;
                    vals[idx] = Some(self.coerce_val(v, &t, &layout[idx])?);
                }
                let vals = vals
                    .into_iter()
                    .zip(names)
                    .map(|(v, n)| v.ok_or_else(|| format!("struct `{name}` literal omits `{n}`")))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok((ty, ClVal::Tuple(vals)))
            }
            Expr::Unary { op, operand, .. } => {
                // `-1` is not a value of an unsigned type, even where one is expected.
                let hint = hint.filter(|t| *op != UnOp::Neg || !t.is_unsigned());
                let (ty, val) = self.lower_expr(operand, hint)?;
                let s = val.as_scalar()?;
                match op {
                    UnOp::Neg => {
                        if ty == ClType::Float {
                            Ok((ClType::Float, ClVal::Scalar(self.builder.ins().fneg(s))))
                        } else if ty.is_int_like() {
                            let ir_ty = self.builder.func.dfg.value_type(s);
                            let zero = emit_int_const(self.builder, ir_ty, 0);
                            let (res, ovf) = if ir_ty == types::I128 {
                                ssub_overflow_i128(self.builder, zero, s)
                            } else if ty.is_unsigned() {
                                self.builder.ins().usub_overflow(zero, s)
                            } else {
                                self.builder.ins().ssub_overflow(zero, s)
                            };
                            self.emit_overflow_trap(ovf)?;
                            Ok((ty, ClVal::Scalar(res)))
                        } else {
                            Err(format!("cannot negate type `{ty:?}`"))
                        }
                    }
                    UnOp::Not => {
                        if ty == ClType::Bool {
                            Ok((
                                ClType::Bool,
                                ClVal::Scalar(self.builder.ins().bxor_imm_s(s, 1)),
                            ))
                        } else if ty.is_int_like() {
                            Ok((ty, ClVal::Scalar(self.builder.ins().bnot(s))))
                        } else {
                            Err(format!("cannot apply `!` to type `{ty:?}`"))
                        }
                    }
                    #[allow(unreachable_patterns)]
                    _ => Err(format!("unsupported unary op `{op:?}` in Cranelift backend")),
                }
            }
            Expr::Binary { op, lhs, rhs, .. } => {
                let proven = self.proven_no_overflow.contains(&no_overflow_key(expr));
                self.lower_binary(*op, lhs, rhs, hint, proven)
            }
            Expr::Call { callee, args, .. } => self.lower_call(callee, args, hint),
            Expr::MethodCall {
                receiver,
                method,
                args,
                ..
            } => self.lower_method_call(receiver, method, args),
            Expr::Index { base, index, .. } => {
                let (base_ty, base_val) = self.lower_expr(base, None)?;
                let elem_ty = match base_ty {
                    ClType::Array(et) => *et,
                    other => {
                        return Err(format!(
                            "cannot index into non-Array type `{other:?}` in Cranelift backend"
                        ));
                    }
                };
                let arr_ptr = base_val.as_scalar()?;
                let (idx_ty, idx_val) = self.lower_expr(index, Some(&ClType::Int))?;
                let loaded = self.emit_array_load(arr_ptr, idx_val.as_scalar()?, &idx_ty, &elem_ty)?;
                Ok((elem_ty, loaded))
            }
            Expr::Tuple(elems, _) => {
                let hint_elems = match hint {
                    Some(ClType::Tuple(ts)) if ts.len() == elems.len() => Some(ts.as_slice()),
                    _ => None,
                };
                let mut tys = Vec::with_capacity(elems.len());
                let mut vals = Vec::with_capacity(elems.len());
                for (i, e) in elems.iter().enumerate() {
                    let eh = hint_elems.map(|ts| &ts[i]);
                    let (t, v) = self.lower_expr(e, eh)?;
                    tys.push(t);
                    vals.push(v);
                }
                Ok((ClType::Tuple(tys), ClVal::Tuple(vals)))
            }
            Expr::Field { base, field, .. } => {
                let (base_ty, base_val) = self.lower_expr(base, None)?;
                match (base_ty, base_val) {
                    (ClType::Tuple(ts), ClVal::Tuple(vs)) => {
                        let idx: usize = field.parse().map_err(|_| {
                            format!("invalid tuple field `.{field}` in Cranelift backend")
                        })?;
                        if idx >= ts.len() || idx >= vs.len() {
                            return Err(format!(
                                "tuple field `.{idx}` out of bounds (len {})",
                                ts.len()
                            ));
                        }
                        Ok((ts[idx].clone(), vs[idx].clone()))
                    }
                    (
                        ClType::Nominal { name, shape: Shape::Struct(names), layout },
                        ClVal::Tuple(vs),
                    ) => {
                        let idx = names
                            .iter()
                            .position(|n| n == field)
                            .ok_or_else(|| format!("struct `{name}` has no field `{field}`"))?;
                        Ok((layout[idx].clone(), vs[idx].clone()))
                    }
                    (other, _) => Err(format!(
                        "unsupported field access `.{field}` on `{other:?}` in Cranelift backend"
                    )),
                }
            }
            Expr::ArrayLit(elems, _) => {
                let elem_hint = match hint {
                    Some(ClType::Array(et)) => Some((**et).clone()),
                    _ => None,
                };
                let mut lowered = Vec::with_capacity(elems.len());
                let mut elem_ty = elem_hint.clone();
                for e in elems {
                    let (t, v) = self.lower_expr(e, elem_ty.as_ref())?;
                    if elem_ty.is_none() {
                        elem_ty = Some(t.clone());
                    }
                    let target = elem_ty.clone().unwrap_or(ClType::Int);
                    let cv = self.coerce_val(v, &t, &target)?;
                    lowered.push(cv);
                }
                let final_elem_ty = elem_ty.unwrap_or(ClType::Int);
                let len_val = self.builder.ins().iconst(types::I64, elems.len() as i64);
                let esz_val = self
                    .builder
                    .ins()
                    .iconst(types::I64, final_elem_ty.elem_size_bytes(self.int_width));
                let alloc_id = self.runtime.array_alloc(self.module)?;
                let alloc_ref = self.module.declare_func_in_func(alloc_id, self.builder.func);
                let call = self.builder.ins().call(alloc_ref, &[len_val, esz_val]);
                let arr_ptr = self.builder.inst_results(call)[0];
                for (i, val) in lowered.into_iter().enumerate() {
                    let idx_v = self.builder.ins().iconst(types::I64, i as i64);
                    self.emit_array_store_unchecked(arr_ptr, idx_v, &final_elem_ty, &val)?;
                }
                Ok((
                    ClType::Array(Box::new(final_elem_ty)),
                    ClVal::Scalar(arr_ptr),
                ))
            }
            Expr::Region { body, .. } | Expr::Block(body) => {
                match self.lower_block(body, hint)? {
                    Some(pair) => Ok(pair),
                    None => Ok((ClType::Unit, ClVal::Unit)),
                }
            }
            Expr::Provide { .. } => Err(
                "effect handler `provide` expressions are not lowered by the Cranelift compute backend"
                    .to_string(),
            ),
            other => Err(format!(
                "unsupported expression `{other:?}` in Cranelift backend"
            )),
        }
    }

    fn is_enum_path(&self, path: &str) -> bool {
        path.rsplit_once("::")
            .is_some_and(|(owner, _)| self.decls.enums.contains_key(owner))
    }

    /// The struct or enum `name`, with type arguments taken from `hint` when it is generic.
    fn nominal_type(&self, name: &str, hint: Option<&ClType>) -> Result<ClType, String> {
        match hint {
            Some(h @ ClType::Nominal { name: n, .. }) if n == name => Ok(h.clone()),
            _ => self.decls.nominal(name, &[], &mut Vec::new()),
        }
    }

    /// `Enum::Variant` or `Enum::Variant(args)`: the tag, this variant's fields, and defaults
    /// for every other variant's fields.
    fn lower_enum_ctor(
        &mut self,
        path: &str,
        args: &[Expr],
        hint: Option<&ClType>,
    ) -> Result<(ClType, ClVal), String> {
        let (owner, variant) = path.rsplit_once("::").expect("checked by is_enum_path");
        let ty = self.nominal_type(owner, hint)?;
        let ClType::Nominal { shape: Shape::Enum(arms), layout, .. } = &ty else {
            return Err(format!("`{owner}` is not an enum"));
        };
        let (tag, arm) = arms
            .iter()
            .enumerate()
            .find(|(_, a)| a.name == variant)
            .ok_or_else(|| format!("enum `{owner}` has no variant `{variant}`"))?;
        if arm.arity != args.len() {
            return Err(format!("`{path}` takes {} argument(s), got {}", arm.arity, args.len()));
        }
        let mut vals = Vec::with_capacity(layout.len());
        for t in layout {
            vals.push(self.emit_default_val(t)?);
        }
        vals[0] = ClVal::Scalar(self.builder.ins().iconst(types::I64, tag as i64));
        for (i, arg) in args.iter().enumerate() {
            let slot_ty = &layout[arm.first + i];
            let (t, v) = self.lower_expr(arg, Some(slot_ty))?;
            vals[arm.first + i] = self.coerce_val(v, &t, slot_ty)?;
        }
        Ok((ty, ClVal::Tuple(vals)))
    }

    /// Emits the test for `pat` against `val`, recording the variables it binds. Returns `None`
    /// when the pattern always matches. Sub-tests read only scalars already in hand, so
    /// evaluating them for an inactive enum variant is harmless.
    fn pattern_test(
        &mut self,
        pat: &Pattern,
        ty: &ClType,
        val: &ClVal,
        binds: &mut Vec<(String, ClType, ClVal)>,
    ) -> Result<Option<Value>, String> {
        let mismatch = || format!("pattern `{pat:?}` does not fit a value of type `{ty:?}`");
        let mut conds: Vec<Value> = Vec::new();
        match pat {
            Pattern::Wildcard(_) | Pattern::Unit(_) => {}
            Pattern::Var(name, _) => {
                if name != "_" {
                    binds.push((name.clone(), ty.clone(), val.clone()));
                }
            }
            Pattern::Int(n, _) => {
                let scalar = val.as_scalar()?;
                let ir_ty = ty.ir_scalar_type(self.ptr_ty, self.int_width)?;
                conds.push(if int_fits(*n, ty, self.int_width) {
                    let want = emit_int_const(self.builder, ir_ty, *n);
                    self.builder.ins().icmp(IntCC::Equal, scalar, want)
                } else {
                    self.builder.ins().iconst(types::I8, 0)
                });
            }
            Pattern::Bool(b, _) => {
                let scalar = val.as_scalar()?;
                conds.push(self.builder.ins().icmp_imm_u(IntCC::Equal, scalar, i64::from(*b)));
            }
            Pattern::Tuple(pats, _) => {
                let (ClType::Tuple(ts), ClVal::Tuple(vs)) = (ty, val) else {
                    return Err(mismatch());
                };
                if ts.len() != pats.len() {
                    return Err(mismatch());
                }
                for ((p, t), v) in pats.iter().zip(ts).zip(vs) {
                    conds.extend(self.pattern_test(p, t, v, binds)?);
                }
            }
            Pattern::Struct { fields, .. } => {
                let (ClType::Nominal { shape: Shape::Struct(names), layout, .. }, ClVal::Tuple(vs)) =
                    (ty, val)
                else {
                    return Err(mismatch());
                };
                for (fname, p) in fields {
                    let idx = names.iter().position(|n| n == fname).ok_or_else(mismatch)?;
                    conds.extend(self.pattern_test(p, &layout[idx], &vs[idx], binds)?);
                }
            }
            Pattern::Enum { variant, fields, .. } => {
                let (ClType::Nominal { shape: Shape::Enum(arms), layout, .. }, ClVal::Tuple(vs)) =
                    (ty, val)
                else {
                    return Err(mismatch());
                };
                let (tag, arm) = arms
                    .iter()
                    .enumerate()
                    .find(|(_, a)| a.name == *variant)
                    .ok_or_else(mismatch)?;
                if arm.arity != fields.len() {
                    return Err(mismatch());
                }
                let have = vs[0].as_scalar()?;
                conds.push(self.builder.ins().icmp_imm_u(IntCC::Equal, have, tag as i64));
                for (i, p) in fields.iter().enumerate() {
                    conds.extend(self.pattern_test(p, &layout[arm.first + i], &vs[arm.first + i], binds)?);
                }
            }
        }
        Ok(conds.into_iter().reduce(|a, b| self.builder.ins().band(a, b)))
    }

    /// `match`: arms are tried in order; each arm's value flows to a merge block. The checker
    /// has proved the arms exhaustive, so falling past the last one is unreachable.
    fn lower_match(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        hint: Option<&ClType>,
    ) -> Result<(ClType, ClVal), String> {
        let (s_ty, s_val) = self.lower_expr(scrutinee, None)?;
        let merge = self.builder.create_block();
        let mut merged_ty: Option<ClType> = hint.cloned();
        let mut merge_has_params = false;
        let mut any_falls = false;

        for arm in arms {
            let mut binds = Vec::new();
            let test = self.pattern_test(&arm.pattern, &s_ty, &s_val, &mut binds)?;
            let body_blk = self.builder.create_block();
            let next_blk = self.builder.create_block();
            match test {
                Some(cond) => self.builder.ins().brif(cond, body_blk, &[], next_blk, &[]),
                None => self.builder.ins().jump(body_blk, &[]),
            };
            self.builder.seal_block(body_blk);
            self.builder.switch_to_block(body_blk);
            self.terminated = false;
            self.push_scope();
            for (name, ty, val) in binds {
                self.declare_binding(&name, ty, &val)?;
            }
            if let Some(guard) = &arm.guard {
                let (g_ty, g_val) = self.lower_expr(guard, Some(&ClType::Bool))?;
                let g = self.coerce_to_bool(g_val.as_scalar()?, &g_ty)?;
                let guarded = self.builder.create_block();
                self.builder.ins().brif(g, guarded, &[], next_blk, &[]);
                self.builder.seal_block(guarded);
                self.builder.switch_to_block(guarded);
            }
            let (b_ty, b_val) = self.lower_expr(&arm.body, merged_ty.as_ref())?;
            if !self.terminated {
                any_falls = true;
                let target = merged_ty.get_or_insert_with(|| b_ty.clone()).clone();
                if !merge_has_params {
                    let mut flat_tys = Vec::new();
                    target.flatten_ir_types(self.ptr_ty, self.int_width, &mut flat_tys);
                    for ir_ty in flat_tys {
                        self.builder.append_block_param(merge, ir_ty);
                    }
                    merge_has_params = true;
                }
                let coerced = self.coerce_val(b_val, &b_ty, &target)?;
                let mut flat = Vec::new();
                coerced.flatten_values(&mut flat);
                let args: Vec<BlockArg> = flat.into_iter().map(BlockArg::Value).collect();
                self.builder.ins().jump(merge, &args);
            }
            self.pop_scope();
            self.builder.seal_block(next_blk);
            self.builder.switch_to_block(next_blk);
            self.terminated = false;
        }
        self.builder.ins().trap(TrapCode::unwrap_user(1));

        self.builder.seal_block(merge);
        if !any_falls {
            self.terminated = true;
            return Ok((ClType::Unit, ClVal::Unit));
        }
        self.builder.switch_to_block(merge);
        self.terminated = false;
        let res_ty = merged_ty.unwrap_or(ClType::Unit);
        let params: Vec<Value> = self.builder.block_params(merge).to_vec();
        let merged = ClVal::unflatten(&res_ty, &params, &mut 0)?;
        Ok((res_ty, merged))
    }

    fn lower_binary(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        hint: Option<&ClType>,
        proven_no_overflow: bool,
    ) -> Result<(ClType, ClVal), String> {
        // Short-circuit boolean operators (`&&`, `||`, `=>`).
        match op {
            BinOp::And => {
                let (lt, lv) = self.lower_expr(lhs, Some(&ClType::Bool))?;
                let l_i8 = self.coerce_to_bool(lv.as_scalar()?, &lt)?;
                let rhs_blk = self.builder.create_block();
                let merge_blk = self.builder.create_block();
                self.builder.append_block_param(merge_blk, types::I8);
                let zero = self.builder.ins().iconst(types::I8, 0);
                self.builder
                    .ins()
                    .brif(l_i8, rhs_blk, &[], merge_blk, &[BlockArg::Value(zero)]);
                self.builder.seal_block(rhs_blk);

                self.builder.switch_to_block(rhs_blk);
                self.terminated = false;
                let (rt, rv) = self.lower_expr(rhs, Some(&ClType::Bool))?;
                let r_i8 = self.coerce_to_bool(rv.as_scalar()?, &rt)?;
                self.builder
                    .ins()
                    .jump(merge_blk, &[BlockArg::Value(r_i8)]);
                self.builder.seal_block(merge_blk);

                self.builder.switch_to_block(merge_blk);
                self.terminated = false;
                let res = self.builder.block_params(merge_blk)[0];
                return Ok((ClType::Bool, ClVal::Scalar(res)));
            }
            BinOp::Or => {
                let (lt, lv) = self.lower_expr(lhs, Some(&ClType::Bool))?;
                let l_i8 = self.coerce_to_bool(lv.as_scalar()?, &lt)?;
                let rhs_blk = self.builder.create_block();
                let merge_blk = self.builder.create_block();
                self.builder.append_block_param(merge_blk, types::I8);
                let one = self.builder.ins().iconst(types::I8, 1);
                self.builder
                    .ins()
                    .brif(l_i8, merge_blk, &[BlockArg::Value(one)], rhs_blk, &[]);
                self.builder.seal_block(rhs_blk);

                self.builder.switch_to_block(rhs_blk);
                self.terminated = false;
                let (rt, rv) = self.lower_expr(rhs, Some(&ClType::Bool))?;
                let r_i8 = self.coerce_to_bool(rv.as_scalar()?, &rt)?;
                self.builder
                    .ins()
                    .jump(merge_blk, &[BlockArg::Value(r_i8)]);
                self.builder.seal_block(merge_blk);

                self.builder.switch_to_block(merge_blk);
                self.terminated = false;
                let res = self.builder.block_params(merge_blk)[0];
                return Ok((ClType::Bool, ClVal::Scalar(res)));
            }
            BinOp::Implies => {
                let (lt, lv) = self.lower_expr(lhs, Some(&ClType::Bool))?;
                let l_i8 = self.coerce_to_bool(lv.as_scalar()?, &lt)?;
                let not_l = self.builder.ins().bxor_imm_s(l_i8, 1);
                let (rt, rv) = self.lower_expr(rhs, Some(&ClType::Bool))?;
                let r_i8 = self.coerce_to_bool(rv.as_scalar()?, &rt)?;
                let res = self.builder.ins().bor(not_l, r_i8);
                return Ok((ClType::Bool, ClVal::Scalar(res)));
            }
            _ => {}
        }

        let op_hint = match op {
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => None,
            // An operand may be too large for a narrow type that the result fits.
            _ => hint.filter(|t| matches!(t, ClType::Int | ClType::U64 | ClType::Float)),
        };

        // When `lhs` is a pure integer literal (e.g., `0 < big` where `big: U64`), lower `rhs`
        // first so the literal inherits `rhs`'s exact integer width & signedness!
        let (lt, lv, rt, rv) = if matches!(lhs, Expr::Int(..)) && !matches!(rhs, Expr::Int(..)) {
            let (rt, rv) = self.lower_expr(rhs, op_hint)?;
            let lhs_hint = if matches!(op, BinOp::Shl | BinOp::Shr) {
                op_hint
            } else if rt.is_int_like() || rt == ClType::Float || rt == ClType::Bool {
                Some(&rt)
            } else {
                op_hint
            };
            let (lt, lv) = self.lower_expr(lhs, lhs_hint)?;
            (lt, lv, rt, rv)
        } else {
            let (lt, lv) = self.lower_expr(lhs, op_hint)?;
            let rhs_hint = if lt.is_int_like() || lt == ClType::Float || lt == ClType::Bool {
                Some(&lt)
            } else {
                op_hint
            };
            let (rt, rv) = self.lower_expr(rhs, rhs_hint)?;
            (lt, lv, rt, rv)
        };

        let l_s = lv.as_scalar()?;
        let r_s = rv.as_scalar()?;

        // Floating-point arithmetic and comparisons.
        if lt == ClType::Float || rt == ClType::Float {
            let lf = self.coerce_to_f64(l_s, &lt)?;
            let rf = self.coerce_to_f64(r_s, &rt)?;
            return match op {
                BinOp::Add => Ok((ClType::Float, ClVal::Scalar(self.builder.ins().fadd(lf, rf)))),
                BinOp::Sub => Ok((ClType::Float, ClVal::Scalar(self.builder.ins().fsub(lf, rf)))),
                BinOp::Mul => Ok((ClType::Float, ClVal::Scalar(self.builder.ins().fmul(lf, rf)))),
                BinOp::Div => Ok((ClType::Float, ClVal::Scalar(self.builder.ins().fdiv(lf, rf)))),
                BinOp::Eq => Ok((
                    ClType::Bool,
                    ClVal::Scalar(self.builder.ins().fcmp(FloatCC::Equal, lf, rf)),
                )),
                BinOp::Ne => Ok((
                    ClType::Bool,
                    ClVal::Scalar(self.builder.ins().fcmp(FloatCC::NotEqual, lf, rf)),
                )),
                BinOp::Lt => Ok((
                    ClType::Bool,
                    ClVal::Scalar(self.builder.ins().fcmp(FloatCC::LessThan, lf, rf)),
                )),
                BinOp::Le => Ok((
                    ClType::Bool,
                    ClVal::Scalar(self.builder.ins().fcmp(FloatCC::LessThanOrEqual, lf, rf)),
                )),
                BinOp::Gt => Ok((
                    ClType::Bool,
                    ClVal::Scalar(self.builder.ins().fcmp(FloatCC::GreaterThan, lf, rf)),
                )),
                BinOp::Ge => Ok((
                    ClType::Bool,
                    ClVal::Scalar(self.builder.ins().fcmp(FloatCC::GreaterThanOrEqual, lf, rf)),
                )),
                _ => Err(format!("unsupported float binary op `{op:?}`")),
            };
        }

        // Boolean equality / inequality.
        if lt == ClType::Bool && rt == ClType::Bool {
            return match op {
                BinOp::Eq => Ok((
                    ClType::Bool,
                    ClVal::Scalar(self.builder.ins().icmp(IntCC::Equal, l_s, r_s)),
                )),
                BinOp::Ne => Ok((
                    ClType::Bool,
                    ClVal::Scalar(self.builder.ins().icmp(IntCC::NotEqual, l_s, r_s)),
                )),
                _ => Err(format!("unsupported bool binary op `{op:?}`")),
            };
        }

        if !lt.is_int_like() || !rt.is_int_like() {
            return Err(format!("expected integer operands, got `{lt:?}` and `{rt:?}`"));
        }
        if lt == rt {
            return self.lower_int_op(op, l_s, r_s, lt, proven_no_overflow);
        }
        self.lower_mixed_int_op(op, l_s, &lt, r_s, &rt)
    }

    /// An operation on integers of two types. It is computed in a type that holds every value of
    /// both, so no operand loses bits. Arithmetic then traps if its result does not fit.
    fn lower_mixed_int_op(
        &mut self,
        op: BinOp,
        l: Value,
        lt: &ClType,
        r: Value,
        rt: &ClType,
    ) -> Result<(ClType, ClVal), String> {
        let int_width = self.int_width;
        // No 64-bit type holds both `Int` and `U64`.
        if matches!(lt, ClType::U64) || matches!(rt, ClType::U64) {
            self.int_width = IntWidth::I128;
        }
        let l = self.extend_to_int(l, lt);
        let r = self.extend_to_int(r, rt);
        let exact = self.lower_int_op(op, l, r, ClType::Int, false);
        self.int_width = int_width;
        let (ty, val) = exact?;
        if ty == ClType::Bool {
            return Ok((ty, val));
        }
        let is_shift = matches!(op, BinOp::Shl | BinOp::Shr);
        let result = if *lt == ClType::Int && !is_shift { rt } else { lt };
        let exact = val.as_scalar()?;
        let exact_ty = self.builder.func.dfg.value_type(exact);
        let result_ty = result.ir_scalar_type(self.ptr_ty, int_width)?;
        if result_ty == exact_ty {
            return Ok((result.clone(), ClVal::Scalar(exact)));
        }
        let narrow = self.builder.ins().ireduce(result_ty, exact);
        let back = if result.is_unsigned() {
            self.builder.ins().uextend(exact_ty, narrow)
        } else {
            self.builder.ins().sextend(exact_ty, narrow)
        };
        let lost = self.builder.ins().icmp(IntCC::NotEqual, back, exact);
        self.emit_overflow_trap(lost)?;
        Ok((result.clone(), ClVal::Scalar(narrow)))
    }

    fn extend_to_int(&mut self, val: Value, from: &ClType) -> Value {
        let to = self.int_ir_ty();
        if self.builder.func.dfg.value_type(val) == to {
            val
        } else if from.is_unsigned() {
            self.builder.ins().uextend(to, val)
        } else {
            self.builder.ins().sextend(to, val)
        }
    }

    /// An operation on two integers of type `common`.
    fn lower_int_op(
        &mut self,
        op: BinOp,
        li: Value,
        ri: Value,
        common: ClType,
        proven_no_overflow: bool,
    ) -> Result<(ClType, ClVal), String> {
        let unsigned = common.is_unsigned();
        match op {
            // `+`/`-`/`*` trap on overflow so compiled code agrees with `eval.rs` and the
            // mathematical-integer model `qme-smt` proves `assert`s against.
            // ...unless the checker kernel-proved this exact node stays in range.
            BinOp::Add if proven_no_overflow => {
                Ok((common, ClVal::Scalar(self.builder.ins().iadd(li, ri))))
            }
            BinOp::Sub if proven_no_overflow => {
                Ok((common, ClVal::Scalar(self.builder.ins().isub(li, ri))))
            }
            BinOp::Mul if proven_no_overflow => {
                Ok((common, ClVal::Scalar(self.builder.ins().imul(li, ri))))
            }
            BinOp::Add | BinOp::Sub | BinOp::Mul => {
                let common_ir_ty = common.ir_scalar_type(self.ptr_ty, self.int_width)?;
                let (res, ovf) = if common_ir_ty == types::I128 {
                    match op {
                        BinOp::Add => sadd_overflow_i128(self.builder, li, ri),
                        BinOp::Sub => ssub_overflow_i128(self.builder, li, ri),
                        _ => {
                            let (a_lo, a_hi) = self.builder.ins().isplit(li);
                            let (b_lo, b_hi) = self.builder.ins().isplit(ri);
                            let out_lo_slot = self.builder.create_sized_stack_slot(
                                StackSlotData::new(StackSlotKind::ExplicitSlot, 8, 3),
                            );
                            let out_hi_slot = self.builder.create_sized_stack_slot(
                                StackSlotData::new(StackSlotKind::ExplicitSlot, 8, 3),
                            );
                            let out_lo_ptr = self.builder.ins().stack_addr(self.ptr_ty, out_lo_slot, 0);
                            let out_hi_ptr = self.builder.ins().stack_addr(self.ptr_ty, out_hi_slot, 0);
                            let id = self.runtime.smul_i128_ovf(self.module)?;
                            let fref = self.module.declare_func_in_func(id, self.builder.func);
                            let call = self.builder.ins().call(
                                fref,
                                &[a_lo, a_hi, b_lo, b_hi, out_lo_ptr, out_hi_ptr],
                            );
                            let ovf = self.builder.inst_results(call)[0];
                            let r_lo = self.builder.ins().load(
                                types::I64,
                                MemFlagsData::trusted(),
                                out_lo_ptr,
                                0,
                            );
                            let r_hi = self.builder.ins().load(
                                types::I64,
                                MemFlagsData::trusted(),
                                out_hi_ptr,
                                0,
                            );
                            let prod = self.builder.ins().iconcat(r_lo, r_hi);
                            (prod, ovf)
                        }
                    }
                } else {
                    let ins = self.builder.ins();
                    match (op, unsigned) {
                        (BinOp::Add, false) => ins.sadd_overflow(li, ri),
                        (BinOp::Add, true) => ins.uadd_overflow(li, ri),
                        (BinOp::Sub, false) => ins.ssub_overflow(li, ri),
                        (BinOp::Sub, true) => ins.usub_overflow(li, ri),
                        (_, false) => ins.smul_overflow(li, ri),
                        (_, true) => ins.umul_overflow(li, ri),
                    }
                };
                self.emit_overflow_trap(ovf)?;
                Ok((common, ClVal::Scalar(res)))
            }
            BinOp::Div | BinOp::Rem => {
                self.emit_div_checks(li, ri, &common, unsigned)?;
                let common_ir_ty = common.ir_scalar_type(self.ptr_ty, self.int_width)?;
                let res = if common_ir_ty == types::I128 {
                    let (a_lo, a_hi) = self.builder.ins().isplit(li);
                    let (b_lo, b_hi) = self.builder.ins().isplit(ri);
                    let out_lo_slot = self.builder.create_sized_stack_slot(
                        StackSlotData::new(StackSlotKind::ExplicitSlot, 8, 3),
                    );
                    let out_hi_slot = self.builder.create_sized_stack_slot(
                        StackSlotData::new(StackSlotKind::ExplicitSlot, 8, 3),
                    );
                    let out_lo_ptr = self.builder.ins().stack_addr(self.ptr_ty, out_lo_slot, 0);
                    let out_hi_ptr = self.builder.ins().stack_addr(self.ptr_ty, out_hi_slot, 0);
                    let id = if matches!(op, BinOp::Div) {
                        self.runtime.sdiv_i128(self.module)?
                    } else {
                        self.runtime.srem_i128(self.module)?
                    };
                    let fref = self.module.declare_func_in_func(id, self.builder.func);
                    self.builder
                        .ins()
                        .call(fref, &[a_lo, a_hi, b_lo, b_hi, out_lo_ptr, out_hi_ptr]);
                    let r_lo = self.builder.ins().load(
                        types::I64,
                        MemFlagsData::trusted(),
                        out_lo_ptr,
                        0,
                    );
                    let r_hi = self.builder.ins().load(
                        types::I64,
                        MemFlagsData::trusted(),
                        out_hi_ptr,
                        0,
                    );
                    self.builder.ins().iconcat(r_lo, r_hi)
                } else {
                    match (op, unsigned) {
                        (BinOp::Div, true) => self.builder.ins().udiv(li, ri),
                        (BinOp::Div, false) => self.builder.ins().sdiv(li, ri),
                        (_, true) => self.builder.ins().urem(li, ri),
                        (_, false) => self.builder.ins().srem(li, ri),
                    }
                };
                Ok((common, ClVal::Scalar(res)))
            }
            BinOp::BitAnd => Ok((common, ClVal::Scalar(self.builder.ins().band(li, ri)))),
            BinOp::BitOr => Ok((common, ClVal::Scalar(self.builder.ins().bor(li, ri)))),
            BinOp::BitXor => Ok((common, ClVal::Scalar(self.builder.ins().bxor(li, ri)))),
            // `x << k` is `x * 2^k` and `x >> k` is floor division (as in `eval.rs` and the
            // solver). Machine shifts mask the amount and drop bits, so: a negative amount
            // traps, `<<` traps if any bit is lost, and `>>` past the width sign-fills.
            BinOp::Shl | BinOp::Shr if self.overflow_trap => {
                let ir_ty = self.builder.func.dfg.value_type(li);
                let bits = i64::from(ir_ty.bits());
                if !unsigned {
                    let neg = self.builder.ins().icmp_imm_s(IntCC::SignedLessThan, ri, 0);
                    self.emit_overflow_trap(neg)?;
                }
                let past = self.builder.ins().icmp_imm_s(IntCC::UnsignedGreaterThanOrEqual, ri, bits);
                if matches!(op, BinOp::Shl) {
                    self.emit_overflow_trap(past)?;
                    let res = self.builder.ins().ishl(li, ri);
                    let back = if unsigned {
                        self.builder.ins().ushr(res, ri)
                    } else {
                        self.builder.ins().sshr(res, ri)
                    };
                    let lost = self.builder.ins().icmp(IntCC::NotEqual, back, li);
                    self.emit_overflow_trap(lost)?;
                    Ok((common, ClVal::Scalar(res)))
                } else {
                    let (shifted, fill) = if unsigned {
                        (self.builder.ins().ushr(li, ri), self.builder.ins().iconst(ir_ty, 0))
                    } else {
                        (self.builder.ins().sshr(li, ri), self.builder.ins().sshr_imm_s(li, bits - 1))
                    };
                    let res = self.builder.ins().select(past, fill, shifted);
                    Ok((common, ClVal::Scalar(res)))
                }
            }
            BinOp::Shl => Ok((common, ClVal::Scalar(self.builder.ins().ishl(li, ri)))),
            BinOp::Shr => {
                let res = if unsigned {
                    self.builder.ins().ushr(li, ri)
                } else {
                    self.builder.ins().sshr(li, ri)
                };
                Ok((common, ClVal::Scalar(res)))
            }
            BinOp::Eq => Ok((
                ClType::Bool,
                ClVal::Scalar(self.builder.ins().icmp(IntCC::Equal, li, ri)),
            )),
            BinOp::Ne => Ok((
                ClType::Bool,
                ClVal::Scalar(self.builder.ins().icmp(IntCC::NotEqual, li, ri)),
            )),
            BinOp::Lt => {
                let cc = if unsigned {
                    IntCC::UnsignedLessThan
                } else {
                    IntCC::SignedLessThan
                };
                Ok((
                    ClType::Bool,
                    ClVal::Scalar(self.builder.ins().icmp(cc, li, ri)),
                ))
            }
            BinOp::Le => {
                let cc = if unsigned {
                    IntCC::UnsignedLessThanOrEqual
                } else {
                    IntCC::SignedLessThanOrEqual
                };
                Ok((
                    ClType::Bool,
                    ClVal::Scalar(self.builder.ins().icmp(cc, li, ri)),
                ))
            }
            BinOp::Gt => {
                let cc = if unsigned {
                    IntCC::UnsignedGreaterThan
                } else {
                    IntCC::SignedGreaterThan
                };
                Ok((
                    ClType::Bool,
                    ClVal::Scalar(self.builder.ins().icmp(cc, li, ri)),
                ))
            }
            BinOp::Ge => {
                let cc = if unsigned {
                    IntCC::UnsignedGreaterThanOrEqual
                } else {
                    IntCC::SignedGreaterThanOrEqual
                };
                Ok((
                    ClType::Bool,
                    ClVal::Scalar(self.builder.ins().icmp(cc, li, ri)),
                ))
            }
            _ => Err(format!("unsupported binary op `{op:?}` in Cranelift backend")),
        }
    }

    fn emit_div_checks(
        &mut self,
        dividend: Value,
        divisor: Value,
        ty: &ClType,
        unsigned: bool,
    ) -> Result<(), String> {
        let ir_ty = ty.ir_scalar_type(self.ptr_ty, self.int_width)?;
        let zero = emit_int_const(self.builder, ir_ty, 0);
        let nonzero = self.builder.ins().icmp(IntCC::NotEqual, divisor, zero);
        let ok_blk = self.builder.create_block();
        let zero_blk = self.builder.create_block();
        self.builder
            .ins()
            .brif(nonzero, ok_blk, &[], zero_blk, &[]);
        self.builder.seal_block(zero_blk);
        self.builder.seal_block(ok_blk);

        self.builder.switch_to_block(zero_blk);
        let panic_id = self.runtime.div_zero_panic(self.module)?;
        let panic_ref = self.module.declare_func_in_func(panic_id, self.builder.func);
        self.builder.ins().call(panic_ref, &[]);
        self.builder.ins().trap(TrapCode::INTEGER_DIVISION_BY_ZERO);

        self.builder.switch_to_block(ok_blk);
        self.terminated = false;

        if !unsigned {
            let min_const: i128 = match ir_ty {
                types::I8 => i128::from(i8::MIN),
                types::I32 => i128::from(i32::MIN),
                types::I128 => i128::MIN,
                _ => i128::from(i64::MIN),
            };
            let min_val = emit_int_const(self.builder, ir_ty, min_const);
            let neg_one = emit_int_const(self.builder, ir_ty, -1);
            let is_min = self.builder.ins().icmp(IntCC::Equal, dividend, min_val);
            let is_neg1 = self.builder.ins().icmp(IntCC::Equal, divisor, neg_one);
            let is_ovf = self.builder.ins().band(is_min, is_neg1);
            let ovf_blk = self.builder.create_block();
            let safe_blk = self.builder.create_block();
            self.builder
                .ins()
                .brif(is_ovf, ovf_blk, &[], safe_blk, &[]);
            self.builder.seal_block(ovf_blk);
            self.builder.seal_block(safe_blk);

            self.builder.switch_to_block(ovf_blk);
            let ovf_id = self.runtime.div_overflow_panic(self.module)?;
            let ovf_ref = self.module.declare_func_in_func(ovf_id, self.builder.func);
            self.builder.ins().call(ovf_ref, &[]);
            self.builder.ins().trap(TrapCode::INTEGER_OVERFLOW);

            self.builder.switch_to_block(safe_blk);
            self.terminated = false;
        }
        Ok(())
    }

    /// Branches to a cold `qme_rt_int_overflow_panic` (exit 101) block when `ovf != 0`.
    fn emit_overflow_trap(&mut self, ovf: Value) -> Result<(), String> {
        if !self.overflow_trap {
            return Ok(());
        }
        self.emit_domain_trap(ovf)
    }

    /// Unconditionally branches to a cold `qme_rt_int_overflow_panic` (exit 101) block when
    /// `cond != 0`, ignoring `self.overflow_trap`. Used for intrinsic domain validation.
    fn emit_domain_trap(&mut self, cond: Value) -> Result<(), String> {
        let trap_blk = self.builder.create_block();
        let ok_blk = self.builder.create_block();
        self.builder.set_cold_block(trap_blk);
        self.builder.ins().brif(cond, trap_blk, &[], ok_blk, &[]);
        self.builder.seal_block(trap_blk);
        self.builder.seal_block(ok_blk);
        self.builder.switch_to_block(trap_blk);
        let id = self.runtime.int_overflow_panic(self.module)?;
        let fref = self.module.declare_func_in_func(id, self.builder.func);
        self.builder.ins().call(fref, &[]);
        self.builder.ins().trap(TrapCode::INTEGER_OVERFLOW);
        self.builder.switch_to_block(ok_blk);
        self.terminated = false;
        Ok(())
    }

    fn lower_call(
        &mut self,
        callee: &str,
        args: &[Expr],
        hint: Option<&ClType>,
    ) -> Result<(ClType, ClVal), String> {
        if self.is_enum_path(callee) {
            return self.lower_enum_ctor(callee, args, hint);
        }
        // Builtin intrinsics.
        match (callee, args.len()) {
            ("sqrt_f64", 1) => {
                let (t, v) = self.lower_expr(&args[0], Some(&ClType::Float))?;
                let f = self.coerce_to_f64(v.as_scalar()?, &t)?;
                return Ok((ClType::Float, ClVal::Scalar(self.builder.ins().sqrt(f))));
            }
            ("abs_f64", 1) => {
                let (t, v) = self.lower_expr(&args[0], Some(&ClType::Float))?;
                let f = self.coerce_to_f64(v.as_scalar()?, &t)?;
                return Ok((ClType::Float, ClVal::Scalar(self.builder.ins().fabs(f))));
            }
            ("int_to_float", 1) => {
                let (t, v) = self.lower_expr(&args[0], Some(&ClType::Int))?;
                let f = self.coerce_to_f64(v.as_scalar()?, &t)?;
                return Ok((ClType::Float, ClVal::Scalar(f)));
            }
            ("float_to_int", 1) => {
                let ir_ty = self.int_ir_ty();
                let (t, v) = self.lower_expr(&args[0], Some(&ClType::Float))?;
                let f = self.coerce_to_f64(v.as_scalar()?, &t)?;
                let i = self.builder.ins().fcvt_to_sint_sat(ir_ty, f);
                return Ok((ClType::Int, ClVal::Scalar(i)));
            }
            ("ct_eq", 2) => {
                let (at, av) = self.lower_expr(&args[0], None)?;
                let (bt, bv) = self.lower_expr(&args[1], Some(&at))?;
                if at != bt {
                    return Err(format!("`ct_eq` cannot compare `{at:?}` with `{bt:?}`"));
                }
                let diff = self.emit_ct_diff(&at, &av, &bv)?;
                let equal = self.builder.ins().icmp_imm_s(IntCC::Equal, diff, 0);
                return Ok((ClType::Bool, ClVal::Scalar(equal)));
            }
            ("declassify_ct", 1) => {
                return self.lower_expr(&args[0], hint);
            }
            ("Array::fill", 2) => {
                let (len_ty, len_val) = self.lower_expr(&args[0], Some(&ClType::Int))?;
                let len_s = len_val.as_scalar()?;
                if self.int_width == IntWidth::I128 && matches!(len_ty, ClType::Int) {
                    let zero = emit_int_const(self.builder, types::I128, 0);
                    let max_len = emit_int_const(self.builder, types::I128, i64::MAX as i128);
                    let len_neg = self.builder.ins().icmp(IntCC::SignedLessThan, len_s, zero);
                    let len_ovf = self
                        .builder
                        .ins()
                        .icmp(IntCC::SignedGreaterThan, len_s, max_len);
                    let len_bad = self.builder.ins().bor(len_neg, len_ovf);
                    self.emit_domain_trap(len_bad)?;
                }
                let len_i64 = self.coerce_to_i64(len_s, &len_ty)?;
                let elem_hint = match hint {
                    Some(ClType::Array(et)) => Some((**et).clone()),
                    _ => None,
                };
                let (init_ty, init_val) = self.lower_expr(&args[1], elem_hint.as_ref())?;
                let target_elem_ty = elem_hint.unwrap_or_else(|| init_ty.clone());
                let coerced_init = self.coerce_val(init_val, &init_ty, &target_elem_ty)?;
                if matches!(target_elem_ty, ClType::Tuple(_) | ClType::Nominal { .. }) {
                    // No runtime fill routine for aggregates: allocate, then store in a loop.
                    let esz = target_elem_ty.elem_size_bytes(self.int_width);
                    let esz_val = self.builder.ins().iconst(types::I64, esz);
                    let alloc_id = self.runtime.array_alloc(self.module)?;
                    let alloc_ref = self.module.declare_func_in_func(alloc_id, self.builder.func);
                    let call = self.builder.ins().call(alloc_ref, &[len_i64, esz_val]);
                    let ptr = self.builder.inst_results(call)[0];
                    let (head, body, done) = (
                        self.builder.create_block(),
                        self.builder.create_block(),
                        self.builder.create_block(),
                    );
                    self.builder.append_block_param(head, types::I64);
                    let zero = self.builder.ins().iconst(types::I64, 0);
                    self.builder.ins().jump(head, &[BlockArg::Value(zero)]);
                    self.builder.switch_to_block(head);
                    let i = self.builder.block_params(head)[0];
                    let more = self.builder.ins().icmp(IntCC::SignedLessThan, i, len_i64);
                    self.builder.ins().brif(more, body, &[], done, &[]);
                    self.builder.seal_block(body);
                    self.builder.seal_block(done);
                    self.builder.switch_to_block(body);
                    self.emit_array_store_unchecked(ptr, i, &target_elem_ty, &coerced_init)?;
                    let next = self.builder.ins().iadd_imm_s(i, 1);
                    self.builder.ins().jump(head, &[BlockArg::Value(next)]);
                    self.builder.seal_block(head);
                    self.builder.switch_to_block(done);
                    return Ok((ClType::Array(Box::new(target_elem_ty)), ClVal::Scalar(ptr)));
                }
                let init_s = coerced_init.as_scalar()?;

                let ptr = match target_elem_ty {
                    ClType::Int if self.int_width == IntWidth::I128 => {
                        let (lo, hi) = self.builder.ins().isplit(init_s);
                        let fill_id = self.runtime.array_fill_i128(self.module)?;
                        let fill_ref = self.module.declare_func_in_func(fill_id, self.builder.func);
                        let call = self.builder.ins().call(fill_ref, &[len_i64, lo, hi]);
                        self.builder.inst_results(call)[0]
                    }
                    ClType::Int | ClType::U64 => {
                        let fill_id = self.runtime.array_fill_i64(self.module)?;
                        let fill_ref = self.module.declare_func_in_func(fill_id, self.builder.func);
                        let call = self.builder.ins().call(fill_ref, &[len_i64, init_s]);
                        self.builder.inst_results(call)[0]
                    }
                    ClType::Float => {
                        let fill_id = self.runtime.array_fill_f64(self.module)?;
                        let fill_ref = self.module.declare_func_in_func(fill_id, self.builder.func);
                        let call = self.builder.ins().call(fill_ref, &[len_i64, init_s]);
                        self.builder.inst_results(call)[0]
                    }
                    ClType::U32 => {
                        let fill_id = self.runtime.array_fill_i32(self.module)?;
                        let fill_ref = self.module.declare_func_in_func(fill_id, self.builder.func);
                        let call = self.builder.ins().call(fill_ref, &[len_i64, init_s]);
                        self.builder.inst_results(call)[0]
                    }
                    ClType::Bool | ClType::U8 => {
                        let fill_id = self.runtime.array_fill_i8(self.module)?;
                        let fill_ref = self.module.declare_func_in_func(fill_id, self.builder.func);
                        let call = self.builder.ins().call(fill_ref, &[len_i64, init_s]);
                        self.builder.inst_results(call)[0]
                    }
                    ref other => {
                        return Err(format!(
                            "Array::fill unsupported element type `{other:?}`"
                        ));
                    }
                };
                return Ok((
                    ClType::Array(Box::new(target_elem_ty)),
                    ClVal::Scalar(ptr),
                ));
            }
            ("Array::len", 1) => {
                let (arr_ty, arr_val) = self.lower_expr(&args[0], None)?;
                if !matches!(arr_ty, ClType::Array(_)) {
                    return Err(format!("Array::len expected Array, got `{arr_ty:?}`"));
                }
                let ptr = arr_val.as_scalar()?;
                let len_i64 = self.builder.ins().load(
                    types::I64,
                    MemFlagsData::trusted().with_readonly(),
                    ptr,
                    0,
                );
                let len = self.extend_i64_to_int(len_i64);
                return Ok((ClType::Int, ClVal::Scalar(len)));
            }
            ("Array::clone", 1) => {
                let (arr_ty, arr_val) = self.lower_expr(&args[0], hint)?;
                if !matches!(arr_ty, ClType::Array(_)) {
                    return Err(format!("Array::clone expected Array, got `{arr_ty:?}`"));
                }
                let ptr = arr_val.as_scalar()?;
                let clone_id = self.runtime.array_clone(self.module)?;
                let clone_ref = self.module.declare_func_in_func(clone_id, self.builder.func);
                let call = self.builder.ins().call(clone_ref, &[ptr]);
                let cloned = self.builder.inst_results(call)[0];
                return Ok((arr_ty, ClVal::Scalar(cloned)));
            }
            ("carry_split", 2) => {
                let ir_ty = self.int_ir_ty();
                let (xt, xv) = self.lower_expr(&args[0], Some(&ClType::Int))?;
                let x = self.coerce_int(xv.as_scalar()?, &xt, &ClType::Int)?;
                let (wt, wv) = self.lower_expr(&args[1], Some(&ClType::Int))?;
                let w = self.coerce_int(wv.as_scalar()?, &wt, &ClType::Int)?;
                let one = emit_int_const(self.builder, ir_ty, 1);
                let shifted = self.builder.ins().ishl(one, w);
                let mask = self.builder.ins().isub(shifted, one);
                let lo = self.builder.ins().band(x, mask);
                let hi = self.builder.ins().sshr(x, w);
                return Ok((
                    ClType::Tuple(vec![ClType::Int, ClType::Int]),
                    ClVal::Tuple(vec![ClVal::Scalar(lo), ClVal::Scalar(hi)]),
                ));
            }
            ("carry_split_signed", 2) => {
                // Centered signed carry split matching `eval.rs` and `codegen_rust.rs`:
                // modulus = 1 << w, half = 1 << (w - 1).
                // Since modulus is a power of two, x.rem_euclid(modulus) == x & (modulus - 1)
                // and x.div_euclid(modulus) == x >> w (arithmetic shift right).
                let ir_ty = self.int_ir_ty();
                let (xt, xv) = self.lower_expr(&args[0], Some(&ClType::Int))?;
                let x = self.coerce_int(xv.as_scalar()?, &xt, &ClType::Int)?;
                let (wt, wv) = self.lower_expr(&args[1], Some(&ClType::Int))?;
                let w = self.coerce_int(wv.as_scalar()?, &wt, &ClType::Int)?;
                let one = emit_int_const(self.builder, ir_ty, 1);
                let max_w = emit_int_const(self.builder, ir_ty, (ir_ty.bits() as i128) - 2);
                let w_too_small = self.builder.ins().icmp(IntCC::SignedLessThan, w, one);
                let w_too_large = self
                    .builder
                    .ins()
                    .icmp(IntCC::SignedGreaterThanOrEqual, w, max_w);
                let w_bad = self.builder.ins().bor(w_too_small, w_too_large);
                self.emit_domain_trap(w_bad)?;
                let modulus = self.builder.ins().ishl(one, w);
                let w_minus_1 = self.builder.ins().isub(w, one);
                let half = self.builder.ins().ishl(one, w_minus_1);
                let mask = self.builder.ins().isub(modulus, one);
                let lo0 = self.builder.ins().band(x, mask);
                let hi0 = self.builder.ins().sshr(x, w);
                let need_adj = self.builder.ins().icmp(IntCC::SignedGreaterThan, lo0, half);
                let lo_adj = self.builder.ins().isub(lo0, modulus);
                let (hi_sum, hi_ovf) = if ir_ty == types::I128 {
                    sadd_overflow_i128(self.builder, hi0, one)
                } else {
                    self.builder.ins().sadd_overflow(hi0, one)
                };
                let hi_trap = self.builder.ins().band(need_adj, hi_ovf);
                self.emit_overflow_trap(hi_trap)?;
                let lo = self.builder.ins().select(need_adj, lo_adj, lo0);
                let hi = self.builder.ins().select(need_adj, hi_sum, hi0);
                return Ok((
                    ClType::Tuple(vec![ClType::Int, ClType::Int]),
                    ClVal::Tuple(vec![ClVal::Scalar(lo), ClVal::Scalar(hi)]),
                ));
            }
            _ => {}
        }

        // User-defined function call.
        let sig_info = self
            .fn_sigs
            .get(callee)
            .ok_or_else(|| format!("unknown function `{callee}` in Cranelift backend"))?
            .clone();
        if sig_info.param_tys.len() != args.len() {
            return Err(format!(
                "function `{callee}` expects {} arg(s), got {}",
                sig_info.param_tys.len(),
                args.len()
            ));
        }

        let mut flat_args = Vec::new();
        let mut sret_addr_and_layout: Option<(Value, Vec<Type>, Vec<i32>)> = None;
        if sig_info.uses_sret {
            let mut ret_flat = Vec::new();
            sig_info
                .ret_ty
                .flatten_ir_types(self.ptr_ty, self.int_width, &mut ret_flat);
            let (offsets, total_size) = layout_flat_types(&ret_flat);
            let align_shift = if ret_flat.iter().any(|t| t.bits() > 64) {
                4
            } else {
                3
            };
            let slot = self.builder.create_sized_stack_slot(StackSlotData::new(
                StackSlotKind::ExplicitSlot,
                total_size,
                align_shift,
            ));
            let addr = self.builder.ins().stack_addr(self.ptr_ty, slot, 0);
            flat_args.push(addr);
            sret_addr_and_layout = Some((addr, ret_flat, offsets));
        }
        let mut param_flat_vals = Vec::new();
        for (arg_expr, param_ty) in args.iter().zip(sig_info.param_tys.iter()) {
            let (at, av) = self.lower_expr(arg_expr, Some(param_ty))?;
            let coerced = self.coerce_val(av, &at, param_ty)?;
            coerced.flatten_values(&mut param_flat_vals);
        }
        let abi_param_vals = split_abi_values(self.builder, &param_flat_vals);
        flat_args.extend(abi_param_vals);

        let callee_ref = self
            .module
            .declare_func_in_func(sig_info.func_id, self.builder.func);
        let call = self.builder.ins().call(callee_ref, &flat_args);
        let results: Vec<Value> = if let Some((addr, ret_flat, offsets)) = sret_addr_and_layout {
            ret_flat
                .iter()
                .zip(offsets.iter())
                .map(|(&ir_ty, &off)| {
                    self.builder
                        .ins()
                        .load(ir_ty, MemFlagsData::trusted(), addr, off)
                })
                .collect()
        } else {
            let mut ret_flat_tys = Vec::new();
            sig_info
                .ret_ty
                .flatten_ir_types(self.ptr_ty, self.int_width, &mut ret_flat_tys);
            let abi_results = self.builder.inst_results(call).to_vec();
            join_abi_values(self.builder, &ret_flat_tys, &abi_results)?
        };
        let mut cursor = 0usize;
        let ret_val = ClVal::unflatten(&sig_info.ret_ty, &results, &mut cursor)?;
        Ok((sig_info.ret_ty, ret_val))
    }

    fn lower_method_call(
        &mut self,
        receiver: &Expr,
        method: &str,
        args: &[Expr],
    ) -> Result<(ClType, ClVal), String> {
        let (recv_ty, recv_val) = self.lower_expr(receiver, None)?;
        match (&recv_ty, method) {
            (ClType::Array(_), "len") if args.is_empty() => {
                let ptr = recv_val.as_scalar()?;
                let len_i64 = self.builder.ins().load(
                    types::I64,
                    MemFlagsData::trusted().with_readonly(),
                    ptr,
                    0,
                );
                let len = self.extend_i64_to_int(len_i64);
                Ok((ClType::Int, ClVal::Scalar(len)))
            }
            (ClType::Array(_), "borrow") => Ok((recv_ty, recv_val)),
            (ClType::Array(elem_ty), "get") if args.len() == 1 => {
                let ptr = recv_val.as_scalar()?;
                let (idx_ty, idx_val) = self.lower_expr(&args[0], Some(&ClType::Int))?;
                let loaded = self.emit_array_load(ptr, idx_val.as_scalar()?, &idx_ty, elem_ty)?;
                Ok(((**elem_ty).clone(), loaded))
            }
            (ClType::Array(elem_ty), "set_inplace") if args.len() == 2 => {
                let ptr = recv_val.as_scalar()?;
                let (idx_ty, idx_val) = self.lower_expr(&args[0], Some(&ClType::Int))?;
                let (val_ty, val) = self.lower_expr(&args[1], Some(elem_ty))?;
                let coerced = self.coerce_val(val, &val_ty, elem_ty)?;
                self.emit_array_store(
                    ptr,
                    idx_val.as_scalar()?,
                    &idx_ty,
                    elem_ty,
                    &coerced,
                )?;
                Ok((recv_ty, ClVal::Scalar(ptr)))
            }
            _ => Err(format!(
                "unsupported method `.{method}` on `{recv_ty:?}` in Cranelift backend"
            )),
        }
    }

    fn emit_bounds_check(
        &mut self,
        arr_ptr: Value,
        idx: Value,
        idx_ty: &ClType,
    ) -> Result<Value, String> {
        let len_i64 = self.builder.ins().load(
            types::I64,
            MemFlagsData::trusted().with_readonly(),
            arr_ptr,
            0,
        );
        let ir_ty = idx_ty.ir_scalar_type(self.ptr_ty, self.int_width)?;
        let (in_bounds, idx_i64) = if ir_ty == types::I128 {
            // Check full 128-bit range `0 <= idx < len` before narrowing to I64.
            let len_i128 = self.builder.ins().sextend(types::I128, len_i64);
            let ok = self
                .builder
                .ins()
                .icmp(IntCC::UnsignedLessThan, idx, len_i128);
            let reduced = self.builder.ins().ireduce(types::I64, idx);
            (ok, reduced)
        } else {
            let idx_i64 = self.coerce_to_i64(idx, idx_ty)?;
            // Single unsigned comparison verifies `0 <= idx < len` (negative indices wrap >= 2^63).
            let ok = self
                .builder
                .ins()
                .icmp(IntCC::UnsignedLessThan, idx_i64, len_i64);
            (ok, idx_i64)
        };
        let ok_blk = self.builder.create_block();
        let oob_blk = self.builder.create_block();
        self.builder
            .ins()
            .brif(in_bounds, ok_blk, &[], oob_blk, &[]);
        self.builder.seal_block(oob_blk);
        self.builder.seal_block(ok_blk);

        self.builder.switch_to_block(oob_blk);
        let panic_id = self.runtime.bounds_panic(self.module)?;
        let panic_ref = self.module.declare_func_in_func(panic_id, self.builder.func);
        self.builder.ins().call(panic_ref, &[idx_i64, len_i64]);
        self.builder.ins().trap(TrapCode::HEAP_OUT_OF_BOUNDS);

        self.builder.switch_to_block(ok_blk);
        self.terminated = false;
        Ok(idx_i64)
    }

    fn emit_array_elem_addr(
        &mut self,
        arr_ptr: Value,
        idx_i64: Value,
        elem_ty: &ClType,
    ) -> Value {
        let esz = elem_ty.elem_size_bytes(self.int_width);
        let byte_off = if esz == 1 {
            idx_i64
        } else {
            self.builder.ins().imul_imm_s(idx_i64, esz)
        };
        let data_ptr = self.builder.ins().iadd_imm_s(arr_ptr, 16);
        self.builder.ins().iadd(data_ptr, byte_off)
    }

    /// Loads element `idx` (bounds-checked). Aggregate elements are read field by field.
    fn emit_array_load(
        &mut self,
        arr_ptr: Value,
        idx: Value,
        idx_ty: &ClType,
        elem_ty: &ClType,
    ) -> Result<ClVal, String> {
        let idx_i64 = self.emit_bounds_check(arr_ptr, idx, idx_ty)?;
        self.emit_array_load_unchecked(arr_ptr, idx_i64, elem_ty)
    }

    fn emit_array_load_unchecked(
        &mut self,
        arr_ptr: Value,
        idx_i64: Value,
        elem_ty: &ClType,
    ) -> Result<ClVal, String> {
        let addr = self.emit_array_elem_addr(arr_ptr, idx_i64, elem_ty);
        let mut ir_tys = Vec::new();
        elem_ty.flatten_ir_types(self.ptr_ty, self.int_width, &mut ir_tys);
        let (offsets, _) = elem_ty.inline_layout(self.int_width);
        let loaded: Vec<Value> = ir_tys
            .into_iter()
            .zip(offsets)
            .map(|(ir_ty, off)| self.builder.ins().load(ir_ty, MemFlagsData::trusted(), addr, off))
            .collect();
        ClVal::unflatten(elem_ty, &loaded, &mut 0)
    }

    /// An `I64` that is zero exactly when `a` and `b` are equal. It branches on array lengths only.
    fn emit_ct_diff(&mut self, ty: &ClType, a: &ClVal, b: &ClVal) -> Result<Value, String> {
        match (ty, a, b) {
            (ClType::Tuple(tys), ClVal::Tuple(xs), ClVal::Tuple(ys)) => {
                let mut diff = self.builder.ins().iconst(types::I64, 0);
                for ((ty, x), y) in tys.iter().zip(xs).zip(ys) {
                    let d = self.emit_ct_diff(ty, x, y)?;
                    diff = self.builder.ins().bor(diff, d);
                }
                Ok(diff)
            }
            (ClType::Array(elem), ClVal::Scalar(x), ClVal::Scalar(y)) => {
                let (x, y) = (*x, *y);
                let flags = MemFlagsData::trusted().with_readonly();
                let len = self.builder.ins().load(types::I64, flags, x, 0);
                let other_len = self.builder.ins().load(types::I64, flags, y, 0);
                let (head, body, done) = (
                    self.builder.create_block(),
                    self.builder.create_block(),
                    self.builder.create_block(),
                );
                for block in [head, done] {
                    self.builder.append_block_param(block, types::I64);
                }
                self.builder.append_block_param(head, types::I64);
                let zero = self.builder.ins().iconst(types::I64, 0);
                let one = self.builder.ins().iconst(types::I64, 1);
                let same_len = self.builder.ins().icmp(IntCC::Equal, len, other_len);
                let start = [BlockArg::Value(zero), BlockArg::Value(zero)];
                self.builder.ins().brif(same_len, head, &start, done, &[BlockArg::Value(one)]);

                self.builder.switch_to_block(head);
                let (i, diff) =
                    (self.builder.block_params(head)[0], self.builder.block_params(head)[1]);
                let more = self.builder.ins().icmp(IntCC::SignedLessThan, i, len);
                self.builder.ins().brif(more, body, &[], done, &[BlockArg::Value(diff)]);
                self.builder.seal_block(body);
                self.builder.seal_block(done);

                self.builder.switch_to_block(body);
                let xi = self.emit_array_load_unchecked(x, i, elem)?;
                let yi = self.emit_array_load_unchecked(y, i, elem)?;
                let d = self.emit_ct_diff(elem, &xi, &yi)?;
                let diff = self.builder.ins().bor(diff, d);
                let next = self.builder.ins().iadd_imm_s(i, 1);
                self.builder.ins().jump(head, &[BlockArg::Value(next), BlockArg::Value(diff)]);
                self.builder.seal_block(head);
                self.builder.switch_to_block(done);
                Ok(self.builder.block_params(done)[0])
            }
            (_, ClVal::Scalar(x), ClVal::Scalar(y)) if ty.is_int_like() || *ty == ClType::Bool => {
                let differ = self.builder.ins().icmp(IntCC::NotEqual, *x, *y);
                Ok(self.builder.ins().uextend(types::I64, differ))
            }
            _ => Err(format!("`ct_eq` cannot compare `{ty:?}` in the Cranelift backend")),
        }
    }

    fn emit_array_store(
        &mut self,
        arr_ptr: Value,
        idx: Value,
        idx_ty: &ClType,
        elem_ty: &ClType,
        val: &ClVal,
    ) -> Result<(), String> {
        let idx_i64 = self.emit_bounds_check(arr_ptr, idx, idx_ty)?;
        self.emit_array_store_unchecked(arr_ptr, idx_i64, elem_ty, val)
    }

    fn emit_array_store_unchecked(
        &mut self,
        arr_ptr: Value,
        idx_i64: Value,
        elem_ty: &ClType,
        val: &ClVal,
    ) -> Result<(), String> {
        let addr = self.emit_array_elem_addr(arr_ptr, idx_i64, elem_ty);
        let mut flat = Vec::new();
        val.flatten_values(&mut flat);
        let (offsets, _) = elem_ty.inline_layout(self.int_width);
        if flat.len() != offsets.len() {
            return Err(format!("array element value does not fit `{elem_ty:?}`"));
        }
        for (v, off) in flat.into_iter().zip(offsets) {
            self.builder.ins().store(MemFlagsData::trusted(), v, addr, off);
        }
        Ok(())
    }

    fn coerce_val(&mut self, val: ClVal, from: &ClType, to: &ClType) -> Result<ClVal, String> {
        if from == to {
            return Ok(val);
        }
        match (from, to) {
            (a, b) if a.is_int_like() && b.is_int_like() => {
                let v = self.coerce_int(val.as_scalar()?, a, b)?;
                Ok(ClVal::Scalar(v))
            }
            (ClType::Tuple(fs), ClType::Tuple(ts)) if fs.len() == ts.len() => {
                let ClVal::Tuple(vs) = val else {
                    return Err("expected tuple value during coercion".to_string());
                };
                let mut out = Vec::with_capacity(vs.len());
                for ((v, f), t) in vs.into_iter().zip(fs.iter()).zip(ts.iter()) {
                    out.push(self.coerce_val(v, f, t)?);
                }
                Ok(ClVal::Tuple(out))
            }
            (ClType::Array(_), ClType::Array(_)) => Ok(val),
            _ => Err(format!(
                "cannot coerce Cranelift value from `{from:?}` to `{to:?}`"
            )),
        }
    }

    fn coerce_int(&mut self, val: Value, from: &ClType, to: &ClType) -> Result<Value, String> {
        let from_ty = from.ir_scalar_type(self.ptr_ty, self.int_width)?;
        let to_ty = to.ir_scalar_type(self.ptr_ty, self.int_width)?;
        if from_ty == to_ty {
            return Ok(val);
        }
        if to_ty.bits() > from_ty.bits() {
            if from.is_unsigned() {
                Ok(self.builder.ins().uextend(to_ty, val))
            } else {
                Ok(self.builder.ins().sextend(to_ty, val))
            }
        } else {
            Ok(self.builder.ins().ireduce(to_ty, val))
        }
    }

    fn coerce_to_i64(&mut self, val: Value, from: &ClType) -> Result<Value, String> {
        let from_ty = from.ir_scalar_type(self.ptr_ty, self.int_width)?;
        if from_ty == types::I64 {
            Ok(val)
        } else if from_ty.bits() > 64 {
            Ok(self.builder.ins().ireduce(types::I64, val))
        } else if from.is_unsigned() {
            Ok(self.builder.ins().uextend(types::I64, val))
        } else {
            Ok(self.builder.ins().sextend(types::I64, val))
        }
    }

    fn extend_i64_to_int(&mut self, val_i64: Value) -> Value {
        if self.int_width == IntWidth::I128 {
            self.builder.ins().sextend(types::I128, val_i64)
        } else {
            val_i64
        }
    }

    fn coerce_to_bool(&mut self, val: Value, from: &ClType) -> Result<Value, String> {
        if *from == ClType::Bool {
            return Ok(val);
        }
        if from.is_int_like() {
            let zero = emit_int_const(
                self.builder,
                from.ir_scalar_type(self.ptr_ty, self.int_width)?,
                0,
            );
            return Ok(self.builder.ins().icmp(IntCC::NotEqual, val, zero));
        }
        Err(format!("expected Bool condition, got `{from:?}`"))
    }

    fn coerce_to_f64(&mut self, val: Value, from: &ClType) -> Result<Value, String> {
        match from {
            ClType::Float => Ok(val),
            ClType::Int => Ok(self.builder.ins().fcvt_from_sint(types::F64, val)),
            ClType::U64 => Ok(self.builder.ins().fcvt_from_uint(types::F64, val)),
            ClType::U32 | ClType::U8 => {
                let wide = self.builder.ins().uextend(types::I64, val);
                Ok(self.builder.ins().fcvt_from_uint(types::F64, wide))
            }
            other => Err(format!("cannot convert `{other:?}` to Float")),
        }
    }
}

/// Resolves the common integer operand type, preserving unsignedness when an unsigned type
/// (`U64`/`U32`/`U8`) is combined with an untyped/default `Int` literal. Under `IntWidth::I128`,
/// mixing `U64` with `Int` (`I128`) widens `U64` to `I128` rather than truncating `I128`.
fn int_fits(n: i128, ty: &ClType, int_width: IntWidth) -> bool {
    match ty {
        ClType::U8 => u8::try_from(n).is_ok(),
        ClType::U32 => u32::try_from(n).is_ok(),
        ClType::U64 => u64::try_from(n).is_ok(),
        ClType::Int => int_width == IntWidth::I128 || i64::try_from(n).is_ok(),
        _ => false,
    }
}

// ============================================================================
// Exported `main() -> i32` Wrapper Emission
// ============================================================================

#[allow(clippy::too_many_arguments)]
fn emit_main_wrapper(
    module: &mut ObjectModule,
    ctx: &mut cranelift_codegen::Context,
    fb_ctx: &mut FunctionBuilderContext,
    runtime: &mut RuntimeImports,
    fn_sigs: &BTreeMap<String, FnSigInfo>,
    call_conv: CallConv,
    ptr_ty: Type,
    int_width: IntWidth,
    entry_name: &str,
) -> Result<(), String> {
    let entry_info = fn_sigs
        .get(entry_name)
        .ok_or_else(|| format!("entry function `{entry_name}` not found"))?
        .clone();
    if !entry_info.param_tys.is_empty() {
        return Err(format!(
            "entry function `{entry_name}` takes {} param(s); native executable requires 0 params",
            entry_info.param_tys.len()
        ));
    }

    let mut main_sig = Signature::new(call_conv);
    main_sig.returns.push(AbiParam::new(types::I32));
    let main_id = module
        .declare_function("main", Linkage::Export, &main_sig)
        .map_err(|e| format!("declare_function `main` failed: {e}"))?;

    ctx.func = Function::with_name_signature(
        cranelift_codegen::ir::UserFuncName::user(0, main_id.as_u32()),
        main_sig,
    );

    {
        let mut builder = FunctionBuilder::new(&mut ctx.func, fb_ctx);
        let entry_blk = builder.create_block();
        builder.switch_to_block(entry_blk);
        builder.seal_block(entry_blk);

        let callee_ref = module.declare_func_in_func(entry_info.func_id, builder.func);
        let results: Vec<Value> = if entry_info.uses_sret {
            let mut ret_flat = Vec::new();
            entry_info
                .ret_ty
                .flatten_ir_types(ptr_ty, int_width, &mut ret_flat);
            let (offsets, total_size) = layout_flat_types(&ret_flat);
            let align_shift = if ret_flat.iter().any(|t| t.bits() > 64) {
                4
            } else {
                3
            };
            let slot = builder.create_sized_stack_slot(StackSlotData::new(
                StackSlotKind::ExplicitSlot,
                total_size,
                align_shift,
            ));
            let addr = builder.ins().stack_addr(ptr_ty, slot, 0);
            builder.ins().call(callee_ref, &[addr]);
            ret_flat
                .iter()
                .zip(offsets.iter())
                .map(|(&ir_ty, &off)| {
                    builder
                        .ins()
                        .load(ir_ty, MemFlagsData::trusted(), addr, off)
                })
                .collect()
        } else {
            let call = builder.ins().call(callee_ref, &[]);
            let mut ret_flat_tys = Vec::new();
            entry_info
                .ret_ty
                .flatten_ir_types(ptr_ty, int_width, &mut ret_flat_tys);
            let abi_results = builder.inst_results(call).to_vec();
            join_abi_values(&mut builder, &ret_flat_tys, &abi_results)?
        };
        let mut cursor = 0usize;
        let ret_val = ClVal::unflatten(&entry_info.ret_ty, &results, &mut cursor)?;

        if entry_info.ret_ty != ClType::Unit {
            emit_print_value(
                &mut builder,
                module,
                runtime,
                ptr_ty,
                int_width,
                &entry_info.ret_ty,
                &ret_val,
            )?;
            let nl_id = runtime.print_nl(module)?;
            let nl_ref = module.declare_func_in_func(nl_id, builder.func);
            builder.ins().call(nl_ref, &[]);
        }

        let returns_arr = builder
            .ins()
            .iconst(types::I8, i64::from(entry_info.ret_ty.contains_array()));
        let finish_id = runtime.finish_main(module)?;
        let finish_ref = module.declare_func_in_func(finish_id, builder.func);
        builder.ins().call(finish_ref, &[returns_arr]);

        let zero = builder.ins().iconst(types::I32, 0);
        builder.ins().return_(&[zero]);
        builder.seal_all_blocks();
        builder.finalize(module.isa().frontend_config());
    }

    module
        .define_function(main_id, ctx)
        .map_err(|e| format!("cranelift define_function `main` failed: {e:?}"))?;
    module.clear_context(ctx);
    Ok(())
}

fn emit_print_value(
    builder: &mut FunctionBuilder<'_>,
    module: &mut ObjectModule,
    runtime: &mut RuntimeImports,
    _ptr_ty: Type,
    int_width: IntWidth,
    ty: &ClType,
    val: &ClVal,
) -> Result<(), String> {
    match (ty, val) {
        (ClType::Unit, _) => {
            let id = runtime.print_unit(module)?;
            let r = module.declare_func_in_func(id, builder.func);
            builder.ins().call(r, &[]);
            Ok(())
        }
        (ClType::Int, ClVal::Scalar(v)) => {
            if int_width == IntWidth::I128 {
                let (lo, hi) = builder.ins().isplit(*v);
                let id = runtime.print_i128(module)?;
                let r = module.declare_func_in_func(id, builder.func);
                builder.ins().call(r, &[lo, hi]);
            } else {
                let id = runtime.print_i64(module)?;
                let r = module.declare_func_in_func(id, builder.func);
                builder.ins().call(r, &[*v]);
            }
            Ok(())
        }
        (ClType::U64, ClVal::Scalar(v)) => {
            let id = runtime.print_u64(module)?;
            let r = module.declare_func_in_func(id, builder.func);
            builder.ins().call(r, &[*v]);
            Ok(())
        }
        (ClType::U32 | ClType::U8, ClVal::Scalar(v)) => {
            let wide = builder.ins().uextend(types::I64, *v);
            let id = runtime.print_u64(module)?;
            let r = module.declare_func_in_func(id, builder.func);
            builder.ins().call(r, &[wide]);
            Ok(())
        }
        (ClType::Float, ClVal::Scalar(v)) => {
            let id = runtime.print_f64(module)?;
            let r = module.declare_func_in_func(id, builder.func);
            builder.ins().call(r, &[*v]);
            Ok(())
        }
        (ClType::Bool, ClVal::Scalar(v)) => {
            let id = runtime.print_bool(module)?;
            let r = module.declare_func_in_func(id, builder.func);
            builder.ins().call(r, &[*v]);
            Ok(())
        }
        (ClType::Tuple(elem_tys), ClVal::Tuple(elem_vals)) => {
            let lp_id = runtime.print_lparen(module)?;
            let lp_ref = module.declare_func_in_func(lp_id, builder.func);
            builder.ins().call(lp_ref, &[]);
            for (i, (et, ev)) in elem_tys.iter().zip(elem_vals.iter()).enumerate() {
                if i > 0 {
                    let c_id = runtime.print_comma(module)?;
                    let c_ref = module.declare_func_in_func(c_id, builder.func);
                    builder.ins().call(c_ref, &[]);
                }
                emit_print_value(builder, module, runtime, _ptr_ty, int_width, et, ev)?;
            }
            let rp_id = runtime.print_rparen(module)?;
            let rp_ref = module.declare_func_in_func(rp_id, builder.func);
            builder.ins().call(rp_ref, &[]);
            Ok(())
        }
        (ClType::Array(_), ClVal::Scalar(ptr)) => {
            // Print array length as fallback when an entry fn returns an Array directly.
            let len = builder
                .ins()
                .load(types::I64, MemFlagsData::trusted().with_readonly(), *ptr, 0);
            let id = runtime.print_i64(module)?;
            let r = module.declare_func_in_func(id, builder.func);
            builder.ins().call(r, &[len]);
            Ok(())
        }
        _ => Err(format!("cannot print value of type `{ty:?}`")),
    }
}

// ============================================================================
// Helpers: Entry Selection, Grade-0 Counter, SHA-256
// ============================================================================

/// Selects a zero-argument entry function from a parsed program (shared by `compile` and `run`).
pub fn select_entry_fn<'a>(
    program: &'a Program,
    requested: Option<&str>,
) -> Result<&'a FnDecl, String> {
    let fns: Vec<&FnDecl> = program
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Fn(f) if !f.ret_ty.is_view() => Some(f),
            _ => None,
        })
        .collect();

    if let Some(name) = requested {
        let Some(found) = fns.iter().copied().find(|f| f.name == name) else {
            return Err(format!("entry function `{name}` not found"));
        };
        if !found.params.is_empty() {
            return Err(format!(
                "entry function `{name}` takes {} parameter(s); expected a zero-argument entry function",
                found.params.len()
            ));
        }
        return Ok(found);
    }

    if let Some(demo) = fns
        .iter()
        .copied()
        .find(|f| f.params.is_empty() && f.name.starts_with("demo_"))
    {
        return Ok(demo);
    }
    if let Some(main_fn) = fns
        .iter()
        .copied()
        .find(|f| f.params.is_empty() && f.name == "main")
    {
        return Ok(main_fn);
    }
    if let Some(first_zero) = fns.iter().copied().find(|f| f.params.is_empty()) {
        return Ok(first_zero);
    }

    Err(
        "no zero-argument `demo_*`, `main`, or entry function found; specify `--entry <fn_name>`"
            .to_string(),
    )
}

fn select_entry_fn_from_slice<'a>(
    fns: &'a [FnDecl],
    requested: Option<&str>,
) -> Result<&'a FnDecl, String> {
    if let Some(name) = requested {
        let Some(found) = fns.iter().find(|f| f.name == name) else {
            return Err(format!("entry function `{name}` not found"));
        };
        if !found.params.is_empty() {
            return Err(format!(
                "entry function `{name}` takes {} parameter(s); expected a zero-argument entry function",
                found.params.len()
            ));
        }
        return Ok(found);
    }

    if let Some(demo) = fns
        .iter()
        .find(|f| f.params.is_empty() && f.name.starts_with("demo_"))
    {
        return Ok(demo);
    }
    if let Some(main_fn) = fns
        .iter()
        .find(|f| f.params.is_empty() && f.name == "main")
    {
        return Ok(main_fn);
    }
    if let Some(first_zero) = fns.iter().find(|f| f.params.is_empty()) {
        return Ok(first_zero);
    }

    Err(
        "no zero-argument `demo_*`, `main`, or entry function found; specify `--entry <fn_name>`"
            .to_string(),
    )
}

fn count_grade0_in_program(program: &Program) -> usize {
    let mut count = 0usize;
    for item in &program.items {
        if let Item::Fn(f) = item {
            count += count_grade0_in_block(&f.body);
        }
    }
    count
}

fn count_grade0_in_block(block: &Block) -> usize {
    let mut count = 0usize;
    for stmt in &block.stmts {
        match stmt {
            Stmt::ObsBlock { .. } | Stmt::ProofBlock { .. } => {
                count += 1;
            }
            Stmt::Let {
                grade, ty, value, ..
            }
            | Stmt::LetTuple {
                grade, ty, value, ..
            } => {
                if grade.is_erased() || ty.as_ref().is_some_and(TypeExpr::is_view) {
                    count += 1;
                } else {
                    count += count_grade0_in_expr(value);
                }
            }
            Stmt::Assign { value, .. } | Stmt::Return { value, .. } => {
                count += count_grade0_in_expr(value);
            }
            Stmt::IndexAssign { index, value, .. } => {
                count += count_grade0_in_expr(index) + count_grade0_in_expr(value);
            }
            Stmt::Defer { cleanup, body, .. } => {
                count += count_grade0_in_expr(cleanup) + count_grade0_in_block(body);
            }
            Stmt::For {
                start, end, body, ..
            } => {
                count += count_grade0_in_expr(start)
                    + count_grade0_in_expr(end)
                    + count_grade0_in_block(body);
            }
            Stmt::While { cond, body, .. } => {
                count += count_grade0_in_expr(cond) + count_grade0_in_block(body);
            }
            Stmt::Loop { body, .. } => {
                count += count_grade0_in_block(body);
            }
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                count += count_grade0_in_expr(cond) + count_grade0_in_block(then_block);
                if let Some(eb) = else_block {
                    count += count_grade0_in_block(eb);
                }
            }
            Stmt::Expr { expr, .. } => {
                count += count_grade0_in_expr(expr);
            }
            _ => {}
        }
    }
    if let Some(tail) = &block.tail_expr {
        count += count_grade0_in_expr(tail);
    }
    count
}

fn count_grade0_in_expr(expr: &Expr) -> usize {
    match expr {
        Expr::ObsProbe { .. } | Expr::ObsDiagram { .. } | Expr::DefEq { .. } => 1,
        Expr::Binary { lhs, rhs, .. } => count_grade0_in_expr(lhs) + count_grade0_in_expr(rhs),
        Expr::Unary { operand, .. } => count_grade0_in_expr(operand),
        Expr::Call { args, .. } => args.iter().map(count_grade0_in_expr).sum(),
        Expr::MethodCall { receiver, args, .. } => {
            count_grade0_in_expr(receiver) + args.iter().map(count_grade0_in_expr).sum::<usize>()
        }
        Expr::Field { base, .. } => count_grade0_in_expr(base),
        Expr::Index { base, index, .. } => count_grade0_in_expr(base) + count_grade0_in_expr(index),
        Expr::Tuple(elems, _) | Expr::ArrayLit(elems, _) => {
            elems.iter().map(count_grade0_in_expr).sum()
        }
        Expr::Region { body, .. } | Expr::Block(body) => count_grade0_in_block(body),
        Expr::Provide { body, .. } => count_grade0_in_block(body),
        _ => 0,
    }
}

fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut out = String::with_capacity(64);
    for b in digest {
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}
