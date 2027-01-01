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
//! - **Zero-Leak Scope Reclamation**: frame- and loop-scoped allocation marks reclaim heap blocks
//!   on loop iteration exit and function return (`0 B` leaked): those not reachable, through
//!   any chain of arrays and cells, from a live variable, the result, or an older block.
//! - **Value Semantics for Arrays**: a block that may have two live references carries a `shared`
//!   bit and is copied before the next write to it (see `Liveness` and `FnLowerer::mark`).
//! - **Recursive Types & Generics**: a recursive `struct`/`enum` value is a pointer to an immutable
//!   heap cell; generic functions are instantiated per distinct set of type arguments.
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
use cranelift_module::{DataDescription, DataId, FuncId, Linkage, Module};
use cranelift_object::{ObjectBuilder, ObjectModule};
pub use qme_core::codegen_rust::IntWidth;
use qme_core::lang::ast::{
    BinOp, Block, EnumDecl, Expr, FnDecl, Item, MatchArm, Param, Pattern, Program, Span, Stmt,
    StructDecl, TypeExpr, TypeKind, UnOp,
};
use qme_core::lang::checker::{check_program, no_overflow_key};
use qme_core::lang::comptime::fold_comptime_program;
use qme_core::lang::eval::erase_fn_grade0;
use qme_core::lang::parser::parse_program;
use qme_core::modes::Uniqueness;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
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

/* Every heap block: an array, or the one-element cell behind a value of a recursive type.
 * `desc` is NULL for pointer-free elements, else { n, byte offsets of the n block pointers in an
 * element }. `shared` means more than one live reference may exist: copy before writing.
 * `pos` is the block's index in `g_allocs`; -1 marks a static cell, which is never freed. */
typedef struct {
    int64_t len;
    int32_t elem_size;
    int32_t shared;
    const int32_t* desc;
    int64_t pos;
} QmeBlock;

/* `newest` bounds the position of any block stored into this one after it was built (-1: none).
 * `end_bytes` is the running total of block sizes up to and including this one. */
typedef struct {
    QmeBlock* hdr;
    int64_t size;
    int64_t end_bytes;
    int64_t newest;
    int64_t link;
} QmeEntry;

typedef struct {
    int64_t mark;
    int64_t allocated;
} QmeSweep;

static QmeEntry* g_allocs = NULL;
static int64_t g_alloc_count = 0;
static size_t g_alloc_cap = 0;
static QmeBlock** g_dirty = NULL;
static size_t g_dirty_count = 0;
static size_t g_dirty_cap = 0;
static int64_t g_dirty_max = -1;
static int64_t g_dirty_bytes = 0;
static QmeSweep* g_sweeps = NULL;
static size_t g_sweep_count = 0;
static size_t g_sweep_cap = 0;
static int64_t g_total_bytes = 0;
static int64_t g_live_allocs = 0;
static int64_t g_live_bytes = 0;
static int64_t g_peak_live_bytes = 0;

static void* qme_rt_grow(void* buf, size_t count, size_t* cap, size_t item) {
    if (count < *cap) return buf;
    *cap = *cap == 0 ? 64 : *cap * 2;
    void* next = realloc(buf, *cap * item);
    if (!next) abort();
    return next;
}

static void qme_rt_track_push(QmeBlock* hdr, int64_t size) {
    g_allocs = (QmeEntry*)qme_rt_grow(g_allocs, (size_t)g_alloc_count, &g_alloc_cap, sizeof(QmeEntry));
    hdr->pos = g_alloc_count;
    hdr->shared = 0;
    g_live_allocs += 1;
    g_live_bytes += size;
    g_total_bytes += size;
    g_allocs[g_alloc_count++] = (QmeEntry){ hdr, size, g_live_bytes, -1, -2 };
    if (g_live_bytes > g_peak_live_bytes) {
        g_peak_live_bytes = g_live_bytes;
    }
}

static void qme_rt_free_entry(const QmeEntry* e) {
    g_live_allocs -= 1;
    g_live_bytes -= e->size;
    free(e->hdr);
}

int64_t qme_rt_scope_mark(void) {
    return g_alloc_count;
}

/* Records that `ptr` had block pointers stored into it after it was built. */
void qme_rt_note_store(void* ptr) {
    QmeBlock* hdr = (QmeBlock*)ptr;
    QmeEntry* e = &g_allocs[hdr->pos];
    if (e->newest < 0) {
        g_dirty = (QmeBlock**)qme_rt_grow(g_dirty, g_dirty_count, &g_dirty_cap, sizeof(QmeBlock*));
        g_dirty[g_dirty_count++] = hdr;
        g_dirty_bytes += e->size;
    }
    e->newest = g_alloc_count - 1;
    g_dirty_max = g_alloc_count - 1;
}

/* Marks the block `p` live and queues it, if it belongs to the region being swept. */
static void qme_rt_reach(QmeBlock* p, int64_t mark, int64_t* queue) {
    if (p && p->pos >= mark && g_allocs[p->pos].link == -2) {
        g_allocs[p->pos].link = *queue;
        *queue = p->pos;
    }
}

static void qme_rt_reach_children(const QmeBlock* hdr, int64_t mark, int64_t* queue) {
    if (!hdr->desc) return;
    const char* elem = (const char*)(hdr + 1);
    for (int64_t i = 0; i < hdr->len; ++i, elem += hdr->elem_size) {
        for (int32_t k = 1; k <= hdr->desc[0]; ++k) {
            qme_rt_reach(*(QmeBlock* const*)(elem + hdr->desc[k]), mark, queue);
        }
    }
}

/* Total size of the blocks at positions below `pos`. */
static int64_t qme_rt_bytes_below(int64_t pos) {
    if (pos >= g_alloc_count) return g_live_bytes;
    return pos > 0 ? g_allocs[pos - 1].end_bytes : 0;
}

/* Bytes in the region from `mark` on that no sweep has examined: after a sweep of the region from
 * `s.mark`, those are the blocks below `s.mark` and whatever was allocated since. Takes the best
 * of the recorded sweeps, and forgets the others that began inside the region. */
static int64_t qme_rt_unexamined(int64_t mark) {
    int64_t best = INT64_MAX;
    QmeSweep best_inner = { -1, 0 };
    while (g_sweep_count > 0 && g_sweeps[g_sweep_count - 1].mark > mark) {
        QmeSweep s = g_sweeps[--g_sweep_count];
        int64_t n = qme_rt_bytes_below(s.mark) - qme_rt_bytes_below(mark) + g_total_bytes - s.allocated;
        if (n < best) {
            best = n;
            best_inner = s;
        }
    }
    int64_t outer = g_total_bytes - (g_sweep_count > 0 ? g_sweeps[g_sweep_count - 1].allocated : 0);
    if (best_inner.mark >= 0) g_sweeps[g_sweep_count++] = best_inner;
    return outer < best ? outer : best;
}

/* Frees the blocks allocated since `mark` that are reachable neither from `keeps` nor from an
 * older block written to in the meantime. While less than half of the region is unexamined, the
 * garbage is left for a later release, so the total work stays proportional to allocation and the
 * garbage to live memory. */
void qme_rt_scope_release_keep_many(int64_t mark, void* const* keeps, int64_t n_keeps) {
    if (g_alloc_count <= mark) return;
    int old_roots = g_dirty_max >= mark;
    if (n_keeps == 0 && (mark == 0 || !old_roots)) {
        while (g_alloc_count > mark) qme_rt_free_entry(&g_allocs[--g_alloc_count]);
        if (old_roots) {
            g_dirty_count = 0;
            g_dirty_bytes = 0;
            g_dirty_max = -1;
        }
        return;
    }
    int64_t base = qme_rt_bytes_below(mark);
    int64_t cost = g_live_bytes - base + (old_roots ? g_dirty_bytes : 0);
    if (qme_rt_unexamined(mark) * 2 < cost) return;

    int64_t queue = -1;
    for (int64_t k = 0; k < n_keeps; ++k) qme_rt_reach((QmeBlock*)keeps[k], mark, &queue);
    if (old_roots) {
        for (size_t d = 0; d < g_dirty_count; ++d) {
            int64_t pos = g_dirty[d]->pos;
            if (pos < mark && g_allocs[pos].newest >= mark) {
                qme_rt_reach_children(g_dirty[d], mark, &queue);
            }
        }
    }
    while (queue >= 0) {
        const QmeBlock* hdr = g_allocs[queue].hdr;
        int64_t next = g_allocs[queue].link;
        /* A visited entry must stay distinguishable from an unvisited one (-2). */
        g_allocs[queue].link = -1;
        queue = next;
        qme_rt_reach_children(hdr, mark, &queue);
    }

    size_t dirty = 0;
    if (old_roots) {
        for (size_t d = 0; d < g_dirty_count; ++d) {
            int64_t pos = g_dirty[d]->pos;
            if (pos < mark || g_allocs[pos].link != -2) g_dirty[dirty++] = g_dirty[d];
        }
        g_dirty_count = dirty;
    }
    int64_t kept = mark;
    int64_t end_bytes = base;
    for (int64_t i = mark; i < g_alloc_count; ++i) {
        QmeEntry e = g_allocs[i];
        if (e.link == -2) {
            qme_rt_free_entry(&e);
            continue;
        }
        end_bytes += e.size;
        e.end_bytes = end_bytes;
        e.link = -2;
        e.hdr->pos = kept;
        g_allocs[kept++] = e;
    }
    g_alloc_count = kept;
    if (old_roots) {
        g_dirty_max = -1;
        g_dirty_bytes = 0;
        for (size_t d = 0; d < g_dirty_count; ++d) {
            QmeEntry* e = &g_allocs[g_dirty[d]->pos];
            if (e->newest >= kept) e->newest = kept - 1;
            int64_t top = e->newest > e->hdr->pos ? e->newest : e->hdr->pos;
            if (top > g_dirty_max) g_dirty_max = top;
            g_dirty_bytes += e->size;
        }
    }
    while (g_sweep_count > 0 && g_sweeps[g_sweep_count - 1].mark >= mark) g_sweep_count--;
    g_sweeps = (QmeSweep*)qme_rt_grow(g_sweeps, g_sweep_count, &g_sweep_cap, sizeof(QmeSweep));
    g_sweeps[g_sweep_count++] = (QmeSweep){ mark, g_total_bytes };
}

void qme_rt_scope_release(int64_t mark) {
    qme_rt_scope_release_keep_many(mark, NULL, 0);
}

void qme_rt_scope_release_keep1(int64_t mark, void* keep) {
    qme_rt_scope_release_keep_many(mark, &keep, 1);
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
    free(g_allocs);
    free(g_dirty);
    free(g_sweeps);
    g_allocs = NULL;
    g_dirty = NULL;
    g_sweeps = NULL;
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

static QmeBlock* qme_rt_block_new(int64_t len, int64_t cap, int64_t elem_size, const int32_t* desc) {
    if (len < 0) {
        fprintf(stderr, "qme runtime error: negative array length %lld\n", (long long)len);
        exit(101);
    }
    if (elem_size <= 0 || elem_size > INT32_MAX) {
        fprintf(stderr, "qme runtime error: invalid array element size %lld\n", (long long)elem_size);
        exit(101);
    }
    if ((uint64_t)cap > (INT64_MAX - sizeof(QmeBlock)) / (uint64_t)elem_size) {
        fprintf(stderr, "qme runtime error: array allocation size overflow (len=%lld, elem_size=%lld)\n",
                (long long)len, (long long)elem_size);
        exit(101);
    }
    size_t total = sizeof(QmeBlock) + (size_t)cap * (size_t)elem_size;
    QmeBlock* hdr = (QmeBlock*)calloc(1, total);
    if (!hdr) {
        fprintf(stderr, "qme runtime error: array allocation failed (out of memory, bytes=%zu)\n", total);
        exit(101);
    }
    hdr->len = len;
    hdr->elem_size = (int32_t)elem_size;
    hdr->desc = desc;
    qme_rt_track_push(hdr, (int64_t)total);
    return hdr;
}

void* qme_rt_array_alloc(int64_t len, int64_t elem_size) {
    return (void*)qme_rt_block_new(len, len, elem_size, NULL);
}

/* A block whose elements hold block pointers at the offsets in `desc`. */
void* qme_rt_block_alloc(int64_t len, int64_t elem_size, const int32_t* desc) {
    return (void*)qme_rt_block_new(len, len, elem_size, desc);
}

void* qme_rt_array_fill_i64(int64_t len, int64_t val) {
    QmeBlock* hdr = (QmeBlock*)qme_rt_array_alloc(len, 8);
    int64_t* data = (int64_t*)(hdr + 1);
    for (int64_t i = 0; i < len; ++i) {
        data[i] = val;
    }
    return (void*)hdr;
}

void* qme_rt_array_fill_i128(int64_t len, uint64_t lo, int64_t hi) {
    QmeBlock* hdr = (QmeBlock*)qme_rt_array_alloc(len, 16);
    unsigned __int128 val = ((unsigned __int128)(uint64_t)hi << 64) | (unsigned __int128)lo;
    unsigned __int128* data = (unsigned __int128*)(hdr + 1);
    for (int64_t i = 0; i < len; ++i) {
        data[i] = val;
    }
    return (void*)hdr;
}

void* qme_rt_array_fill_f64(int64_t len, double val) {
    QmeBlock* hdr = (QmeBlock*)qme_rt_array_alloc(len, 8);
    double* data = (double*)(hdr + 1);
    for (int64_t i = 0; i < len; ++i) {
        data[i] = val;
    }
    return (void*)hdr;
}

void* qme_rt_array_fill_i32(int64_t len, int32_t val) {
    QmeBlock* hdr = (QmeBlock*)qme_rt_array_alloc(len, 4);
    int32_t* data = (int32_t*)(hdr + 1);
    for (int64_t i = 0; i < len; ++i) {
        data[i] = val;
    }
    return (void*)hdr;
}

void* qme_rt_array_fill_i8(int64_t len, int8_t val) {
    QmeBlock* hdr = (QmeBlock*)qme_rt_array_alloc(len, 1);
    int8_t* data = (int8_t*)(hdr + 1);
    if (len > 0) {
        memset(data, (unsigned char)val, (size_t)len);
    }
    return (void*)hdr;
}

void qme_rt_mark_shared(void* ptr) {
    if (ptr) ((QmeBlock*)ptr)->shared = 1;
}

/* `child` was read out of `parent` by moving it: it has a second reference iff `parent` does. */
void qme_rt_inherit_shared(const void* parent, void* child) {
    if (((const QmeBlock*)parent)->shared) qme_rt_mark_shared(child);
}

/* Copies `src` with room for `cap` elements. Unless `src` is being abandoned, every block its
 * elements point to gains a second reference. */
static QmeBlock* qme_rt_copy(const QmeBlock* src, int64_t cap, int abandoned) {
    QmeBlock* dst = qme_rt_block_new(src->len, cap, src->elem_size, src->desc);
    memcpy(dst + 1, src + 1, (size_t)src->len * (size_t)src->elem_size);
    if (src->desc && !abandoned) {
        char* elem = (char*)(dst + 1);
        for (int64_t i = 0; i < src->len; ++i, elem += src->elem_size) {
            for (int32_t k = 1; k <= src->desc[0]; ++k) {
                qme_rt_mark_shared(*(void**)(elem + src->desc[k]));
            }
        }
    }
    return dst;
}

void* qme_rt_array_clone(void* src) {
    return (void*)qme_rt_copy((QmeBlock*)src, ((QmeBlock*)src)->len, 0);
}

/* The vector `ptr` one element longer (the new last element is for the caller to store),
 * in place when it is unshared and has room. */
void* qme_rt_vec_extend(void* ptr) {
    QmeBlock* v = (QmeBlock*)ptr;
    int64_t cap = (g_allocs[v->pos].size - (int64_t)sizeof(QmeBlock)) / v->elem_size;
    if (v->shared || v->len >= cap) {
        v = qme_rt_copy(v, v->len < 4 ? 4 : v->len * 2, !v->shared);
    }
    v->len += 1;
    return (void*)v;
}

/* Removes the last element into `out`. An empty vector yields zeros, except that there is no
 * zero value for an element holding block pointers. */
void* qme_rt_vec_pop(void* ptr, void* out) {
    QmeBlock* v = (QmeBlock*)ptr;
    if (v->len == 0) {
        if (v->desc) {
            fprintf(stderr, "qme runtime error: vec_pop on an empty vector\n");
            exit(101);
        }
        memset(out, 0, (size_t)v->elem_size);
        return ptr;
    }
    if (v->shared) v = qme_rt_copy(v, v->len, 0);
    v->len -= 1;
    memcpy(out, (char*)(v + 1) + v->len * v->elem_size, (size_t)v->elem_size);
    return (void*)v;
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

    // 6. Lower. Copy-on-write checks are emitted only if some block can gain a second live
    // reference, which the first lowering finds out.
    let decls = TypeDecls::from_program(&folded_program);
    let lower = |cow| {
        emit_module(&fns, &decls, &report.proven_no_overflow, opts, entry_fn_name.as_deref(), cow)
    };
    let mut emitted = lower(false)?;
    if emitted.sharing {
        emitted = lower(true)?;
    }
    let sha256_hex = sha256_hex(&emitted.object_bytes);
    let compile_ms = t0.elapsed().as_secs_f64() * 1000.0;

    Ok(CraneliftObjectArtifact {
        object_bytes: emitted.object_bytes,
        sha256_hex,
        erased_obs_stmts,
        folded_comptime_calls,
        compiled_functions: emitted.compiled_functions,
        entry_fn: entry_fn_name,
        compile_ms,
    })
}

struct EmittedModule {
    object_bytes: Vec<u8>,
    compiled_functions: Vec<String>,
    /// Some heap block may have had two live references.
    sharing: bool,
}

/// Lowers every function (and every instance of a generic function reached from one) into one
/// object file, plus a C `main` calling `entry` when given.
fn emit_module(
    fns: &[FnDecl],
    decls: &TypeDecls,
    proven_no_overflow: &BTreeSet<String>,
    opts: &CraneliftOptions,
    entry: Option<&str>,
    cow: bool,
) -> Result<EmittedModule, String> {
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
    let int_width = opts.int_width;

    let obj_builder = ObjectBuilder::new(
        isa,
        "qme_cranelift_module",
        cranelift_module::default_libcall_names(),
    )
    .map_err(|e| format!("ObjectBuilder::new failed: {e}"))?;
    let mut module = ObjectModule::new(obj_builder);

    // Runtime helper imports are declared lazily.
    let mut runtime = RuntimeImports::new(call_conv, ptr_ty);

    // Pre-declare all non-generic functions; generic ones are instantiated by their callers.
    let mut table = FnTable {
        decls: fns.iter().map(|f| (f.name.as_str(), f)).collect(),
        sigs: BTreeMap::new(),
        queue: VecDeque::new(),
        call_conv,
        ptr_ty,
        int_width,
        linkage: if opts.emit_main { Linkage::Local } else { Linkage::Export },
    };
    for f in fns.iter().filter(|f| f.type_params.is_empty()) {
        table.declare(&mut module, decls, &f.name, f, BTreeMap::new())?;
    }

    let liveness: BTreeMap<&str, Liveness> =
        fns.iter().map(|f| (f.name.as_str(), Liveness::analyze(f))).collect();
    // Which functions may allocate: non-allocating leaf functions emit ZERO scope-mark overhead.
    let grows = liveness.values().any(|l| l.grows);
    let alloc = AllocInfo::compute(fns, &table.sigs, decls, cow, grows);

    let mut ctx = module.make_context();
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut compiled_functions = Vec::with_capacity(fns.len());
    let mut sharing = false;

    while let Some((key, f, ty_params)) = table.queue.pop_front() {
        let sig_info = table.sigs[&key].clone();
        ctx.func = Function::with_name_signature(
            cranelift_codegen::ir::UserFuncName::user(0, sig_info.func_id.as_u32()),
            table.signature(&sig_info.param_tys, &sig_info.ret_ty),
        );
        {
            let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);
            let mut lowerer = FnLowerer {
                builder: &mut builder,
                module: &mut module,
                runtime: &mut runtime,
                fns: &mut table,
                decls,
                alloc: &alloc,
                ty_params,
                live_after: &liveness[f.name.as_str()].live_after,
                reaching: BTreeMap::new(),
                cow,
                sharing: &mut sharing,
                ptr_ty,
                int_width,
                ret_ty: sig_info.ret_ty.clone(),
                sret_ptr: None,
                fn_scope_mark: None,
                scopes: Vec::new(),
                loop_stack: Vec::new(),
                terminated: false,
                overflow_trap: opts.overflow_trap,
                proven_no_overflow,
            };
            lowerer.lower_fn(f, &sig_info, alloc.fns.contains(&f.name))?;
            builder.seal_all_blocks();
            builder.finalize(module.isa().frontend_config());
        }
        module
            .define_function(sig_info.func_id, &mut ctx)
            .map_err(|e| format!("cranelift define_function `{key}` failed: {e:?}"))?;
        module.clear_context(&mut ctx);
        compiled_functions.push(key);
    }

    if let Some(entry_name) = entry {
        emit_main_wrapper(
            &mut module,
            &mut ctx,
            &mut fb_ctx,
            &mut runtime,
            &table.sigs,
            call_conv,
            ptr_ty,
            int_width,
            entry_name,
        )?;
    }

    let object_bytes = module
        .finish()
        .emit()
        .map_err(|e| format!("cranelift object emit failed: {e}"))?;
    Ok(EmittedModule { object_bytes, compiled_functions, sharing })
}

/// The program's functions: source declarations, signatures of everything declared so far
/// (keyed by name, or `name<types>` for an instance), and bodies still to be lowered.
struct FnTable<'p> {
    decls: BTreeMap<&'p str, &'p FnDecl>,
    sigs: BTreeMap<String, FnSigInfo>,
    queue: VecDeque<(String, &'p FnDecl, BTreeMap<String, ClType>)>,
    call_conv: CallConv,
    ptr_ty: Type,
    int_width: IntWidth,
    linkage: Linkage,
}

/// Limits on the instances of generic functions per program, and on the number of scalars and
/// the spelling of one type argument: recursion at an ever-growing type never stops asking.
const MAX_INSTANCES: usize = 2000;
const MAX_TYPE_ARG_SCALARS: usize = 256;
const MAX_TYPE_ARG_KEY: usize = 400;

impl<'p> FnTable<'p> {
    fn signature(&self, param_tys: &[ClType], ret_ty: &ClType) -> Signature {
        let abi = |tys: &[ClType]| {
            let (mut flat, mut out) = (Vec::new(), Vec::new());
            for t in tys {
                t.flatten_ir_types(self.ptr_ty, self.int_width, &mut flat);
            }
            flatten_abi_types(&flat, &mut out);
            (flat, out)
        };
        let mut sig = Signature::new(self.call_conv);
        let (ret_flat, ret_abi) = abi(std::slice::from_ref(ret_ty));
        if ret_uses_sret(&ret_flat) {
            sig.params.push(AbiParam::new(self.ptr_ty));
        } else {
            sig.returns.extend(ret_abi.into_iter().map(AbiParam::new));
        }
        sig.params.extend(abi(param_tys).1.into_iter().map(AbiParam::new));
        sig
    }

    fn declare(
        &mut self,
        module: &mut ObjectModule,
        decls: &TypeDecls,
        key: &str,
        f: &'p FnDecl,
        ty_params: BTreeMap<String, ClType>,
    ) -> Result<(), String> {
        let param_tys = f
            .params
            .iter()
            .map(|p| decls.resolve_in(&p.ty, &ty_params))
            .collect::<Result<Vec<_>, _>>()?;
        let ret_ty = decls.resolve_in(&f.ret_ty, &ty_params)?;
        let mut ret_flat = Vec::new();
        ret_ty.flatten_ir_types(self.ptr_ty, self.int_width, &mut ret_flat);
        let sig = self.signature(&param_tys, &ret_ty);
        let func_id = module
            .declare_function(&format!("qme_fn_{key}"), self.linkage, &sig)
            .map_err(|e| format!("declare_function `{key}` failed: {e}"))?;
        let info = FnSigInfo {
            func_id,
            param_tys,
            owned_params: f.params.iter().map(param_is_owned).collect(),
            ret_ty,
            uses_sret: ret_uses_sret(&ret_flat),
        };
        self.sigs.insert(key.to_string(), info);
        self.queue.push_back((key.to_string(), f, ty_params));
        Ok(())
    }

    /// The signature of generic `f` at `ty_params`, declaring that instance on first use.
    fn instance(
        &mut self,
        module: &mut ObjectModule,
        decls: &TypeDecls,
        f: &'p FnDecl,
        ty_params: BTreeMap<String, ClType>,
    ) -> Result<FnSigInfo, String> {
        let args: Vec<String> = f.type_params.iter().map(|p| ty_params[p].key()).collect();
        let key = format!("{}<{}>", f.name, args.join(","));
        if !self.sigs.contains_key(&key) {
            let too_large = f.type_params.iter().zip(&args).any(|(p, key)| {
                let mut flat = Vec::new();
                ty_params[p].flatten_ir_types(self.ptr_ty, self.int_width, &mut flat);
                flat.len() > MAX_TYPE_ARG_SCALARS || key.len() > MAX_TYPE_ARG_KEY
            });
            if self.sigs.len() > MAX_INSTANCES || too_large {
                return Err(format!(
                    "generic function `{}` is instantiated at too many or too large types in the \
                     Cranelift backend (recursion at a growing type?)",
                    f.name
                ));
            }
            self.declare(module, decls, &key, f, ty_params)?;
        }
        Ok(self.sigs[&key].clone())
    }
}

/// Whether the callee takes over the caller's reference (`unique`), rather than borrowing it.
fn param_is_owned(p: &Param) -> bool {
    p.mode.uniqueness == Uniqueness::Unique || p.ty.mode.uniqueness == Uniqueness::Unique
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
        args: Vec<ClType>,
        shape: Shape,
        layout: Vec<ClType>,
    },
    /// A `struct` or `enum` that (transitively) contains itself: a pointer to an immutable
    /// one-element heap block holding the layout above ([`TypeDecls::unfold`]). "Updating" one
    /// builds a new cell, so cells may be shared freely; field-free variants are static cells.
    Boxed { name: String, args: Vec<ClType> },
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
    /// Declarations that mention themselves, directly or through others.
    recursive: BTreeSet<String>,
    /// Declarations that mention an array, directly or through others.
    array_holding: BTreeSet<String>,
}

fn is_array_name(name: &str) -> bool {
    matches!(name, "Array" | "Vec")
}

impl TypeDecls {
    fn from_program(program: &Program) -> Self {
        fn mentions(ty: &TypeExpr, out: &mut BTreeSet<String>) {
            match &ty.kind {
                TypeKind::Refined { base, .. } => mentions(base, out),
                TypeKind::Tuple(elems) => elems.iter().for_each(|e| mentions(e, out)),
                TypeKind::Named { name, type_args, .. } => {
                    out.insert(name.clone());
                    type_args.iter().for_each(|t| mentions(t, out));
                }
                _ => {}
            }
        }
        let mut decls = Self {
            structs: BTreeMap::new(),
            enums: BTreeMap::new(),
            recursive: BTreeSet::new(),
            array_holding: BTreeSet::new(),
        };
        let mut reach: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for item in &program.items {
            let mut out = BTreeSet::new();
            match item {
                Item::Struct(s) => {
                    s.fields.iter().for_each(|f| mentions(&f.ty, &mut out));
                    decls.structs.insert(s.name.clone(), s.clone());
                    reach.insert(s.name.clone(), out);
                }
                Item::Enum(e) => {
                    e.variants.iter().flat_map(|v| &v.fields).for_each(|f| mentions(f, &mut out));
                    decls.enums.insert(e.name.clone(), e.clone());
                    reach.insert(e.name.clone(), out);
                }
                _ => {}
            }
        }
        loop {
            let mut changed = false;
            for name in reach.keys().cloned().collect::<Vec<_>>() {
                let wider: BTreeSet<String> =
                    reach[&name].iter().filter_map(|n| reach.get(n)).flatten().cloned().collect();
                let set = reach.get_mut(&name).expect("key just listed");
                let before = set.len();
                set.extend(wider);
                changed |= set.len() != before;
            }
            if !changed {
                break;
            }
        }
        for (name, set) in reach {
            if set.contains(&name) {
                decls.recursive.insert(name.clone());
            }
            if set.iter().any(|n| is_array_name(n)) {
                decls.array_holding.insert(name);
            }
        }
        decls
    }

    /// `params` binds the type parameters of the declaration or function being expanded.
    fn resolve_in(&self, ty: &TypeExpr, params: &BTreeMap<String, ClType>) -> Result<ClType, String> {
        match &ty.kind {
            TypeKind::Unit => Ok(ClType::Unit),
            TypeKind::Bool => Ok(ClType::Bool),
            TypeKind::U8 => Ok(ClType::U8),
            TypeKind::U32 => Ok(ClType::U32),
            TypeKind::U64 | TypeKind::Usize => Ok(ClType::U64),
            TypeKind::Int | TypeKind::I64 | TypeKind::Nat => Ok(ClType::Int),
            TypeKind::Float => Ok(ClType::Float),
            TypeKind::Refined { base, .. } => self.resolve_in(base, params),
            TypeKind::Tuple(elems) => Ok(ClType::Tuple(
                elems.iter().map(|e| self.resolve_in(e, params)).collect::<Result<_, _>>()?,
            )),
            TypeKind::Named { name, type_args, .. } if is_array_name(name) => {
                let elem = match type_args.first() {
                    Some(t) => self.resolve_in(t, params)?,
                    None => ClType::Int,
                };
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
                    .map(|t| self.resolve_in(t, params))
                    .collect::<Result<Vec<_>, _>>()?;
                self.nominal(name, &args)
            }
            other => Err(format!("unsupported type `{other:?}` in Cranelift backend")),
        }
    }

    /// The type parameters of `name`, or `None` if it is not a declared struct or enum.
    fn type_params(&self, name: &str) -> Option<&[String]> {
        match (self.structs.get(name), self.enums.get(name)) {
            (Some(s), _) => Some(&s.type_params),
            (None, Some(e)) => Some(&e.type_params),
            (None, None) => None,
        }
    }

    /// The struct or enum `name` instantiated with `args`.
    fn nominal(&self, name: &str, args: &[ClType]) -> Result<ClType, String> {
        let type_params = self
            .type_params(name)
            .ok_or_else(|| format!("unsupported type `{name}` in Cranelift backend"))?;
        if type_params.len() != args.len() {
            return Err(format!(
                "cannot infer the type arguments of generic `{name}` here in the Cranelift \
                 backend; annotate the binding or parameter"
            ));
        }
        if self.recursive.contains(name) {
            return Ok(ClType::Boxed { name: name.to_string(), args: args.to_vec() });
        }
        self.laid_out(name, args)
    }

    /// The flat form of a struct or enum: for a recursive type, the contents of its heap cell.
    fn unfold(&self, ty: &ClType) -> Result<ClType, String> {
        match ty {
            ClType::Boxed { name, args } => self.laid_out(name, args),
            other => Ok(other.clone()),
        }
    }

    fn laid_out(&self, name: &str, args: &[ClType]) -> Result<ClType, String> {
        let params = self.type_params(name).unwrap_or_default();
        let bound: BTreeMap<String, ClType> = params.iter().cloned().zip(args.iter().cloned()).collect();
        let (shape, layout) = if let Some(decl) = self.structs.get(name) {
            let layout = decl
                .fields
                .iter()
                .map(|f| self.resolve_in(&f.ty, &bound))
                .collect::<Result<Vec<_>, _>>()?;
            (Shape::Struct(decl.fields.iter().map(|f| f.name.clone()).collect()), layout)
        } else {
            let decl = &self.enums[name];
            let mut layout = vec![ClType::U64];
            let mut arms = Vec::with_capacity(decl.variants.len());
            for v in &decl.variants {
                arms.push(EnumArm { name: v.name.clone(), first: layout.len(), arity: v.fields.len() });
                for f in &v.fields {
                    layout.push(self.resolve_in(f, &bound)?);
                }
            }
            (Shape::Enum(arms), layout)
        };
        Ok(ClType::Nominal { name: name.to_string(), args: args.to_vec(), shape, layout })
    }

    /// Whether a mutable block (an array) is reachable from a value of this type, so that
    /// duplicating the value must be recorded.
    fn reaches_array(&self, ty: &ClType) -> bool {
        match ty {
            ClType::Array(_) => true,
            ClType::Tuple(elems) | ClType::Nominal { layout: elems, .. } => {
                elems.iter().any(|e| self.reaches_array(e))
            }
            ClType::Boxed { name, args } => {
                self.array_holding.contains(name) || args.iter().any(|a| self.reaches_array(a))
            }
            _ => false,
        }
    }

    /// Binds the type parameters `params` occurring in `pat` by matching it against `actual`.
    /// Parameters already bound keep their binding.
    fn unify(
        &self,
        pat: &TypeExpr,
        actual: &ClType,
        params: &[String],
        bound: &mut BTreeMap<String, ClType>,
    ) {
        match (&pat.kind, actual) {
            (TypeKind::Refined { base, .. }, _) => self.unify(base, actual, params, bound),
            (TypeKind::Named { name, type_args, .. }, _)
                if type_args.is_empty() && params.contains(name) =>
            {
                bound.entry(name.clone()).or_insert_with(|| actual.clone());
            }
            (TypeKind::Named { type_args, .. }, ClType::Array(elem)) => {
                if let Some(t) = type_args.first() {
                    self.unify(t, elem, params, bound);
                }
            }
            (
                TypeKind::Named { name, type_args, .. },
                ClType::Nominal { name: n, args, .. } | ClType::Boxed { name: n, args },
            ) if name == n => {
                for (t, a) in type_args.iter().zip(args) {
                    self.unify(t, a, params, bound);
                }
            }
            (TypeKind::Tuple(pats), ClType::Tuple(elems)) => {
                for (t, a) in pats.iter().zip(elems) {
                    self.unify(t, a, params, bound);
                }
            }
            _ => {}
        }
    }
}

impl ClType {
    fn is_int_like(&self) -> bool {
        matches!(self, Self::Int | Self::U8 | Self::U32 | Self::U64)
    }

    fn is_unsigned(&self) -> bool {
        matches!(self, Self::U8 | Self::U32 | Self::U64)
    }

    /// Whether a value of this type holds a pointer to a heap block.
    fn contains_ptr(&self) -> bool {
        match self {
            Self::Array(_) | Self::Boxed { .. } => true,
            Self::Tuple(elems) | Self::Nominal { layout: elems, .. } => {
                elems.iter().any(Self::contains_ptr)
            }
            _ => false,
        }
    }

    /// Source-like spelling, unique per type: names instances of generic functions.
    fn key(&self) -> String {
        let list = |tys: &[ClType]| tys.iter().map(Self::key).collect::<Vec<_>>().join(",");
        match self {
            Self::Array(elem) => format!("Array<{}>", elem.key()),
            Self::Tuple(elems) => format!("({})", list(elems)),
            Self::Nominal { name, args, .. } | Self::Boxed { name, args } if args.is_empty() => {
                name.clone()
            }
            Self::Nominal { name, args, .. } | Self::Boxed { name, args } => {
                format!("{name}<{}>", list(args))
            }
            scalar => format!("{scalar:?}"),
        }
    }

    /// Byte offsets, within one inline element of this type, of its heap block pointers.
    fn ptr_offsets(&self, int_width: IntWidth) -> Vec<i32> {
        fn walk(ty: &ClType, out: &mut Vec<bool>) {
            match ty {
                ClType::Unit => {}
                ClType::Tuple(elems) | ClType::Nominal { layout: elems, .. } => {
                    elems.iter().for_each(|e| walk(e, out));
                }
                scalar => out.push(scalar.contains_ptr()),
            }
        }
        let mut is_ptr = Vec::new();
        walk(self, &mut is_ptr);
        let (offsets, _) = self.inline_layout(int_width);
        offsets.into_iter().zip(is_ptr).filter_map(|(off, p)| p.then_some(off)).collect()
    }

    fn ir_scalar_type(&self, ptr_ty: Type, int_width: IntWidth) -> Result<Type, String> {
        match self {
            Self::Bool | Self::U8 => Ok(types::I8),
            Self::U32 => Ok(types::I32),
            Self::Int => Ok(int_ir_type(int_width)),
            Self::U64 => Ok(types::I64),
            Self::Float => Ok(types::F64),
            Self::Array(_) | Self::Boxed { .. } => Ok(ptr_ty),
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
            Self::Array(_) | Self::Boxed { .. } => out.push(ptr_ty),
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
            Self::U64 | Self::Float | Self::Array(_) | Self::Boxed { .. } => 8,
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

    fn collect_block_ptrs(&self, ty: &ClType, out: &mut Vec<Value>) {
        match (ty, self) {
            (ClType::Array(_) | ClType::Boxed { .. }, Self::Scalar(v)) => out.push(*v),
            (ClType::Tuple(ts) | ClType::Nominal { layout: ts, .. }, Self::Tuple(vs)) => {
                for (t, v) in ts.iter().zip(vs.iter()) {
                    v.collect_block_ptrs(t, out);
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
            | ClType::Array(_)
            | ClType::Boxed { .. } => {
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

type TypedVal = (ClType, ClVal);

/// A variable bound by a pattern, before it is declared.
struct Bind {
    name: String,
    local: TypedVal,
    owned: bool,
}

#[derive(Debug, Clone)]
struct FnSigInfo {
    func_id: FuncId,
    param_tys: Vec<ClType>,
    /// Parallel to `param_tys`; see [`param_is_owned`].
    owned_params: Vec<bool>,
    ret_ty: ClType,
    uses_sret: bool,
}

#[derive(Debug, Clone)]
struct Local {
    ty: ClType,
    slot: VarSlot,
    /// The variable holds a reference of its own, counted by `shared` bits. Otherwise it borrows:
    /// a parameter's caller, or the place it was bound to, still refers to the same block.
    owned: bool,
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
    statics: BTreeMap<String, DataId>,
}

impl RuntimeImports {
    fn new(call_conv: CallConv, ptr_ty: Type) -> Self {
        Self {
            call_conv,
            ptr_ty,
            cache: BTreeMap::new(),
            statics: BTreeMap::new(),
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

    fn block_alloc(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(
            module,
            "qme_rt_block_alloc",
            &[types::I64, types::I64, self.ptr_ty],
            &[self.ptr_ty],
        )
    }

    fn note_store(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(module, "qme_rt_note_store", &[self.ptr_ty], &[])
    }

    fn mark_shared(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(module, "qme_rt_mark_shared", &[self.ptr_ty], &[])
    }

    fn inherit_shared(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(module, "qme_rt_inherit_shared", &[self.ptr_ty, self.ptr_ty], &[])
    }

    fn vec_extend(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(module, "qme_rt_vec_extend", &[self.ptr_ty], &[self.ptr_ty])
    }

    fn vec_pop(&mut self, module: &mut ObjectModule) -> Result<FuncId, String> {
        self.get_or_declare(
            module,
            "qme_rt_vec_pop",
            &[self.ptr_ty, self.ptr_ty],
            &[self.ptr_ty],
        )
    }

    /// A module-local data object named `name` with the given contents.
    fn static_data(
        &mut self,
        module: &mut ObjectModule,
        name: &str,
        writable: bool,
        bytes: Vec<u8>,
    ) -> Result<DataId, String> {
        if let Some(&id) = self.statics.get(name) {
            return Ok(id);
        }
        let id = module
            .declare_data(name, Linkage::Local, writable, false)
            .map_err(|e| format!("declare data `{name}` failed: {e}"))?;
        let mut data = DataDescription::new();
        data.define(bytes.into_boxed_slice());
        data.set_align(16);
        module
            .define_data(id, &data)
            .map_err(|e| format!("define data `{name}` failed: {e}"))?;
        self.statics.insert(name.to_string(), id);
        Ok(id)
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

struct AllocInfo {
    /// Functions whose body may allocate a block (generic functions under their source name).
    fns: BTreeSet<String>,
    /// Functions whose result holds a block pointer.
    ret_ptr: BTreeSet<String>,
    /// Recursive types, whose constructors allocate.
    recursive: BTreeSet<String>,
    /// Whether an element store may copy the array first.
    cow: bool,
    /// Some vector grows or shrinks in place, so a block's length is not constant.
    grows: bool,
}

impl AllocInfo {
    fn compute(
        fns: &[FnDecl],
        sigs: &BTreeMap<String, FnSigInfo>,
        decls: &TypeDecls,
        cow: bool,
        grows: bool,
    ) -> Self {
        let mut info = Self {
            fns: BTreeSet::new(),
            ret_ptr: sigs
                .iter()
                .filter(|(_, sig)| sig.ret_ty.contains_ptr())
                .map(|(name, _)| name.clone())
                .collect(),
            recursive: decls.recursive.clone(),
            cow,
            grows,
        };
        loop {
            let before = info.fns.len();
            for f in fns {
                if !info.fns.contains(&f.name) && block_may_alloc(&f.body, &info) {
                    info.fns.insert(f.name.clone());
                }
            }
            if info.fns.len() == before {
                return info;
            }
        }
    }

    fn call_allocates(&self, callee: &str) -> bool {
        matches!(
            callee,
            "Array::fill" | "Array::clone" | "vec_new" | "vec_push" | "vec_pop" | "vec_set"
        ) || self.fns.contains(callee)
            || self.ret_ptr.contains(callee)
            || callee.rsplit_once("::").is_some_and(|(owner, _)| self.recursive.contains(owner))
    }
}

fn block_may_alloc(
    block: &Block,
    info: &AllocInfo,
) -> bool {
    for stmt in &block.stmts {
        if stmt_may_alloc(stmt, info) {
            return true;
        }
    }
    block
        .tail_expr
        .as_deref()
        .is_some_and(|e| expr_may_alloc(e, info))
}

#[deny(clippy::wildcard_enum_match_arm)]
fn stmt_may_alloc(
    stmt: &Stmt,
    info: &AllocInfo,
) -> bool {
    match stmt {
        Stmt::Let { value, .. }
        | Stmt::LetTuple { value, .. }
        | Stmt::Assign { value, .. }
        | Stmt::FieldAssign { value, .. }
        | Stmt::Return { value, .. } => expr_may_alloc(value, info),
        Stmt::IndexAssign { index, value, .. } => {
            info.cow || expr_may_alloc(index, info) || expr_may_alloc(value, info)
        }
        Stmt::If {
            cond,
            then_block,
            else_block,
            ..
        } => {
            expr_may_alloc(cond, info)
                || block_may_alloc(then_block, info)
                || else_block
                    .as_ref()
                    .is_some_and(|eb| block_may_alloc(eb, info))
        }
        Stmt::While { cond, body, .. } => {
            expr_may_alloc(cond, info) || block_may_alloc(body, info)
        }
        Stmt::For {
            start, end, body, ..
        } => {
            expr_may_alloc(start, info)
                || expr_may_alloc(end, info)
                || block_may_alloc(body, info)
        }
        Stmt::Defer { cleanup, body, .. } => {
            expr_may_alloc(cleanup, info) || block_may_alloc(body, info)
        }
        Stmt::Loop { body, .. } => block_may_alloc(body, info),
        Stmt::Expr { expr, .. } => expr_may_alloc(expr, info),
        Stmt::Break { .. }
        | Stmt::Continue { .. }
        | Stmt::ProofBlock { .. }
        | Stmt::ObsBlock { .. } => false,
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn expr_may_alloc(
    expr: &Expr,
    info: &AllocInfo,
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
            info.call_allocates(callee) || args.iter().any(|a| expr_may_alloc(a, info))
        }
        Expr::MethodCall { receiver, method, args, .. } => {
            (info.cow && method == "set_inplace")
                || expr_may_alloc(receiver, info)
                || args.iter().any(|a| expr_may_alloc(a, info))
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_may_alloc(lhs, info) || expr_may_alloc(rhs, info)
        }
        Expr::Unary { operand, .. } => expr_may_alloc(operand, info),
        Expr::Field { base, .. } => expr_may_alloc(base, info),
        Expr::Index { base, index, .. } => {
            expr_may_alloc(base, info) || expr_may_alloc(index, info)
        }
        Expr::Tuple(elems, _) => elems.iter().any(|e| expr_may_alloc(e, info)),
        Expr::Region { body, .. } | Expr::Block(body) => block_may_alloc(body, info),
        Expr::Provide { clauses, body, .. } => {
            clauses
                .iter()
                .any(|c| block_may_alloc(&c.body, info))
                || block_may_alloc(body, info)
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            expr_may_alloc(scrutinee, info)
                || arms.iter().any(|arm| {
                    arm.guard
                        .as_ref()
                        .is_some_and(|g| expr_may_alloc(g, info))
                        || expr_may_alloc(&arm.body, info)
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
// Liveness: which reads of a variable are its last
// ============================================================================

/// The direct operands of `e` in evaluation order, or `None` if it contains statements.
fn operands(e: &Expr) -> Option<Vec<&Expr>> {
    Some(match e {
        Expr::Binary { lhs, rhs, .. } => vec![lhs, rhs],
        Expr::Unary { operand, .. } => vec![operand],
        Expr::Call { args, .. } => args.iter().collect(),
        Expr::MethodCall { receiver, args, .. } => {
            std::iter::once(&**receiver).chain(args).collect()
        }
        Expr::Field { base, .. } => vec![base],
        Expr::Index { base, index, .. } => vec![base, index],
        Expr::Tuple(elems, _) | Expr::ArrayLit(elems, _) => elems.iter().collect(),
        Expr::StructLit { fields, base, .. } => {
            base.as_deref().into_iter().chain(fields.iter().map(|(_, e)| e)).collect()
        }
        Expr::Region { .. }
        | Expr::Block(_)
        | Expr::Match { .. }
        | Expr::Provide { .. }
        | Expr::Perform { .. }
        | Expr::Closure { .. }
        | Expr::Thunk { .. }
        | Expr::Lazy { .. } => return None,
        _ => Vec::new(),
    })
}

fn is_statement_free(e: &Expr) -> bool {
    operands(e).is_some_and(|ops| ops.into_iter().all(is_statement_free))
}

/// For a functional update of a vector or array held in a variable, the variable is read after
/// the other operands: nothing in them can write it, and `v = vec_push(v, v[0])` then sees its
/// last read where the update happens, which is what lets it run in place.
fn reads_receiver_last(receiver: &Expr, rest: &[Expr]) -> bool {
    matches!(receiver, Expr::Var(..)) && rest.iter().all(is_statement_free)
}

fn is_functional_update(callee: &str) -> bool {
    matches!(callee, "vec_push" | "vec_set")
}

/// The variable a place expression (`x`, `x.f`, `x[i]`, ...) reads from.
fn place_root(e: &Expr) -> Option<&str> {
    match e {
        Expr::Var(name, _) => Some(name),
        Expr::Field { base, .. } | Expr::Index { base, .. } => place_root(base),
        Expr::MethodCall { receiver, method, .. } if matches!(method.as_str(), "get" | "borrow") => {
            place_root(receiver)
        }
        Expr::Call { callee, args, .. } if callee == "vec_get" => args.first().and_then(place_root),
        _ => None,
    }
}

/// An immutable `let` of a place: the variable borrows, and so costs no copy by itself.
fn borrowing_let(stmt: &Stmt) -> Option<(&Expr, Span)> {
    match stmt {
        Stmt::Let { mutable: false, value, span, .. } if place_root(value).is_some() => {
            Some((value, *span))
        }
        _ => None,
    }
}

fn borrow_site(at: Span) -> String {
    format!("@{}:{}", at.line, at.col)
}

/// Names one declaration of a variable.
fn binding_key(name: &str, at: Span) -> String {
    format!("{name}@{}:{}", at.line, at.col)
}

type ReadKey = (usize, usize, String);

/// Recorded for an element assignment to an array that another variable still borrows.
fn written_while_borrowed(target: &str, at: Span) -> ReadKey {
    (at.line, at.col, format!("{target}[]"))
}

/// Backward liveness over one function body. The result holds every read (by position and
/// source spelling, `x` or `x.f`) after which the same storage may be read again.
///
/// A set element is a variable `x#n` (numbered per declaration, so shadowing cannot confuse
/// two of them), one field of it `x#n.f`, or a borrow `&x#n@site|y@decl`: the variable `y`, bound
/// at that site by a pattern or an immutable `let`, still refers into `x#n`.
struct Liveness {
    /// For each such read, why: `""` for a later read, else the borrower `y@decl`. A borrower
    /// counts only if an array can be reached from it, which the lowerer knows.
    live_after: BTreeMap<ReadKey, BTreeSet<String>>,
    /// The function calls `vec_push` or `vec_pop`.
    grows: bool,
    scopes: Vec<BTreeMap<String, String>>,
    declared: usize,
    /// For a variable bound to a place, the variables that place refers into, ...
    roots: BTreeMap<String, BTreeSet<String>>,
    /// ... and the borrows of them that its use keeps alive.
    borrows: BTreeMap<String, BTreeSet<String>>,
    /// Live sets at the targets of `break` and `continue`.
    loops: Vec<(BTreeSet<String>, BTreeSet<String>)>,
}

impl Liveness {
    fn analyze(f: &FnDecl) -> Self {
        let mut this = Self {
            live_after: BTreeMap::new(),
            grows: false,
            roots: BTreeMap::new(),
            scopes: vec![BTreeMap::new()],
            declared: 0,
            borrows: BTreeMap::new(),
            loops: Vec::new(),
        };
        for p in &f.params {
            this.declare(&p.name);
        }
        this.block(&f.body, BTreeSet::new());
        this
    }

    fn declare(&mut self, name: &str) -> String {
        self.declared += 1;
        let id = format!("{name}#{}", self.declared);
        self.scopes.last_mut().expect("scope").insert(name.to_string(), id.clone());
        id
    }

    fn id(&self, name: &str) -> Option<String> {
        self.scopes.iter().rev().find_map(|s| s.get(name)).cloned()
    }

    /// The live borrowers of `id`.
    fn borrowers(set: &BTreeSet<String>, id: &str) -> BTreeSet<String> {
        let borrow = format!("&{id}@");
        set.range(borrow.clone()..)
            .take_while(|s| s.starts_with(&borrow))
            .filter_map(|s| s.split_once('|'))
            .map(|(_, borrower)| borrower.to_string())
            .collect()
    }

    /// The variables that the place `e` refers into.
    fn roots_of(&self, e: &Expr) -> BTreeSet<String> {
        let Some(root) = place_root(e).and_then(|r| self.id(r)) else {
            return BTreeSet::new();
        };
        let mut roots = self.roots.get(&root).cloned().unwrap_or_default();
        roots.insert(root);
        roots
    }

    /// Declares `name` as bound at `site` to a place with these `roots`.
    fn declare_borrower(
        &mut self,
        name: &str,
        at: Span,
        site: &str,
        roots: &BTreeSet<String>,
    ) -> String {
        let id = self.declare(name);
        let borrower = binding_key(name, at);
        let borrows = roots.iter().map(|r| format!("&{r}{site}|{borrower}")).collect();
        self.borrows.insert(id.clone(), borrows);
        self.roots.insert(id.clone(), roots.clone());
        id
    }

    /// A borrow begins where it is taken, so it does not keep that read from being the last.
    fn end_borrows(live: &mut BTreeSet<String>, site: &str) {
        let site = format!("{site}|");
        live.retain(|s| !(s.starts_with('&') && s.contains(&site)));
    }

    fn is_read(set: &BTreeSet<String>, id: &str, field: Option<&str>) -> bool {
        set.contains(id)
            || match field {
                Some(f) => set.contains(&format!("{id}.{f}")),
                None => {
                    let fields = format!("{id}.");
                    set.range(fields.clone()..).next().is_some_and(|s| s.starts_with(&fields))
                }
            }
    }

    fn read(&mut self, name: &str, field: Option<&str>, at: Span, live: &mut BTreeSet<String>) {
        let Some(id) = self.id(name) else { return };
        let path = |base: &str| field.map_or(base.to_string(), |f| format!("{base}.{f}"));
        let mut why = Self::borrowers(live, &id);
        if Self::is_read(live, &id, field) {
            why.insert(String::new());
        }
        if !why.is_empty() {
            self.live_after.entry((at.line, at.col, path(name))).or_default().extend(why);
        }
        live.insert(path(&id));
        live.extend(self.borrows.get(&id).into_iter().flatten().cloned());
    }

    fn kill(live: &mut BTreeSet<String>, id: &str) {
        let fields = format!("{id}.");
        live.retain(|s| s != id && !s.starts_with(&fields));
    }

    /// Statements run first to last but are analysed last to first, so names are resolved by a
    /// forward walk that records the scope in force at each statement.
    fn block(&mut self, b: &Block, mut live: BTreeSet<String>) -> BTreeSet<String> {
        let depth = self.scopes.len();
        let mut declared: Vec<Vec<String>> = Vec::with_capacity(b.stmts.len());
        for stmt in &b.stmts {
            let roots = borrowing_let(stmt).map(|(place, _)| self.roots_of(place)).unwrap_or_default();
            self.scopes.push(BTreeMap::new());
            declared.push(match stmt {
                Stmt::Let { name, span, .. } => {
                    vec![self.declare_borrower(name, *span, &borrow_site(*span), &roots)]
                }
                Stmt::LetTuple { bindings, .. } => {
                    bindings.iter().map(|b| self.declare(&b.name)).collect()
                }
                _ => Vec::new(),
            });
        }
        if let Some(tail) = &b.tail_expr {
            live = self.expr(tail, live);
        }
        for (stmt, ids) in b.stmts.iter().zip(declared).rev() {
            // The statement itself does not see what it declares.
            self.scopes.pop();
            for id in &ids {
                Self::kill(&mut live, id);
            }
            if let Some((_, at)) = borrowing_let(stmt) {
                Self::end_borrows(&mut live, &borrow_site(at));
            }
            live = self.stmt(stmt, live);
        }
        self.scopes.truncate(depth);
        live
    }

    fn stmt(&mut self, stmt: &Stmt, mut live: BTreeSet<String>) -> BTreeSet<String> {
        match stmt {
            Stmt::Let { value, .. } | Stmt::LetTuple { value, .. } | Stmt::Expr { expr: value, .. } => {
                self.expr(value, live)
            }
            Stmt::Assign { name, value, .. } => {
                if let Some(id) = self.id(name) {
                    Self::kill(&mut live, &id);
                }
                self.expr(value, live)
            }
            Stmt::FieldAssign { target, field, value, .. } => {
                if let Some(id) = self.id(target) {
                    live.remove(&format!("{id}.{field}"));
                }
                self.expr(value, live)
            }
            Stmt::IndexAssign { target, index, value, span } => {
                if let Some(id) = self.id(target) {
                    let why = Self::borrowers(&live, &id);
                    if !why.is_empty() {
                        self.live_after
                            .entry(written_while_borrowed(target, *span))
                            .or_default()
                            .extend(why);
                    }
                    live.insert(id);
                }
                let live = self.expr(value, live);
                self.expr(index, live)
            }
            Stmt::Return { value, .. } => self.expr(value, BTreeSet::new()),
            Stmt::Break { .. } => self.loops.last().map(|l| l.0.clone()).unwrap_or_default(),
            Stmt::Continue { .. } => self.loops.last().map(|l| l.1.clone()).unwrap_or_default(),
            Stmt::If { cond, then_block, else_block, .. } => {
                let mut before = self.block(then_block, live.clone());
                before.extend(match else_block {
                    Some(eb) => self.block(eb, live),
                    None => live,
                });
                self.expr(cond, before)
            }
            Stmt::While { cond, body, .. } => self.repeated(Some(cond), body, live),
            Stmt::Loop { body, .. } => self.repeated(None, body, live),
            Stmt::For { var, start, end, body, .. } => {
                self.scopes.push(BTreeMap::new());
                self.declare(var);
                let head = self.repeated(None, body, live);
                self.scopes.pop();
                let live = self.expr(end, head);
                self.expr(start, live)
            }
            // `defer` cleanup runs only on abort, which this backend does not lower.
            Stmt::Defer { body, .. } => self.block(body, live),
            Stmt::ProofBlock { .. } | Stmt::ObsBlock { .. } => live,
        }
    }

    /// The live set at a loop head: a fixed point, since an iteration is followed by the next.
    fn repeated(
        &mut self,
        cond: Option<&Expr>,
        body: &Block,
        exit: BTreeSet<String>,
    ) -> BTreeSet<String> {
        let mut head = exit.clone();
        let declared = self.declared;
        loop {
            self.loops.push((exit.clone(), head.clone()));
            // Number declarations identically on every pass, or the sets would never converge.
            self.declared = declared;
            let mut before = self.block(body, head.clone());
            self.loops.pop();
            before.extend(exit.iter().cloned());
            if let Some(cond) = cond {
                before = self.expr(cond, before);
            }
            before.extend(head.iter().cloned());
            if before == head {
                return head;
            }
            head = before;
        }
    }

    fn expr(&mut self, e: &Expr, mut live: BTreeSet<String>) -> BTreeSet<String> {
        if let Expr::Call { callee, .. } = e {
            self.grows |= matches!(callee.as_str(), "vec_push" | "vec_pop");
        }
        match e {
            Expr::Var(name, at) => {
                self.read(name, None, *at, &mut live);
                live
            }
            Expr::Field { base, field, span } if matches!(**base, Expr::Var(..)) => {
                let Expr::Var(name, _) = &**base else { unreachable!("guarded") };
                self.read(name, Some(field), *span, &mut live);
                live
            }
            Expr::Region { body, .. } | Expr::Block(body) => self.block(body, live),
            Expr::Match { scrutinee, arms, span } => self.match_(scrutinee, arms, *span, live),
            Expr::Call { callee, args, .. }
                if is_functional_update(callee)
                    && args.len() > 1
                    && reads_receiver_last(&args[0], &args[1..]) =>
            {
                live = self.expr(&args[0], live);
                args[1..].iter().rev().fold(live, |live, a| self.expr(a, live))
            }
            Expr::MethodCall { receiver, method, args, .. }
                if method == "set_inplace" && reads_receiver_last(receiver, args) =>
            {
                live = self.expr(receiver, live);
                args.iter().rev().fold(live, |live, a| self.expr(a, live))
            }
            _ => operands(e)
                .unwrap_or_default()
                .into_iter()
                .rev()
                .fold(live, |live, op| self.expr(op, live)),
        }
    }

    fn match_(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        at: Span,
        live: BTreeSet<String>,
    ) -> BTreeSet<String> {
        let site = borrow_site(at);
        let roots = self.roots_of(scrutinee);
        let mut before = BTreeSet::new();
        for arm in arms.iter().rev() {
            self.scopes.push(BTreeMap::new());
            let mut names = Vec::new();
            pattern_vars(&arm.pattern, &mut names);
            let ids: Vec<String> = names
                .iter()
                .map(|(n, at)| self.declare_borrower(n, *at, &site, &roots))
                .collect();
            let mut arm_live = self.expr(&arm.body, live.clone());
            if let Some(guard) = &arm.guard {
                arm_live.extend(before.iter().cloned());
                arm_live = self.expr(guard, arm_live);
            }
            for id in &ids {
                Self::kill(&mut arm_live, id);
            }
            self.scopes.pop();
            before.extend(arm_live);
        }
        Self::end_borrows(&mut before, &site);
        self.expr(scrutinee, before)
    }
}

fn pattern_vars<'p>(pat: &'p Pattern, out: &mut Vec<(&'p str, Span)>) {
    match pat {
        Pattern::Var(name, at) => out.push((name, *at)),
        Pattern::Tuple(pats, _) | Pattern::Enum { fields: pats, .. } => {
            pats.iter().for_each(|p| pattern_vars(p, out));
        }
        Pattern::Struct { fields, .. } => fields.iter().for_each(|(_, p)| pattern_vars(p, out)),
        Pattern::Wildcard(_) | Pattern::Unit(_) | Pattern::Int(..) | Pattern::Bool(..) => {}
    }
}

// ============================================================================
// Function Lowering (AST -> Cranelift IR)
// ============================================================================

struct FnLowerer<'a, 'b, 'p> {
    builder: &'a mut FunctionBuilder<'b>,
    module: &'a mut ObjectModule,
    runtime: &'a mut RuntimeImports,
    fns: &'a mut FnTable<'p>,
    decls: &'a TypeDecls,
    alloc: &'a AllocInfo,
    /// The concrete types of this instance's type parameters.
    ty_params: BTreeMap<String, ClType>,
    /// See [`Liveness`].
    live_after: &'a BTreeMap<ReadKey, BTreeSet<String>>,
    /// Whether an array can be reached from each variable bound so far, by [`binding_key`].
    reaching: BTreeMap<String, bool>,
    /// Maintain `shared` bits and copy a shared array before writing to it. Together with
    /// [`Self::mark`] this keeps the invariant that a block with a clear bit has exactly one live
    /// reference, so arrays keep the evaluator's value semantics.
    cow: bool,
    /// Set when a second reference may have been created, whether or not `cow` is on.
    sharing: &'a mut bool,
    ptr_ty: Type,
    int_width: IntWidth,
    ret_ty: ClType,
    sret_ptr: Option<Value>,
    fn_scope_mark: Option<Value>,
    scopes: Vec<BTreeMap<String, Local>>,
    loop_stack: Vec<LoopFrame>,
    terminated: bool,
    overflow_trap: bool,
    proven_no_overflow: &'a BTreeSet<String>,
}

impl<'p> FnLowerer<'_, '_, 'p> {
    fn int_ir_ty(&self) -> Type {
        int_ir_type(self.int_width)
    }

    fn push_scope(&mut self) {
        self.scopes.push(BTreeMap::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn local(&self, name: &str) -> Option<&Local> {
        self.scopes.iter().rev().find_map(|scope| scope.get(name))
    }

    fn lookup_var(&self, name: &str) -> Option<(ClType, VarSlot)> {
        self.local(name).map(|l| (l.ty.clone(), l.slot.clone()))
    }

    fn resolve(&self, ty: &TypeExpr) -> Result<ClType, String> {
        self.decls.resolve_in(ty, &self.ty_params)
    }

    fn current_array_var_names(&self) -> BTreeSet<String> {
        let mut names = BTreeSet::new();
        for scope in &self.scopes {
            for (k, local) in scope {
                if local.ty.contains_ptr() {
                    names.insert(k.clone());
                }
            }
        }
        names
    }

    fn current_outer_array_slots(&self) -> Vec<(ClType, VarSlot)> {
        let mut slots = Vec::new();
        for scope in &self.scopes {
            for local in scope.values() {
                if local.ty.contains_ptr() {
                    slots.push((local.ty.clone(), local.slot.clone()));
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
            val.collect_block_ptrs(ty, &mut keep_ptrs);
        }
        self.emit_scope_release_keep_ptrs(mark, &keep_ptrs)
    }

    fn emit_fn_scope_release_for_return(&mut self, ret_val: &ClVal) -> Result<(), String> {
        let Some(mark) = self.fn_scope_mark else {
            return Ok(());
        };
        let mut keep_ptrs = Vec::new();
        ret_val.collect_block_ptrs(&self.ret_ty, &mut keep_ptrs);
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
            | ClType::Array(_)
            | ClType::Boxed { .. } => {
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

    fn declare_binding(
        &mut self,
        name: &str,
        ty: ClType,
        val: &ClVal,
        owned: bool,
    ) -> Result<(), String> {
        if name == "_" {
            return Ok(());
        }
        let slot = self.alloc_slot(&ty)?;
        self.write_slot(&slot, val)?;
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name.to_string(), Local { ty, slot, owned });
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
        sig: &FnSigInfo,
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
        let abi_params = if sig.uses_sret {
            self.sret_ptr = Some(block_params[0]);
            &block_params[1..]
        } else {
            &block_params[..]
        };
        let mut flat_param_tys = Vec::new();
        for p_ty in &sig.param_tys {
            p_ty.flatten_ir_types(self.ptr_ty, self.int_width, &mut flat_param_tys);
        }
        let joined_params = join_abi_values(self.builder, &flat_param_tys, abi_params)?;
        let mut cursor = 0usize;
        for ((p, p_ty), owned) in f.params.iter().zip(&sig.param_tys).zip(&sig.owned_params) {
            let val = ClVal::unflatten(p_ty, &joined_params, &mut cursor)?;
            self.declare_binding(&p.name, p_ty.clone(), &val, *owned)?;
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
            ClType::Array(_) | ClType::Boxed { .. } => {
                Ok(ClVal::Scalar(self.builder.ins().iconst(self.ptr_ty, 0)))
            }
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
                span,
                ..
            } => {
                if grade.is_erased() || ty.as_ref().is_some_and(TypeExpr::is_view) {
                    return Ok(());
                }
                let hint = match ty {
                    Some(t) => Some(self.resolve(t)?),
                    None => None,
                };
                let local_place = borrowing_let(stmt)
                    .and_then(|(place, _)| place_root(place))
                    .is_some_and(|root| self.local(root).is_some());
                let (val_ty, val, owned) = if local_place {
                    self.lower_place(value)?
                } else {
                    let (ty, val) = self.lower_expr(value, hint.as_ref())?;
                    (ty, val, true)
                };
                let target_ty = hint.unwrap_or_else(|| val_ty.clone());
                let coerced = self.coerce_val(val, &val_ty, &target_ty)?;
                self.note_binding(name, *span, &target_ty);
                self.declare_binding(name, target_ty, &coerced, owned)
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
                    Some(t) => Some(self.resolve(t)?),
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
                    self.declare_binding(&b.name, et, &ev, true)?;
                }
                Ok(())
            }
            Stmt::FieldAssign { target, field, value, .. } => {
                let (var_ty, slot) = self
                    .lookup_var(target)
                    .ok_or_else(|| format!("field assign to unknown variable `{target}`"))?;
                let flat = self.decls.unfold(&var_ty)?;
                let ClType::Nominal { shape: Shape::Struct(names), layout, .. } = &flat else {
                    return Err(format!("field assign on non-struct `{target}`"));
                };
                let idx = names
                    .iter()
                    .position(|n| n == field)
                    .ok_or_else(|| format!("`{target}` has no field `{field}`"))?;
                let (val_ty, val) = self.lower_expr(value, Some(&layout[idx]))?;
                let coerced = self.coerce_val(val, &val_ty, &layout[idx])?;
                if let VarSlot::Tuple(slots) = &slot {
                    return self.write_slot(&slots[idx], &coerced);
                }
                let old = self.read_slot(&slot);
                let mut fields = self.unboxed_fields(&var_ty, &old, true)?;
                fields[idx] = coerced;
                let updated = self.boxed(&var_ty, fields)?;
                self.write_slot(&slot, &updated)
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
                span,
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
                let (idx_ty, idx_val) = self.lower_expr(index, Some(&ClType::Int))?;
                let idx_s = idx_val.as_scalar()?;
                let (val_ty, val) = self.lower_expr(value, Some(&elem_ty))?;
                let coerced = self.coerce_val(val, &val_ty, &elem_ty)?;
                let held = self.read_slot(&slot);
                if !self.local(target).is_some_and(|l| l.owned)
                    || self.is_live_after(&written_while_borrowed(target, *span))
                {
                    self.mark(&arr_ty, &held)?;
                }
                let arr_ptr = self.writable(held.as_scalar()?)?;
                if self.cow {
                    self.write_slot(&slot, &ClVal::Scalar(arr_ptr))?;
                }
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
                    && block_may_alloc(body, self.alloc);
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
                    && block_may_alloc(body, self.alloc);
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
                    let slot = VarSlot::Scalar(iter_var);
                    scope.insert(var.clone(), Local { ty: ClType::Int, slot, owned: true });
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
                    && block_may_alloc(body, self.alloc);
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
                    Some(t) if t.is_int_like() => t.clone(),
                    _ => ClType::Int,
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
                if self.local(name).is_none() {
                    if self.is_enum_path(name) {
                        return self.lower_enum_ctor(name, &[], hint);
                    }
                    return Err(format!("unknown variable `{name}` in Cranelift lowering"));
                }
                self.lower_place_value(expr)
            }
            Expr::Match { scrutinee, arms, .. } => self.lower_match(scrutinee, arms, hint),
            Expr::StructLit { name, fields, base, .. } => {
                let ty = match self.nominal_type(name, hint) {
                    Ok(ty) => ty,
                    Err(e) => self.infer(expr, true).ok_or(e)?,
                };
                let flat = self.decls.unfold(&ty)?;
                let ClType::Nominal { shape: Shape::Struct(names), layout, .. } = &flat else {
                    return Err(format!("`{name}` is not a struct"));
                };
                let mut vals: Vec<Option<ClVal>> = match base {
                    Some(b) => {
                        let (b_ty, b_val) = self.lower_expr(b, Some(&ty))?;
                        let b_val = self.coerce_val(b_val, &b_ty, &ty)?;
                        self.unboxed_fields(&ty, &b_val, true)?.into_iter().map(Some).collect()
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
                let val = self.boxed(&ty, vals)?;
                Ok((ty, val))
            }
            Expr::Unary { op, operand, .. } => {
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
            Expr::Call { callee, args, .. } => self.lower_call(expr, callee, args, hint),
            Expr::MethodCall {
                receiver,
                method,
                args,
                ..
            } => self.lower_method_call(expr, receiver, method, args),
            Expr::Index { .. } | Expr::Field { .. } => self.lower_place_value(expr),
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
                let arr_ptr = self.emit_alloc(len_val, &final_elem_ty)?;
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
            Some(h @ (ClType::Nominal { name: n, .. } | ClType::Boxed { name: n, .. })) if n == name => {
                Ok(h.clone())
            }
            _ => self.decls.nominal(name, &[]),
        }
    }

    /// The static type of `e` as far as it is evident without an expected type. With `literals`,
    /// integer literals count as `Int`; otherwise their type is left open.
    fn infer(&self, e: &Expr, literals: bool) -> Option<ClType> {
        match e {
            Expr::Unit(_) => Some(ClType::Unit),
            Expr::Int(..) => literals.then_some(ClType::Int),
            Expr::Bool(..) => Some(ClType::Bool),
            Expr::Float(..) => Some(ClType::Float),
            Expr::Var(name, _) => match self.local(name) {
                Some(l) => Some(l.ty.clone()),
                None => self.infer_ctor(name, &[], literals),
            },
            Expr::Unary { operand, .. } => self.infer(operand, literals),
            Expr::Binary { op, lhs, rhs, .. } => match op {
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                    self.infer(lhs, false).or_else(|| self.infer(rhs, literals))
                }
                BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr => {
                    self.infer(lhs, literals)
                }
                _ => Some(ClType::Bool),
            },
            Expr::Tuple(elems, _) => Some(ClType::Tuple(
                elems.iter().map(|e| self.infer(e, literals)).collect::<Option<_>>()?,
            )),
            Expr::ArrayLit(elems, _) => {
                Some(ClType::Array(Box::new(self.infer(elems.first()?, literals)?)))
            }
            Expr::StructLit { name, fields, base, .. } => {
                if let Some(b) = base {
                    return self.infer(b, literals);
                }
                let decl = self.decls.structs.get(name)?;
                let mut bound = BTreeMap::new();
                for (fname, e) in fields {
                    if let (Some(f), Some(t)) =
                        (decl.fields.iter().find(|f| f.name == *fname), self.infer(e, literals))
                    {
                        self.decls.unify(&f.ty, &t, &decl.type_params, &mut bound);
                    }
                }
                self.instantiated(name, &decl.type_params, &bound)
            }
            Expr::Field { base, field, .. } => {
                let flat = self.decls.unfold(&self.infer(base, literals)?).ok()?;
                let i = field_index(&flat, field).ok()?;
                match flat {
                    ClType::Tuple(elems) | ClType::Nominal { layout: elems, .. } => elems.get(i).cloned(),
                    _ => None,
                }
            }
            Expr::Index { base, .. } => array_elem(&self.infer(base, literals)?).ok().cloned(),
            Expr::MethodCall { receiver, method, .. } => match method.as_str() {
                "len" => Some(ClType::Int),
                "get" => array_elem(&self.infer(receiver, literals)?).ok().cloned(),
                _ => self.infer(receiver, literals),
            },
            Expr::Call { callee, args, .. } => self.infer_call(callee, args, literals),
            Expr::Block(b) | Expr::Region { body: b, .. } if b.stmts.is_empty() => {
                self.infer(b.tail_expr.as_deref()?, literals)
            }
            _ => None,
        }
    }

    fn infer_call(&self, callee: &str, args: &[Expr], literals: bool) -> Option<ClType> {
        let arg = |i: usize| args.get(i).and_then(|a| self.infer(a, literals));
        match callee {
            "sqrt_f64" | "abs_f64" | "int_to_float" => Some(ClType::Float),
            "float_to_int" | "Array::len" | "vec_len" => Some(ClType::Int),
            "declassify_ct" | "Array::clone" | "vec_push" | "vec_set" => arg(0),
            "Array::fill" => Some(ClType::Array(Box::new(arg(1)?))),
            "vec_get" => array_elem(&arg(0)?).ok().cloned(),
            "vec_pop" => {
                let arr = arg(0)?;
                let elem = array_elem(&arr).ok()?.clone();
                Some(ClType::Tuple(vec![arr, elem]))
            }
            "carry_split" | "carry_split_signed" => {
                Some(ClType::Tuple(vec![ClType::Int, ClType::Int]))
            }
            _ => {
                if self.is_enum_path(callee) {
                    return self.infer_ctor(callee, args, literals);
                }
                let f = *self.fns.decls.get(callee)?;
                if f.type_params.is_empty() {
                    return Some(self.fns.sigs.get(callee)?.ret_ty.clone());
                }
                let mut bound = BTreeMap::new();
                self.bind_from_args(f, args, literals, &mut bound);
                self.decls.resolve_in(&f.ret_ty, &bound).ok()
            }
        }
    }

    fn infer_ctor(&self, path: &str, args: &[Expr], literals: bool) -> Option<ClType> {
        let (owner, variant) = path.rsplit_once("::")?;
        let decl = self.decls.enums.get(owner)?;
        let fields = &decl.variants.iter().find(|v| v.name == variant)?.fields;
        let mut bound = BTreeMap::new();
        for (f, a) in fields.iter().zip(args) {
            if let Some(t) = self.infer(a, literals) {
                self.decls.unify(f, &t, &decl.type_params, &mut bound);
            }
        }
        self.instantiated(owner, &decl.type_params, &bound)
    }

    fn instantiated(
        &self,
        name: &str,
        type_params: &[String],
        bound: &BTreeMap<String, ClType>,
    ) -> Option<ClType> {
        let args: Vec<ClType> =
            type_params.iter().map(|p| bound.get(p).cloned()).collect::<Option<_>>()?;
        self.decls.nominal(name, &args).ok()
    }

    fn bind_from_args(
        &self,
        f: &FnDecl,
        args: &[Expr],
        literals: bool,
        bound: &mut BTreeMap<String, ClType>,
    ) {
        for (p, a) in f.params.iter().zip(args) {
            if let Some(t) = self.infer(a, literals) {
                self.decls.unify(&p.ty, &t, &f.type_params, bound);
            }
        }
    }

    /// Lowers the arguments of a call to a user function, picking the instance to call when it is
    /// generic: type arguments come from the arguments' types, then from the expected result,
    /// then from literals.
    fn lower_fn_args(
        &mut self,
        callee: &str,
        args: &[Expr],
        hint: Option<&ClType>,
    ) -> Result<(FnSigInfo, Vec<Value>), String> {
        let f: &'p FnDecl = self
            .fns
            .decls
            .get(callee)
            .copied()
            .ok_or_else(|| format!("unknown function `{callee}` in Cranelift backend"))?;
        if f.params.len() != args.len() {
            return Err(format!(
                "function `{callee}` expects {} arg(s), got {}",
                f.params.len(),
                args.len()
            ));
        }
        let mut bound = BTreeMap::new();
        if !f.type_params.is_empty() {
            self.bind_from_args(f, args, false, &mut bound);
            if let Some(h) = hint {
                self.decls.unify(&f.ret_ty, h, &f.type_params, &mut bound);
            }
            self.bind_from_args(f, args, true, &mut bound);
        }
        let mut flat = Vec::new();
        for (i, (arg, p)) in args.iter().zip(&f.params).enumerate() {
            let known = self.decls.resolve_in(&p.ty, &bound);
            let hint = known.as_ref().ok();
            let (at, av) = if param_is_owned(p) {
                self.lower_expr(arg, hint)?
            } else {
                self.lower_borrow(arg, &args[i + 1..], hint)?
            };
            let param_ty = match known {
                Ok(t) => t,
                Err(_) => {
                    self.decls.unify(&p.ty, &at, &f.type_params, &mut bound);
                    self.decls.resolve_in(&p.ty, &bound)?
                }
            };
            self.coerce_val(av, &at, &param_ty)?.flatten_values(&mut flat);
        }
        let sig = if f.type_params.is_empty() {
            self.fns.sigs[callee].clone()
        } else {
            if let Some(p) = f.type_params.iter().find(|p| !bound.contains_key(*p)) {
                return Err(format!(
                    "cannot infer type parameter `{p}` of generic function `{callee}` here in the \
                     Cranelift backend; annotate the binding or an argument"
                ));
            }
            self.fns.instance(self.module, self.decls, f, bound)?
        };
        Ok((sig, flat))
    }

    /// Lowers `v` and the operands of `vec_push(v, x)`, `vec_set(v, i, x)` or
    /// `v.set_inplace(i, x)`; the last operand is the element.
    fn lower_update_operands(
        &mut self,
        receiver: &Expr,
        rest: &[Expr],
        hint: Option<&ClType>,
    ) -> Result<(ClType, Value, Vec<TypedVal>), String> {
        let receiver_last = reads_receiver_last(receiver, rest);
        let before = if receiver_last { None } else { Some(self.lower_expr(receiver, hint)?) };
        let arr_ty = match &before {
            Some((ty, _)) => ty.clone(),
            None => self.infer(receiver, true).ok_or("unknown vector in Cranelift backend")?,
        };
        let elem_ty = array_elem(&arr_ty)?;
        let mut operands = Vec::with_capacity(rest.len());
        for (i, e) in rest.iter().enumerate() {
            let want = if i + 1 == rest.len() { elem_ty } else { &ClType::Int };
            let (ty, val) = self.lower_expr(e, Some(want))?;
            operands.push(if i + 1 == rest.len() {
                (elem_ty.clone(), self.coerce_val(val, &ty, elem_ty)?)
            } else {
                (ty, val)
            });
        }
        let (_, val) = match before {
            Some(lowered) => lowered,
            None => self.lower_expr(receiver, hint)?,
        };
        Ok((arr_ty, val.as_scalar()?, operands))
    }

    fn is_live_after(&self, key: &ReadKey) -> bool {
        self.live_after.get(key).is_some_and(|why| {
            why.iter().any(|b| b.is_empty() || self.reaching.get(b).copied().unwrap_or(true))
        })
    }

    fn note_binding(&mut self, name: &str, at: Span, ty: &ClType) {
        self.reaching.insert(binding_key(name, at), self.decls.reaches_array(ty));
    }

    /// Lowers a place expression without creating a reference. The flag says whether the result
    /// is the storage's only reference left (the variable it came from is not read again), i.e.
    /// whether the caller may take it over.
    fn lower_place(&mut self, e: &Expr) -> Result<(ClType, ClVal, bool), String> {
        match e {
            Expr::Var(name, at) if self.local(name).is_some() => {
                let Local { ty, slot, owned } = self.local(name).expect("guarded").clone();
                let owned = owned && !self.is_live_after(&(at.line, at.col, name.clone()));
                Ok((ty, self.read_slot(&slot), owned))
            }
            Expr::Field { base, field, span } => {
                let (base_ty, base_val, owned) = match &**base {
                    Expr::Var(name, _) if self.local(name).is_some() => {
                        let Local { ty, slot, owned } = self.local(name).expect("guarded").clone();
                        let key = (span.line, span.col, format!("{name}.{field}"));
                        let owned = owned && !self.is_live_after(&key);
                        (ty, self.read_slot(&slot), owned)
                    }
                    _ => self.lower_place(base)?,
                };
                let flat = self.decls.unfold(&base_ty)?;
                let idx = field_index(&flat, field)?;
                let (ClType::Tuple(tys) | ClType::Nominal { layout: tys, .. }) = &flat else {
                    return Err(format!("field access `.{field}` on `{base_ty:?}`"));
                };
                let val = match &base_val {
                    ClVal::Tuple(vals) => vals[idx].clone(),
                    _ => self.load_cell_field(base_val.as_scalar()?, &flat, idx, owned)?,
                };
                Ok((tys[idx].clone(), val, owned))
            }
            Expr::MethodCall { receiver, method, .. } if method == "borrow" => {
                self.lower_place(receiver)
            }
            Expr::MethodCall { receiver, method, args, .. } if method == "get" && args.len() == 1 => {
                self.lower_element(receiver, &args[0])
            }
            Expr::Index { base, index, .. } => self.lower_element(base, index),
            Expr::Call { callee, args, .. } if callee == "vec_get" && args.len() == 2 => {
                self.lower_element(&args[0], &args[1])
            }
            _ => self.lower_expr(e, None).map(|(ty, val)| (ty, val, true)),
        }
    }

    fn lower_element(&mut self, base: &Expr, index: &Expr) -> Result<(ClType, ClVal, bool), String> {
        let (base_ty, base_val) = self.lower_borrow(base, std::slice::from_ref(index), None)?;
        let elem_ty = array_elem(&base_ty)?.clone();
        let (idx_ty, idx_val) = self.lower_expr(index, Some(&ClType::Int))?;
        let val = self.emit_array_load(base_val.as_scalar()?, idx_val.as_scalar()?, &idx_ty, &elem_ty)?;
        Ok((elem_ty, val, false))
    }

    /// Lowers a place expression used as a value: a new reference, unless it can be taken over.
    fn lower_place_value(&mut self, e: &Expr) -> Result<(ClType, ClVal), String> {
        let (ty, val, owned) = self.lower_place(e)?;
        if !owned {
            self.mark(&ty, &val)?;
        }
        Ok((ty, val))
    }

    /// Lowers an operand that is only read while `rest` is evaluated and the operation performed.
    /// If `rest` could take over (and so overwrite) the same storage, it counts as a reference.
    fn lower_borrow(
        &mut self,
        e: &Expr,
        rest: &[Expr],
        hint: Option<&ClType>,
    ) -> Result<(ClType, ClVal), String> {
        match place_root(e) {
            Some(root) if self.local(root).is_some() && !rest.iter().any(|r| self.may_move(r, root)) => {
                self.lower_place(e).map(|(ty, val, _)| (ty, val))
            }
            _ => self.lower_expr(e, hint),
        }
    }

    /// Whether evaluating `e` may read `var` as a value (rather than borrow from it) or assign it.
    fn may_move(&self, e: &Expr, var: &str) -> bool {
        match e {
            Expr::Var(name, _) => {
                name == var && self.local(name).is_none_or(|l| self.decls.reaches_array(&l.ty))
            }
            Expr::Field { .. } | Expr::Index { .. }
                if self.infer(e, true).is_some_and(|t| !self.decls.reaches_array(&t)) =>
            {
                self.borrow_may_move(e, var)
            }
            Expr::Call { callee, args, .. } => args.iter().enumerate().any(|(i, a)| {
                let borrowed = match self.fns.decls.get(callee.as_str()) {
                    Some(f) => f.params.get(i).is_some_and(|p| !param_is_owned(p)),
                    None => {
                        i == 0
                            && matches!(
                                callee.as_str(),
                                "Array::len" | "Array::clone" | "vec_len" | "vec_get"
                            )
                    }
                };
                if borrowed { self.borrow_may_move(a, var) } else { self.may_move(a, var) }
            }),
            Expr::MethodCall { receiver, method, args, .. } if method == "len" => {
                self.borrow_may_move(receiver, var) || args.iter().any(|a| self.may_move(a, var))
            }
            _ => operands(e).is_none_or(|ops| ops.into_iter().any(|op| self.may_move(op, var))),
        }
    }

    fn borrow_may_move(&self, e: &Expr, var: &str) -> bool {
        match e {
            Expr::Var(..) => false,
            Expr::Field { base, .. } => self.borrow_may_move(base, var),
            Expr::Index { base, index, .. } => {
                self.borrow_may_move(base, var) || self.may_move(index, var)
            }
            _ => self.may_move(e, var),
        }
    }

    fn call_rt(&mut self, id: FuncId, args: &[Value]) -> Vec<Value> {
        let fref = self.module.declare_func_in_func(id, self.builder.func);
        let call = self.builder.ins().call(fref, args);
        self.builder.inst_results(call).to_vec()
    }

    /// The pointers in `val` through which an array can be reached.
    fn sharable_ptrs(&self, ty: &ClType, val: &ClVal, out: &mut Vec<Value>) {
        match (ty, val) {
            (ClType::Tuple(ts) | ClType::Nominal { layout: ts, .. }, ClVal::Tuple(vs)) => {
                for (t, v) in ts.iter().zip(vs) {
                    self.sharable_ptrs(t, v, out);
                }
            }
            (_, ClVal::Scalar(v)) if self.decls.reaches_array(ty) => out.push(*v),
            _ => {}
        }
    }

    /// Records that `val` now has a second live reference. Only the blocks it points to directly
    /// are flagged; those further down are flagged when they are read out of a flagged one.
    fn mark(&mut self, ty: &ClType, val: &ClVal) -> Result<(), String> {
        let mut ptrs = Vec::new();
        self.sharable_ptrs(ty, val, &mut ptrs);
        *self.sharing |= !ptrs.is_empty();
        if self.cow {
            let id = self.runtime.mark_shared(self.module)?;
            for ptr in ptrs {
                self.call_rt(id, &[ptr]);
            }
        }
        Ok(())
    }

    /// The array `ptr`, or a fresh copy of it if it is shared, ready to be written in place.
    fn writable(&mut self, ptr: Value) -> Result<Value, String> {
        if !self.cow {
            return Ok(ptr);
        }
        let shared =
            self.builder.ins().load(types::I32, MemFlagsData::trusted(), ptr, BLOCK_SHARED_OFFSET);
        let copy = self.builder.create_block();
        let done = self.builder.create_block();
        self.builder.append_block_param(done, self.ptr_ty);
        self.builder.set_cold_block(copy);
        self.builder.ins().brif(shared, copy, &[], done, &[BlockArg::Value(ptr)]);
        self.builder.seal_block(copy);
        self.builder.switch_to_block(copy);
        let clone = self.runtime.array_clone(self.module)?;
        let fresh = self.call_rt(clone, &[ptr])[0];
        self.builder.ins().jump(done, &[BlockArg::Value(fresh)]);
        self.builder.seal_block(done);
        self.builder.switch_to_block(done);
        Ok(self.builder.block_params(done)[0])
    }

    /// An existing block was given a new element; if that holds block pointers, scope release must
    /// look for live blocks in it.
    fn note_store(&mut self, ptr: Value, elem_ty: &ClType) -> Result<(), String> {
        if elem_ty.contains_ptr() {
            let id = self.runtime.note_store(self.module)?;
            self.call_rt(id, &[ptr]);
        }
        Ok(())
    }

    fn load_len(&mut self, ptr: Value) -> Value {
        // A read-only load may be moved past a call that grows the vector in place.
        let flags = if self.alloc.grows {
            MemFlagsData::trusted()
        } else {
            MemFlagsData::trusted().with_readonly()
        };
        self.builder.ins().load(types::I64, flags, ptr, 0)
    }

    /// Allocates a zeroed block of `len` elements, describing where its elements hold pointers.
    fn emit_alloc(&mut self, len: Value, elem_ty: &ClType) -> Result<Value, String> {
        let size = self.builder.ins().iconst(types::I64, elem_ty.elem_size_bytes(self.int_width));
        let offsets = elem_ty.ptr_offsets(self.int_width);
        if offsets.is_empty() {
            let id = self.runtime.array_alloc(self.module)?;
            return Ok(self.call_rt(id, &[len, size])[0]);
        }
        let words: Vec<i32> = std::iter::once(offsets.len() as i32).chain(offsets).collect();
        let name = words.iter().fold("qme_desc".to_string(), |n, w| format!("{n}_{w}"));
        let bytes = words.iter().flat_map(|w| w.to_ne_bytes()).collect();
        let desc = self.static_addr(&name, false, bytes)?;
        let id = self.runtime.block_alloc(self.module)?;
        Ok(self.call_rt(id, &[len, size, desc])[0])
    }

    fn static_addr(&mut self, name: &str, writable: bool, bytes: Vec<u8>) -> Result<Value, String> {
        let id = self.runtime.static_data(self.module, name, writable, bytes)?;
        let gv = self.module.declare_data_in_func(id, self.builder.func);
        Ok(self.builder.ins().symbol_value(self.ptr_ty, gv))
    }

    /// The value of type `ty` with the given fields (for an enum, tag first): a fresh heap cell if
    /// `ty` is recursive.
    fn boxed(&mut self, ty: &ClType, fields: Vec<ClVal>) -> Result<ClVal, String> {
        if !matches!(ty, ClType::Boxed { .. }) {
            return Ok(ClVal::Tuple(fields));
        }
        let cell = self.decls.unfold(ty)?;
        let one = self.builder.ins().iconst(types::I64, 1);
        let ptr = self.emit_alloc(one, &cell)?;
        let zero = self.builder.ins().iconst(types::I64, 0);
        self.emit_array_store_unchecked(ptr, zero, &cell, &ClVal::Tuple(fields))?;
        Ok(ClVal::Scalar(ptr))
    }

    /// The inverse of [`Self::boxed`]. `owned`: `val` is given up in the process.
    fn unboxed_fields(&mut self, ty: &ClType, val: &ClVal, owned: bool) -> Result<Vec<ClVal>, String> {
        if let ClVal::Tuple(fields) = val {
            return Ok(fields.clone());
        }
        let cell = self.decls.unfold(ty)?;
        let ClType::Nominal { layout, .. } = &cell else {
            return Err(format!("expected a struct or enum, got `{ty:?}`"));
        };
        let ptr = val.as_scalar()?;
        (0..layout.len()).map(|i| self.load_cell_field(ptr, &cell, i, owned)).collect()
    }

    /// Field `i` of the heap cell `ptr`. When the cell is being given up (`owned`), a second
    /// reference to the cell amounts to a second reference to the field.
    fn load_cell_field(
        &mut self,
        ptr: Value,
        cell: &ClType,
        i: usize,
        owned: bool,
    ) -> Result<ClVal, String> {
        let ClType::Nominal { layout, .. } = cell else {
            return Err(format!("`{cell:?}` is not a heap cell"));
        };
        let (mut before, mut ir_tys) = (Vec::new(), Vec::new());
        for t in &layout[..i] {
            t.flatten_ir_types(self.ptr_ty, self.int_width, &mut before);
        }
        layout[i].flatten_ir_types(self.ptr_ty, self.int_width, &mut ir_tys);
        let (offsets, _) = cell.inline_layout(self.int_width);
        let loaded: Vec<Value> = ir_tys
            .into_iter()
            .zip(&offsets[before.len()..])
            .map(|(ir_ty, off)| {
                let at = BLOCK_HEADER_BYTES as i32 + off;
                self.builder.ins().load(ir_ty, MemFlagsData::trusted(), ptr, at)
            })
            .collect();
        let val = ClVal::unflatten(&layout[i], &loaded, &mut 0)?;
        if owned && self.cow {
            let mut ptrs = Vec::new();
            self.sharable_ptrs(&layout[i], &val, &mut ptrs);
            let id = self.runtime.inherit_shared(self.module)?;
            for child in ptrs {
                self.call_rt(id, &[ptr, child]);
            }
        }
        Ok(val)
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
        let ty = match self.nominal_type(owner, hint) {
            Ok(ty) => ty,
            Err(e) => self.infer_ctor(path, args, true).ok_or(e)?,
        };
        let flat = self.decls.unfold(&ty)?;
        let ClType::Nominal { shape: Shape::Enum(arms), layout, .. } = &flat else {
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
        if matches!(ty, ClType::Boxed { .. }) && args.is_empty() {
            // A static cell: a `QmeBlock` with `len` 1 and `pos` -1, then the tag.
            let size = flat.elem_size_bytes(self.int_width);
            let mut bytes = vec![0u8; BLOCK_HEADER_BYTES as usize + size as usize];
            bytes[..8].copy_from_slice(&1i64.to_ne_bytes());
            bytes[8..12].copy_from_slice(&(size as i32).to_ne_bytes());
            bytes[24..32].copy_from_slice(&(-1i64).to_ne_bytes());
            bytes[32..40].copy_from_slice(&(tag as u64).to_ne_bytes());
            let ptr = self.static_addr(&format!("qme_cell_{}::{variant}", ty.key()), true, bytes)?;
            return Ok((ty, ClVal::Scalar(ptr)));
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
        let val = self.boxed(&ty, vals)?;
        Ok((ty, val))
    }

    /// Branches to `fail` unless the conditions gathered so far hold.
    fn require(&mut self, pending: &mut Option<Value>, fail: ClBlock) {
        if let Some(cond) = pending.take() {
            let ok = self.builder.create_block();
            self.builder.ins().brif(cond, ok, &[], fail, &[]);
            self.builder.seal_block(ok);
            self.builder.switch_to_block(ok);
        }
    }

    /// Emits the test for `pat` against `val`, recording the variables it binds. Conditions accumulate in `pending`: tests read only scalars already in hand,
    /// so evaluating them for an inactive enum variant is harmless. A heap cell is different: its
    /// pointer is meaningful only once everything before it has been checked, so those conditions
    /// are branched on first.
    #[allow(clippy::too_many_arguments)]
    fn pattern_test(
        &mut self,
        pat: &Pattern,
        ty: &ClType,
        val: &ClVal,
        owned: bool,
        pending: &mut Option<Value>,
        fail: ClBlock,
        binds: &mut Vec<Bind>,
    ) -> Result<(), String> {
        let mismatch = || format!("pattern `{pat:?}` does not fit a value of type `{ty:?}`");
        let cond = match pat {
            Pattern::Wildcard(_) | Pattern::Unit(_) => return Ok(()),
            Pattern::Var(name, at) => {
                if name != "_" {
                    self.note_binding(name, *at, ty);
                    let local = (ty.clone(), val.clone());
                    binds.push(Bind { name: name.clone(), local, owned });
                }
                return Ok(());
            }
            Pattern::Int(n, _) => {
                let scalar = val.as_scalar()?;
                let ir_ty = ty.ir_scalar_type(self.ptr_ty, self.int_width)?;
                let want = emit_int_const(self.builder, ir_ty, *n);
                self.builder.ins().icmp(IntCC::Equal, scalar, want)
            }
            Pattern::Bool(b, _) => {
                let scalar = val.as_scalar()?;
                self.builder.ins().icmp_imm_u(IntCC::Equal, scalar, i64::from(*b))
            }
            Pattern::Tuple(pats, _) => {
                let (ClType::Tuple(ts), ClVal::Tuple(vs)) = (ty, val) else {
                    return Err(mismatch());
                };
                if ts.len() != pats.len() {
                    return Err(mismatch());
                }
                for ((p, t), v) in pats.iter().zip(ts).zip(vs) {
                    self.pattern_test(p, t, v, owned, pending, fail, binds)?;
                }
                return Ok(());
            }
            Pattern::Struct { fields, .. } => {
                let flat = self.decls.unfold(ty)?;
                let ClType::Nominal { shape: Shape::Struct(names), .. } = &flat else {
                    return Err(mismatch());
                };
                let fields = fields
                    .iter()
                    .map(|(n, p)| Some((names.iter().position(|m| m == n)?, p)))
                    .collect::<Option<Vec<_>>>()
                    .ok_or_else(mismatch)?;
                return self.field_tests(&fields, &flat, val, owned, pending, fail, binds);
            }
            Pattern::Enum { variant, fields, .. } => {
                let flat = self.decls.unfold(ty)?;
                let ClType::Nominal { shape: Shape::Enum(arms), .. } = &flat else {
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
                let have = match val {
                    ClVal::Tuple(vs) => vs[0].as_scalar()?,
                    _ => {
                        self.require(pending, fail);
                        self.load_cell_field(val.as_scalar()?, &flat, 0, false)?.as_scalar()?
                    }
                };
                let is_variant = self.builder.ins().icmp_imm_u(IntCC::Equal, have, tag as i64);
                self.also_require(pending, is_variant);
                let fields: Vec<_> =
                    fields.iter().enumerate().map(|(i, p)| (arm.first + i, p)).collect();
                return self.field_tests(&fields, &flat, val, owned, pending, fail, binds);
            }
        };
        self.also_require(pending, cond);
        Ok(())
    }

    fn also_require(&mut self, pending: &mut Option<Value>, cond: Value) {
        *pending = Some(match *pending {
            Some(prev) => self.builder.ins().band(prev, cond),
            None => cond,
        });
    }

    /// Tests patterns against fields (by layout index) of a struct or enum variant.
    #[allow(clippy::too_many_arguments)]
    fn field_tests(
        &mut self,
        fields: &[(usize, &Pattern)],
        flat: &ClType,
        val: &ClVal,
        owned: bool,
        pending: &mut Option<Value>,
        fail: ClBlock,
        binds: &mut Vec<Bind>,
    ) -> Result<(), String> {
        let ClType::Nominal { layout, .. } = flat else {
            return Err(format!("`{flat:?}` has no fields"));
        };
        for (i, p) in fields {
            if matches!(p, Pattern::Wildcard(_)) {
                continue;
            }
            let field = match val {
                ClVal::Tuple(vs) => vs[*i].clone(),
                _ => {
                    self.require(pending, fail);
                    self.load_cell_field(val.as_scalar()?, flat, *i, owned)?
                }
            };
            self.pattern_test(p, &layout[*i], &field, owned, pending, fail, binds)?;
        }
        Ok(())
    }

    /// `match`: arms are tried in order; each arm's value flows to a merge block. The checker
    /// has proved the arms exhaustive, so falling past the last one is unreachable.
    fn lower_match(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        hint: Option<&ClType>,
    ) -> Result<(ClType, ClVal), String> {
        let (s_ty, s_val, owned) = match place_root(scrutinee) {
            Some(root) if self.local(root).is_some() => self.lower_place(scrutinee)?,
            _ => self.lower_expr(scrutinee, None).map(|(ty, val)| (ty, val, true))?,
        };
        let merge = self.builder.create_block();
        let mut merged_ty: Option<ClType> = hint.cloned();
        let mut merge_has_params = false;
        let mut any_falls = false;

        for arm in arms {
            let next_blk = self.builder.create_block();
            let (mut pending, mut binds) = (None, Vec::new());
            // A guard that takes over a field and then fails would leave nothing for later arms.
            let owned = owned && arm.guard.is_none();
            self.pattern_test(&arm.pattern, &s_ty, &s_val, owned, &mut pending, next_blk, &mut binds)?;
            self.require(&mut pending, next_blk);
            self.terminated = false;
            self.push_scope();
            for Bind { name, local: (ty, val), owned } in binds {
                self.declare_binding(&name, ty, &val, owned)?;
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
            _ => hint.filter(|t| t.is_int_like() || **t == ClType::Float),
        };

        // When `lhs` is a pure integer literal (e.g., `0 < big` where `big: U64`), lower `rhs`
        // first so the literal inherits `rhs`'s exact integer width & signedness!
        let (lt, lv, rt, rv) = if matches!(lhs, Expr::Int(..)) && !matches!(rhs, Expr::Int(..)) {
            let (rt, rv) = self.lower_expr(rhs, op_hint)?;
            let lhs_hint = if rt.is_int_like() || rt == ClType::Float || rt == ClType::Bool {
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

        // Integer arithmetic, bitwise, and comparisons.
        let common = common_int_type(&lt, &rt, self.int_width)?;
        let li = self.coerce_int(l_s, &lt, &common)?;
        let ri = self.coerce_int(r_s, &rt, &common)?;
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
        call: &Expr,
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
                if matches!(target_elem_ty, ClType::Tuple(_) | ClType::Nominal { .. })
                    || target_elem_ty.contains_ptr()
                {
                    // No runtime fill routine for these: allocate, then store in a loop.
                    self.mark(&target_elem_ty, &coerced_init)?;
                    let ptr = self.emit_alloc(len_i64, &target_elem_ty)?;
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
            ("vec_new", 0) => {
                let elem_ty = match hint {
                    Some(ClType::Array(et)) => (**et).clone(),
                    _ => ClType::Int,
                };
                let zero = self.builder.ins().iconst(types::I64, 0);
                let ptr = self.emit_alloc(zero, &elem_ty)?;
                return Ok((ClType::Array(Box::new(elem_ty)), ClVal::Scalar(ptr)));
            }
            ("vec_push", 2) => {
                let (arr_ty, ptr, mut rest) = self.lower_update_operands(&args[0], &args[1..], hint)?;
                let elem_ty = array_elem(&arr_ty)?;
                let (_, val) = rest.remove(0);
                // The element just past the old length; the block itself may be a new one.
                let extend = self.runtime.vec_extend(self.module)?;
                let ptr = self.call_rt(extend, &[ptr])[0];
                let len = self.load_len(ptr);
                let last = self.builder.ins().iadd_imm_s(len, -1);
                self.emit_array_store_unchecked(ptr, last, elem_ty, &val)?;
                self.note_store(ptr, elem_ty)?;
                return Ok((arr_ty, ClVal::Scalar(ptr)));
            }
            ("vec_set", 3) => {
                let (arr_ty, ptr, rest) = self.lower_update_operands(&args[0], &args[1..], hint)?;
                let elem_ty = array_elem(&arr_ty)?;
                let ptr = self.writable(ptr)?;
                let (idx_ty, idx) = &rest[0];
                self.emit_array_store(ptr, idx.as_scalar()?, idx_ty, elem_ty, &rest[1].1)?;
                return Ok((arr_ty, ClVal::Scalar(ptr)));
            }
            ("vec_pop", 1) => {
                let vec_hint = match hint {
                    Some(ClType::Tuple(ts)) => ts.first(),
                    _ => None,
                };
                let (arr_ty, arr_val) = self.lower_expr(&args[0], vec_hint)?;
                let elem_ty = array_elem(&arr_ty)?.clone();
                let out = self.builder.create_sized_stack_slot(StackSlotData::new(
                    StackSlotKind::ExplicitSlot,
                    elem_ty.elem_size_bytes(self.int_width) as u32,
                    4,
                ));
                let out = self.builder.ins().stack_addr(self.ptr_ty, out, 0);
                let pop = self.runtime.vec_pop(self.module)?;
                let ptr = self.call_rt(pop, &[arr_val.as_scalar()?, out])[0];
                let last = self.load_inline(out, &elem_ty)?;
                return Ok((
                    ClType::Tuple(vec![arr_ty, elem_ty]),
                    ClVal::Tuple(vec![ClVal::Scalar(ptr), last]),
                ));
            }
            ("vec_get", 2) => return self.lower_place_value(call),
            ("Array::len" | "vec_len", 1) => {
                let (arr_ty, arr_val) = self.lower_borrow(&args[0], &[], None)?;
                if !matches!(arr_ty, ClType::Array(_)) {
                    return Err(format!("{callee} expected Array, got `{arr_ty:?}`"));
                }
                let len_i64 = self.load_len(arr_val.as_scalar()?);
                let len = self.extend_i64_to_int(len_i64);
                return Ok((ClType::Int, ClVal::Scalar(len)));
            }
            ("Array::clone", 1) => {
                let (arr_ty, arr_val) = self.lower_borrow(&args[0], &[], hint)?;
                *self.sharing |= self.decls.reaches_array(array_elem(&arr_ty)?);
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
        let (sig_info, param_flat_vals) = self.lower_fn_args(callee, args, hint)?;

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
        call: &Expr,
        receiver: &Expr,
        method: &str,
        args: &[Expr],
    ) -> Result<(ClType, ClVal), String> {
        match (method, args.len()) {
            ("borrow", _) | ("get", 1) => self.lower_place_value(call),
            ("len", 0) => {
                let (ty, val) = self.lower_borrow(receiver, &[], None)?;
                array_elem(&ty)?;
                let len_i64 = self.load_len(val.as_scalar()?);
                let len = self.extend_i64_to_int(len_i64);
                Ok((ClType::Int, ClVal::Scalar(len)))
            }
            ("set_inplace", 2) => {
                let (arr_ty, ptr, rest) = self.lower_update_operands(receiver, args, None)?;
                let ptr = self.writable(ptr)?;
                let (idx_ty, idx) = &rest[0];
                self.emit_array_store(ptr, idx.as_scalar()?, idx_ty, array_elem(&arr_ty)?, &rest[1].1)?;
                Ok((arr_ty, ClVal::Scalar(ptr)))
            }
            _ => Err(format!("unsupported method `.{method}` in Cranelift backend")),
        }
    }

    fn emit_bounds_check(
        &mut self,
        arr_ptr: Value,
        idx: Value,
        idx_ty: &ClType,
    ) -> Result<Value, String> {
        let len_i64 = self.load_len(arr_ptr);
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
        let data_ptr = self.builder.ins().iadd_imm_s(arr_ptr, BLOCK_HEADER_BYTES);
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
        let addr = self.emit_array_elem_addr(arr_ptr, idx_i64, elem_ty);
        self.load_inline(addr, elem_ty)
    }

    /// Loads a value of type `ty` stored as an array element at `addr`.
    fn load_inline(&mut self, addr: Value, ty: &ClType) -> Result<ClVal, String> {
        let mut ir_tys = Vec::new();
        ty.flatten_ir_types(self.ptr_ty, self.int_width, &mut ir_tys);
        let (offsets, _) = ty.inline_layout(self.int_width);
        let loaded: Vec<Value> = ir_tys
            .into_iter()
            .zip(offsets)
            .map(|(ir_ty, off)| {
                self.builder.ins().load(ir_ty, MemFlagsData::trusted(), addr, off)
            })
            .collect();
        ClVal::unflatten(ty, &loaded, &mut 0)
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
        self.emit_array_store_unchecked(arr_ptr, idx_i64, elem_ty, val)?;
        self.note_store(arr_ptr, elem_ty)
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

/// Size of `QmeBlock` in the runtime; its `len` is at offset 0 and its `shared` flag at 12.
const BLOCK_HEADER_BYTES: i64 = 32;
const BLOCK_SHARED_OFFSET: i32 = 12;

fn array_elem(ty: &ClType) -> Result<&ClType, String> {
    match ty {
        ClType::Array(elem) => Ok(elem),
        other => Err(format!("expected an Array, got `{other:?}` in Cranelift backend")),
    }
}

/// The position of `field` in the layout of a tuple or struct.
fn field_index(ty: &ClType, field: &str) -> Result<usize, String> {
    let idx = match ty {
        ClType::Tuple(elems) => field.parse().ok().filter(|i| *i < elems.len()),
        ClType::Nominal { shape: Shape::Struct(names), .. } => names.iter().position(|n| n == field),
        _ => None,
    };
    idx.ok_or_else(|| format!("no field `.{field}` on `{ty:?}` in Cranelift backend"))
}

/// Resolves the common integer operand type, preserving unsignedness when an unsigned type
/// (`U64`/`U32`/`U8`) is combined with an untyped/default `Int` literal. Under `IntWidth::I128`,
/// mixing `U64` with `Int` (`I128`) widens `U64` to `I128` rather than truncating `I128`.
fn common_int_type(a: &ClType, b: &ClType, int_width: IntWidth) -> Result<ClType, String> {
    if !a.is_int_like() || !b.is_int_like() {
        return Err(format!("expected integer operands, got `{a:?}` and `{b:?}`"));
    }
    if a == b {
        return Ok(a.clone());
    }
    if int_width == IntWidth::I128
        && ((matches!(a, ClType::U64) && matches!(b, ClType::Int))
            || (matches!(a, ClType::Int) && matches!(b, ClType::U64)))
    {
        return Ok(ClType::Int);
    }
    if matches!(a, ClType::U64) || matches!(b, ClType::U64) {
        return Ok(ClType::U64);
    }
    if matches!(a, ClType::U32) || matches!(b, ClType::U32) {
        return Ok(ClType::U32);
    }
    if matches!(a, ClType::U8) || matches!(b, ClType::U8) {
        return Ok(ClType::U8);
    }
    Ok(ClType::Int)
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
            .iconst(types::I8, i64::from(entry_info.ret_ty.contains_ptr()));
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
