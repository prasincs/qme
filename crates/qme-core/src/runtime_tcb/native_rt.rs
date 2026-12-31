//! Pure-Rust native runtime template for Cranelift-compiled binaries.
//!
//! Replaces the C runtime shim (`RUNTIME_SHIM_C`) with a self-contained Rust
//! `staticlib` using only `std` (`std::alloc`, `std::io`, `std::process`,
//! `std::sync`). This removes any `cc` C-compiler dependency when linking
//! Cranelift object files while keeping `qme-core` itself strictly
//! `#![forbid(unsafe_code)]`.
//!
//! Every exported helper uses the `C` ABI (`#[no_mangle] pub extern "C" fn`)
//! matching the declarations in `qme-harness`'s Cranelift backend, plus basic
//! string helpers (`qme_rt_print_str`, `qme_rt_str_len`, `qme_rt_str_byte_at`,
//! `qme_rt_str_eq`).

#![forbid(unsafe_code)]

/// Self-contained pure-Rust `staticlib` source for the Cranelift native runtime.
pub const NATIVE_RT_SOURCE: &str = r#"
use std::alloc::{alloc, alloc_zeroed, dealloc, Layout};
use std::io::{self, Write};
use std::process::exit;
use std::ptr::{copy_nonoverlapping, write_bytes};
use std::slice;
use std::sync::Mutex;

const HEADER_ALIGN: usize = 16;

#[repr(C, align(16))]
struct QmeArrayHeader {
    len: i64,
    elem_size: i64,
}

const HEADER_SIZE: usize = std::mem::size_of::<QmeArrayHeader>();

struct RtState {
    allocs: Vec<usize>,
    live_allocs: i64,
    live_bytes: i64,
    peak_live_bytes: i64,
}

static STATE: Mutex<RtState> = Mutex::new(RtState {
    allocs: Vec::new(),
    live_allocs: 0,
    live_bytes: 0,
    peak_live_bytes: 0,
});

fn lock_state() -> std::sync::MutexGuard<'static, RtState> {
    match STATE.lock() {
        Ok(guard) => guard,
        Err(poisoned) => poisoned.into_inner(),
    }
}

fn header_layout(len: i64, elem_size: i64) -> Option<(usize, Layout)> {
    if len < 0 || elem_size <= 0 {
        return None;
    }
    let ulen = len as usize;
    let uesz = elem_size as usize;
    let payload = ulen.checked_mul(uesz)?;
    let total = HEADER_SIZE.checked_add(payload)?;
    let layout = Layout::from_size_align(total, HEADER_ALIGN).ok()?;
    Some((total, layout))
}

fn tracked_bytes(len: i64, elem_size: i64) -> i64 {
    let payload = len.saturating_mul(elem_size);
    (HEADER_SIZE as i64).saturating_add(payload)
}

fn track_push(addr: usize, len: i64, elem_size: i64) {
    let mut state = lock_state();
    state.allocs.push(addr);
    state.live_allocs = state.live_allocs.saturating_add(1);
    state.live_bytes = state.live_bytes.saturating_add(tracked_bytes(len, elem_size));
    if state.live_bytes > state.peak_live_bytes {
        state.peak_live_bytes = state.live_bytes;
    }
}

unsafe fn free_header_unchecked(ptr: *mut QmeArrayHeader) -> i64 {
    let hdr = &*ptr;
    let bytes = tracked_bytes(hdr.len, hdr.elem_size);
    if let Some((_, layout)) = header_layout(hdr.len, hdr.elem_size) {
        dealloc(ptr as *mut u8, layout);
    } else {
        eprintln!(
            "qme runtime error: corrupt array header during free (len={}, elem_size={})",
            hdr.len, hdr.elem_size
        );
        exit(101);
    }
    bytes
}

fn free_batch(addrs: Vec<usize>) {
    if addrs.is_empty() {
        return;
    }
    let mut freed_allocs: i64 = 0;
    let mut freed_bytes: i64 = 0;
    for addr in addrs {
        if addr != 0 {
            let bytes = unsafe { free_header_unchecked(addr as *mut QmeArrayHeader) };
            freed_allocs = freed_allocs.saturating_add(1);
            freed_bytes = freed_bytes.saturating_add(bytes);
        }
    }
    let mut state = lock_state();
    state.live_allocs = state.live_allocs.saturating_sub(freed_allocs);
    state.live_bytes = state.live_bytes.saturating_sub(freed_bytes);
}

fn i128_from_parts(lo: u64, hi: i64) -> i128 {
    (((hi as u64) as u128) << 64 | (lo as u128)) as i128
}

fn i128_to_parts(v: i128) -> (u64, i64) {
    let u = v as u128;
    (u as u64, (u >> 64) as i64)
}

#[no_mangle]
pub extern "C" fn qme_rt_array_free(ptr: *mut core::ffi::c_void) {
    if ptr.is_null() {
        return;
    }
    let hdr_ptr = ptr as *mut QmeArrayHeader;
    if !hdr_ptr.is_aligned() {
        let _ = io::stdout().flush();
        eprintln!("qme runtime error: array free on unaligned pointer");
        exit(101);
    }
    let addr = hdr_ptr as usize;
    let layout = {
        let mut state = lock_state();
        let idx = match state.allocs.iter().position(|&a| a == addr) {
            Some(i) => i,
            None => return,
        };
        let (len, elem_size) = unsafe {
            let hdr = &*hdr_ptr;
            (hdr.len, hdr.elem_size)
        };
        let bytes = tracked_bytes(len, elem_size);
        let (_, layout) = match header_layout(len, elem_size) {
            Some(v) => v,
            None => {
                let _ = io::stdout().flush();
                eprintln!(
                    "qme runtime error: corrupt array header during free (len={}, elem_size={})",
                    len, elem_size
                );
                exit(101);
            }
        };
        state.allocs.remove(idx);
        state.live_allocs = state.live_allocs.saturating_sub(1);
        state.live_bytes = state.live_bytes.saturating_sub(bytes);
        layout
    };
    unsafe {
        dealloc(hdr_ptr as *mut u8, layout);
    }
}

#[no_mangle]
pub extern "C" fn qme_rt_scope_mark() -> i64 {
    let state = lock_state();
    state.allocs.len() as i64
}

#[no_mangle]
pub extern "C" fn qme_rt_scope_release(mark: i64) {
    let m = if mark <= 0 { 0 } else { mark as usize };
    let to_free: Vec<usize> = {
        let mut state = lock_state();
        if m >= state.allocs.len() {
            return;
        }
        state.allocs.split_off(m)
    };
    free_batch(to_free);
}

#[no_mangle]
pub extern "C" fn qme_rt_scope_release_keep1(mark: i64, keep: *mut core::ffi::c_void) {
    let m = if mark <= 0 { 0 } else { mark as usize };
    let keep_addr = keep as usize;
    let to_free = {
        let mut state = lock_state();
        if m >= state.allocs.len() {
            return;
        }
        let mut freed = Vec::new();
        let mut write_idx = m;
        let len = state.allocs.len();
        for i in m..len {
            let addr = state.allocs[i];
            if addr == keep_addr {
                state.allocs[write_idx] = addr;
                write_idx += 1;
            } else {
                freed.push(addr);
            }
        }
        state.allocs.truncate(write_idx);
        freed
    };
    free_batch(to_free);
}

#[no_mangle]
pub extern "C" fn qme_rt_scope_release_keep_many(
    mark: i64,
    keeps: *const *mut core::ffi::c_void,
    n_keeps: i64,
) {
    let m = if mark <= 0 { 0 } else { mark as usize };
    let keep_slice: &[*mut core::ffi::c_void] = if keeps.is_null() || n_keeps <= 0 {
        &[]
    } else {
        let count = n_keeps as usize;
        if !keeps.is_aligned()
            || !count
                .checked_mul(std::mem::size_of::<*mut core::ffi::c_void>())
                .is_some_and(|b| b <= isize::MAX as usize)
        {
            let _ = io::stdout().flush();
            eprintln!("qme runtime error: invalid keeps slice pointer or length");
            exit(101);
        }
        unsafe { slice::from_raw_parts(keeps, count) }
    };
    let to_free = {
        let mut state = lock_state();
        if m >= state.allocs.len() {
            return;
        }
        let mut freed = Vec::new();
        let mut write_idx = m;
        let len = state.allocs.len();
        for i in m..len {
            let addr = state.allocs[i];
            let kept = keep_slice.iter().any(|&k| (k as usize) == addr);
            if kept {
                state.allocs[write_idx] = addr;
                write_idx += 1;
            } else {
                freed.push(addr);
            }
        }
        state.allocs.truncate(write_idx);
        freed
    };
    free_batch(to_free);
}

#[no_mangle]
pub extern "C" fn qme_rt_finish_main(entry_returns_array: i8) {
    let _ = io::stdout().flush();
    let check_leaks = std::env::var("QME_CHECK_LEAKS")
        .map(|v| v.starts_with('1'))
        .unwrap_or(false);
    if entry_returns_array == 0 && check_leaks {
        let state = lock_state();
        if state.live_allocs != 0 || state.live_bytes != 0 {
            eprintln!(
                "qme runtime leak check failed: live_allocs={} live_bytes={} peak_bytes={}",
                state.live_allocs, state.live_bytes, state.peak_live_bytes
            );
            exit(102);
        }
    }
    qme_rt_scope_release(0);
    {
        let mut state = lock_state();
        state.allocs = Vec::new();
        if check_leaks && (state.live_allocs != 0 || state.live_bytes != 0) {
            eprintln!(
                "qme runtime leak check failed after cleanup: live_allocs={} live_bytes={}",
                state.live_allocs, state.live_bytes
            );
            exit(102);
        }
        let report_mem = std::env::var("QME_REPORT_MEM")
            .map(|v| v.starts_with('1'))
            .unwrap_or(false);
        if report_mem {
            eprintln!(
                "QME_MEM live_allocs={} live_bytes={} peak_bytes={}",
                state.live_allocs, state.live_bytes, state.peak_live_bytes
            );
        }
    }
}

#[no_mangle]
pub extern "C" fn qme_rt_bounds_panic(idx: i64, len: i64) -> ! {
    let _ = io::stdout().flush();
    eprintln!(
        "qme runtime error: array index {} out of bounds (len {})",
        idx, len
    );
    exit(101);
}

#[no_mangle]
pub extern "C" fn qme_rt_div_zero_panic() -> ! {
    let _ = io::stdout().flush();
    eprintln!("qme runtime error: integer division or remainder by zero");
    exit(101);
}

#[no_mangle]
pub extern "C" fn qme_rt_int_overflow_panic() -> ! {
    let _ = io::stdout().flush();
    eprintln!("qme runtime error: integer overflow");
    exit(101);
}

#[no_mangle]
pub extern "C" fn qme_rt_div_overflow_panic() -> ! {
    let _ = io::stdout().flush();
    eprintln!("qme runtime error: signed integer division or remainder overflow (MIN / -1)");
    exit(101);
}

fn validate_i128_out_ptrs(out_lo: *mut u64, out_hi: *mut i64) {
    if out_lo.is_null() || out_hi.is_null() || !out_lo.is_aligned() || !out_hi.is_aligned() {
        let _ = io::stdout().flush();
        eprintln!("qme runtime error: invalid i128 output pointer (null or unaligned)");
        exit(101);
    }
}

#[no_mangle]
pub extern "C" fn qme_rt_smul_i128_ovf(
    a_lo: u64,
    a_hi: i64,
    b_lo: u64,
    b_hi: i64,
    out_lo: *mut u64,
    out_hi: *mut i64,
) -> i8 {
    validate_i128_out_ptrs(out_lo, out_hi);
    let a = i128_from_parts(a_lo, a_hi);
    let b = i128_from_parts(b_lo, b_hi);
    let (res, ovf) = a.overflowing_mul(b);
    let (r_lo, r_hi) = i128_to_parts(res);
    unsafe {
        *out_lo = r_lo;
        *out_hi = r_hi;
    }
    if ovf { 1 } else { 0 }
}

#[no_mangle]
pub extern "C" fn qme_rt_sdiv_i128(
    a_lo: u64,
    a_hi: i64,
    b_lo: u64,
    b_hi: i64,
    out_lo: *mut u64,
    out_hi: *mut i64,
) {
    validate_i128_out_ptrs(out_lo, out_hi);
    let a = i128_from_parts(a_lo, a_hi);
    let b = i128_from_parts(b_lo, b_hi);
    if b == 0 {
        qme_rt_div_zero_panic();
    }
    if a == i128::MIN && b == -1 {
        qme_rt_div_overflow_panic();
    }
    let (r_lo, r_hi) = i128_to_parts(a / b);
    unsafe {
        *out_lo = r_lo;
        *out_hi = r_hi;
    }
}

#[no_mangle]
pub extern "C" fn qme_rt_srem_i128(
    a_lo: u64,
    a_hi: i64,
    b_lo: u64,
    b_hi: i64,
    out_lo: *mut u64,
    out_hi: *mut i64,
) {
    validate_i128_out_ptrs(out_lo, out_hi);
    let a = i128_from_parts(a_lo, a_hi);
    let b = i128_from_parts(b_lo, b_hi);
    if b == 0 {
        qme_rt_div_zero_panic();
    }
    if a == i128::MIN && b == -1 {
        qme_rt_div_overflow_panic();
    }
    let (r_lo, r_hi) = i128_to_parts(a % b);
    unsafe {
        *out_lo = r_lo;
        *out_hi = r_hi;
    }
}

#[no_mangle]
pub extern "C" fn qme_rt_array_alloc(len: i64, elem_size: i64) -> *mut core::ffi::c_void {
    if len < 0 {
        eprintln!("qme runtime error: negative array length {}", len);
        exit(101);
    }
    if elem_size <= 0 {
        eprintln!("qme runtime error: invalid array element size {}", elem_size);
        exit(101);
    }
    let (total, layout) = match header_layout(len, elem_size) {
        Some(v) => v,
        None => {
            eprintln!(
                "qme runtime error: array allocation size overflow (len={}, elem_size={})",
                len, elem_size
            );
            exit(101);
        }
    };
    let raw = unsafe { alloc_zeroed(layout) };
    if raw.is_null() {
        eprintln!(
            "qme runtime error: array allocation failed (out of memory, bytes={})",
            total
        );
        exit(101);
    }
    let hdr = raw as *mut QmeArrayHeader;
    unsafe {
        hdr.write(QmeArrayHeader { len, elem_size });
    }
    track_push(hdr as usize, len, elem_size);
    hdr as *mut core::ffi::c_void
}

#[no_mangle]
pub extern "C" fn qme_rt_array_fill_i64(len: i64, val: i64) -> *mut core::ffi::c_void {
    let hdr = qme_rt_array_alloc(len, 8) as *mut QmeArrayHeader;
    unsafe {
        let data = hdr.add(1) as *mut i64;
        for i in 0..len as usize {
            data.add(i).write(val);
        }
    }
    hdr as *mut core::ffi::c_void
}

#[no_mangle]
pub extern "C" fn qme_rt_array_fill_i128(len: i64, lo: u64, hi: i64) -> *mut core::ffi::c_void {
    let hdr = qme_rt_array_alloc(len, 16) as *mut QmeArrayHeader;
    let val = i128_from_parts(lo, hi);
    unsafe {
        let data = hdr.add(1) as *mut i128;
        for i in 0..len as usize {
            data.add(i).write(val);
        }
    }
    hdr as *mut core::ffi::c_void
}

#[no_mangle]
pub extern "C" fn qme_rt_array_fill_f64(len: i64, val: f64) -> *mut core::ffi::c_void {
    let hdr = qme_rt_array_alloc(len, 8) as *mut QmeArrayHeader;
    unsafe {
        let data = hdr.add(1) as *mut f64;
        for i in 0..len as usize {
            data.add(i).write(val);
        }
    }
    hdr as *mut core::ffi::c_void
}

#[no_mangle]
pub extern "C" fn qme_rt_array_fill_i32(len: i64, val: i32) -> *mut core::ffi::c_void {
    let hdr = qme_rt_array_alloc(len, 4) as *mut QmeArrayHeader;
    unsafe {
        let data = hdr.add(1) as *mut i32;
        for i in 0..len as usize {
            data.add(i).write(val);
        }
    }
    hdr as *mut core::ffi::c_void
}

#[no_mangle]
pub extern "C" fn qme_rt_array_fill_i8(len: i64, val: i8) -> *mut core::ffi::c_void {
    let hdr = qme_rt_array_alloc(len, 1) as *mut QmeArrayHeader;
    if len > 0 {
        unsafe {
            let data = hdr.add(1) as *mut u8;
            write_bytes(data, val as u8, len as usize);
        }
    }
    hdr as *mut core::ffi::c_void
}

#[no_mangle]
pub extern "C" fn qme_rt_array_clone(src_ptr: *mut core::ffi::c_void) -> *mut core::ffi::c_void {
    if src_ptr.is_null() {
        eprintln!("qme runtime error: array clone on null pointer");
        exit(101);
    }
    let hdr_ptr = src_ptr as *const QmeArrayHeader;
    if !hdr_ptr.is_aligned() {
        let _ = io::stdout().flush();
        eprintln!("qme runtime error: array clone on unaligned pointer");
        exit(101);
    }
    let src = unsafe { &*hdr_ptr };
    let (total, layout) = match header_layout(src.len, src.elem_size) {
        Some(v) => v,
        None => {
            eprintln!("qme runtime error: array clone size overflow");
            exit(101);
        }
    };
    let dst = unsafe { alloc(layout) };
    if dst.is_null() {
        eprintln!("qme runtime error: array clone failed (out of memory)");
        exit(101);
    }
    unsafe {
        copy_nonoverlapping(src_ptr as *const u8, dst, total);
    }
    track_push(dst as usize, src.len, src.elem_size);
    dst as *mut core::ffi::c_void
}

#[no_mangle]
pub extern "C" fn qme_rt_print_i64(v: i64) {
    print!("{}", v);
}

#[no_mangle]
pub extern "C" fn qme_rt_print_i128(lo: u64, hi: i64) {
    print!("{}", i128_from_parts(lo, hi));
}

#[no_mangle]
pub extern "C" fn qme_rt_print_u64(v: u64) {
    print!("{}", v);
}

#[no_mangle]
pub extern "C" fn qme_rt_print_f64(v: f64) {
    let s = format!("{}", v);
    print!("{}", s);
    if v.is_finite() && !s.contains(['.', 'e', 'E']) {
        print!(".0");
    }
}

#[no_mangle]
pub extern "C" fn qme_rt_print_bool(v: i8) {
    print!("{}", if v != 0 { "true" } else { "false" });
}

#[no_mangle]
pub extern "C" fn qme_rt_print_str(ptr: *const u8, len: i64) {
    if len <= 0 {
        return;
    }
    if ptr.is_null() {
        eprintln!("qme runtime error: null string pointer (len {})", len);
        exit(101);
    }
    let ulen = len as usize;
    if ulen > isize::MAX as usize {
        eprintln!("qme runtime error: string length exceeds isize::MAX ({})", len);
        exit(101);
    }
    let bytes = unsafe { slice::from_raw_parts(ptr, ulen) };
    let _ = io::stdout().write_all(bytes);
}

#[no_mangle]
pub extern "C" fn qme_rt_print_unit() {
    print!("()");
}

#[no_mangle]
pub extern "C" fn qme_rt_print_lparen() {
    print!("(");
}

#[no_mangle]
pub extern "C" fn qme_rt_print_rparen() {
    print!(")");
}

#[no_mangle]
pub extern "C" fn qme_rt_print_comma() {
    print!(", ");
}

#[no_mangle]
pub extern "C" fn qme_rt_print_nl() {
    println!();
}

#[no_mangle]
pub extern "C" fn qme_rt_str_len(_ptr: *const u8, len: i64) -> i64 {
    if len < 0 { 0 } else { len }
}

#[no_mangle]
pub extern "C" fn qme_rt_str_byte_at(ptr: *const u8, len: i64, idx: i64) -> i64 {
    if idx < 0 || idx >= len {
        qme_rt_bounds_panic(idx, len);
    }
    if ptr.is_null() {
        qme_rt_bounds_panic(idx, 0);
    }
    unsafe { *ptr.add(idx as usize) as i64 }
}

#[no_mangle]
pub extern "C" fn qme_rt_str_eq(
    a_ptr: *const u8,
    a_len: i64,
    b_ptr: *const u8,
    b_len: i64,
) -> i8 {
    if a_len < 0 || b_len < 0 || a_len != b_len {
        return 0;
    }
    if a_len == 0 && b_len == 0 {
        return 1;
    }
    let ulen = a_len as usize;
    if ulen > isize::MAX as usize || a_ptr.is_null() || b_ptr.is_null() {
        return 0;
    }
    let a = unsafe { slice::from_raw_parts(a_ptr, ulen) };
    let b = unsafe { slice::from_raw_parts(b_ptr, ulen) };
    if a == b { 1 } else { 0 }
}
"#;

#[cfg(test)]
mod tests {
    use super::NATIVE_RT_SOURCE;
    use std::fs;
    use std::process::Command;

    #[test]
    fn native_rt_source_compiles_as_staticlib_without_warnings() {
        let dir = std::env::temp_dir().join(format!(
            "qme_native_rt_test_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_nanos())
                .unwrap_or(0)
        ));
        fs::create_dir_all(&dir).expect("create temp dir");
        let src_path = dir.join("qme_native_rt.rs");
        let lib_path = dir.join("libqme_native_rt.a");

        fs::write(&src_path, NATIVE_RT_SOURCE).expect("write NATIVE_RT_SOURCE");

        let output = Command::new("rustc")
            .args([
                "--edition",
                "2021",
                "--crate-type=staticlib",
                "-O",
                "-D",
                "warnings",
                "-o",
            ])
            .arg(&lib_path)
            .arg(&src_path)
            .output()
            .expect("invoke rustc on NATIVE_RT_SOURCE");

        let stderr = String::from_utf8_lossy(&output.stderr);
        let stdout = String::from_utf8_lossy(&output.stdout);
        let lib_exists = lib_path.exists();
        let lib_len = fs::metadata(&lib_path).map(|m| m.len()).unwrap_or(0);

        let _ = fs::remove_dir_all(&dir);

        assert!(
            output.status.success(),
            "rustc failed compiling NATIVE_RT_SOURCE (status={}):\nstdout:\n{}\nstderr:\n{}",
            output.status,
            stdout,
            stderr
        );
        assert!(
            stderr.trim().is_empty(),
            "expected zero warnings/stderr from rustc, got:\n{}",
            stderr
        );
        assert!(lib_exists && lib_len > 0, "expected non-empty staticlib output");
    }
}
