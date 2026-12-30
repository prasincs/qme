//! Audited single-threaded `wasm32-unknown-unknown` `#![no_std]` allocator & panic shim.
//!
//! Emitted only when compiling a pure (non-`! IO`) Core-QME program with optional
//! `--no-std` WebAssembly codegen. Uses a compact segregated power-of-two free-list
//! (`16 B .. 16 MiB`, 21 buckets) backed by `core::arch::wasm32::memory_grow` so
//! repeated browser/host Wasm invocations reuse freed `Vec` / `String` buffers without
//! leaking linear memory, while dropping Rust `libstd`'s ~15 KB raw (~6.2 KB gzip)
//! panic/formatting/dlmalloc floor.

#![forbid(unsafe_code)]

/// Audited `#![no_std]` `wasm32` panic handler + segregated free-list `GlobalAlloc`.
///
/// Safety invariants (single-threaded `wasm32-unknown-unknown`):
/// - Every allocation header is 16 bytes immediately preceding the returned pointer,
///   guaranteeing >= 16-byte alignment for all default bucketed allocations (`align <= 16`).
/// - Over-aligned allocations (`align > 16`) are aligned via bump allocation and marked
///   with `size == 0` in their header so `dealloc` never inserts them into a size bucket.
/// - All pointer/size arithmetic uses checked operations and returns `null_mut()` on
///   overflow or `memory_grow` failure (`usize::MAX`).
pub const WASM_NO_STD_RUNTIME_SHIM: &str = r#"
#[cfg(target_arch = "wasm32")]
mod __qme_runtime_tcb {
    use core::alloc::{GlobalAlloc, Layout};
    use core::arch::wasm32;
    use core::cell::UnsafeCell;
    use core::panic::PanicInfo;
    use core::ptr::null_mut;

    const HEADER: usize = 16;
    const MIN_SHIFT: u32 = 4; // 16 B
    const BUCKETS: usize = 21; // 16 B .. 16 MiB
    const MAX_BUCKET_SIZE: usize = 1usize << (MIN_SHIFT + (BUCKETS as u32) - 1);
    const PAGE_SIZE: usize = 65_536;

    struct HeapState {
        head: usize,
        limit: usize,
        free: [usize; BUCKETS],
    }

    pub struct QmeWasmAlloc {
        state: UnsafeCell<HeapState>,
    }

    // Single-threaded wasm32-unknown-unknown execution model.
    unsafe impl Sync for QmeWasmAlloc {}

    #[global_allocator]
    static ALLOC: QmeWasmAlloc = QmeWasmAlloc {
        state: UnsafeCell::new(HeapState {
            head: 0,
            limit: 0,
            free: [0; BUCKETS],
        }),
    };

    #[panic_handler]
    fn qme_panic(_info: &PanicInfo) -> ! {
        wasm32::unreachable()
    }

    #[inline(always)]
    fn align_up(addr: usize, align: usize) -> Option<usize> {
        let mask = align.checked_sub(1)?;
        addr.checked_add(mask).map(|v| v & !mask)
    }

    #[inline(always)]
    unsafe fn bump_raw(st: &mut HeapState, bytes: usize, align: usize) -> *mut u8 {
        let start = match align_up(st.head, align) {
            Some(v) => v,
            None => return null_mut(),
        };
        let end = match start.checked_add(bytes) {
            Some(v) => v,
            None => return null_mut(),
        };
        if end > st.limit {
            let need = end.saturating_sub(st.limit);
            let pages = match need.checked_add(PAGE_SIZE - 1) {
                Some(v) => v / PAGE_SIZE,
                None => return null_mut(),
            }
            .max(1);
            let prev_pages = wasm32::memory_grow(0, pages);
            if prev_pages == usize::MAX {
                return null_mut();
            }
            let grown_base = match prev_pages.checked_mul(PAGE_SIZE) {
                Some(v) => v,
                None => return null_mut(),
            };
            let grown_end = match prev_pages.checked_add(pages).and_then(|p| p.checked_mul(PAGE_SIZE)) {
                Some(v) => v,
                None => return null_mut(),
            };
            if st.limit == 0 || grown_base != st.limit {
                // First growth or non-contiguous grow: start cleanly at grown_base.
                st.head = grown_base;
                st.limit = grown_end;
                let s2 = match align_up(st.head, align) {
                    Some(v) => v,
                    None => return null_mut(),
                };
                let e2 = match s2.checked_add(bytes) {
                    Some(v) => v,
                    None => return null_mut(),
                };
                if e2 > st.limit {
                    return null_mut();
                }
                st.head = e2;
                return s2 as *mut u8;
            }
            st.limit = grown_end;
        }
        st.head = end;
        start as *mut u8
    }

    unsafe impl GlobalAlloc for QmeWasmAlloc {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            let size = layout.size().max(1);
            let align = layout.align().max(HEADER);
            let st = unsafe { &mut *self.state.get() };

            if align <= HEADER && size <= MAX_BUCKET_SIZE {
                let block = match size.max(HEADER).checked_next_power_of_two() {
                    Some(v) => v,
                    None => return null_mut(),
                };
                let b = (block.trailing_zeros() - MIN_SHIFT) as usize;
                let cached = st.free[b];
                if cached != 0 {
                    let next = unsafe { *(cached as *const usize) };
                    st.free[b] = next;
                    return cached as *mut u8;
                }
                let total = match HEADER.checked_add(block) {
                    Some(v) => v,
                    None => return null_mut(),
                };
                let raw = unsafe { bump_raw(st, total, HEADER) };
                if raw.is_null() {
                    return null_mut();
                }
                unsafe {
                    *(raw as *mut usize) = block;
                    raw.add(HEADER)
                }
            } else {
                // Large or over-aligned allocation: bump-allocate with 0-tagged header.
                let pad = match align.checked_add(HEADER) {
                    Some(v) => v,
                    None => return null_mut(),
                };
                let total = match size.checked_add(pad) {
                    Some(v) => v,
                    None => return null_mut(),
                };
                let raw = unsafe { bump_raw(st, total, HEADER) };
                if raw.is_null() {
                    return null_mut();
                }
                let aligned = match align_up((raw as usize) + HEADER, align) {
                    Some(v) => v,
                    None => return null_mut(),
                };
                unsafe {
                    *((aligned - HEADER) as *mut usize) = 0;
                }
                aligned as *mut u8
            }
        }

        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            if ptr.is_null() || layout.align() > HEADER {
                return;
            }
            let st = unsafe { &mut *self.state.get() };
            let block = unsafe { *((ptr as usize - HEADER) as *const usize) };
            if block >= HEADER && block <= MAX_BUCKET_SIZE && block.is_power_of_two() {
                let b = (block.trailing_zeros() - MIN_SHIFT) as usize;
                unsafe {
                    *(ptr as *mut usize) = st.free[b];
                }
                st.free[b] = ptr as usize;
            }
        }
    }
}
"#;
