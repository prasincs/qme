//! Audited single-threaded `wasm32-unknown-unknown` `#![no_std]` allocator & panic shim.
//!
//! Emitted only when compiling a pure (non-`! IO`) QME program with optional
//! `--no-std` WebAssembly codegen. Uses a compact segregated power-of-two free-list
//! (`16 B .. 16 MiB`, 21 buckets) backed by `core::arch::wasm32::memory_grow` so
//! repeated browser/host Wasm invocations reuse freed `Vec` / `String` buffers without
//! leaking linear memory, while dropping Rust `libstd`'s panic/formatting/dlmalloc glue.
//!
//! **Explicit TCB & Allocation Limits:**
//! - Single-threaded `wasm32-unknown-unknown` only (guarded at compile time by
//!   `#[cfg(target_feature = "atomics")] compile_error!(...)`).
//! - Allocations with `align > 16` or `size > 16 MiB` (`MAX_BUCKET_SIZE`) are bump-allocated
//!   with a `0`-tagged header and intentionally not returned to size-class free lists.
//! - `realloc` stays in-place with zero copy when the resized layout fits in the existing
//!   power-of-two bucket.

#![forbid(unsafe_code)]

/// Audited `#![no_std]` `wasm32` panic handler + segregated free-list `GlobalAlloc`.
pub const WASM_NO_STD_RUNTIME_SHIM: &str = r#"
#[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
compile_error!("QmeWasmAlloc is single-threaded only and must not be compiled with +atomics");

#[cfg(target_arch = "wasm32")]
mod __qme_runtime_tcb {
    use core::alloc::{GlobalAlloc, Layout};
    use core::arch::wasm32;
    use core::cell::UnsafeCell;
    use core::panic::PanicInfo;
    use core::ptr::{copy_nonoverlapping, null_mut};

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

    // SAFETY: Compiled exclusively for single-threaded `wasm32` (guarded above against `+atomics`),
    // so only one thread of execution can access `ALLOC` at any time and no re-entrant allocation
    // occurs inside allocator methods.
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
    fn pages_for_bytes(bytes: usize) -> Option<usize> {
        let rounded = bytes.checked_add(PAGE_SIZE - 1)?;
        Some((rounded / PAGE_SIZE).max(1))
    }

    #[inline(always)]
    fn bump_raw(st: &mut HeapState, bytes: usize, align: usize) -> *mut u8 {
        // Fast path: allocate from existing contiguous bump window when `st.head != 0`.
        if st.head != 0
            && let Some(start) = align_up(st.head, align)
            && let Some(end) = start.checked_add(bytes)
            && end <= st.limit
        {
            st.head = end;
            return start as *mut u8;
        }

        // Slow path: compute needed pages, handling both contiguous and non-contiguous
        // `memory_grow` (e.g. if the host JS environment also grew linear memory).
        let need_contiguous = if st.head != 0 {
            align_up(st.head, align)
                .and_then(|s| s.checked_add(bytes))
                .map(|e| e.saturating_sub(st.limit))
        } else {
            None
        };
        let worst_case_need = match bytes.checked_add(align) {
            Some(v) => v,
            None => return null_mut(),
        };
        let req_bytes = need_contiguous.unwrap_or(worst_case_need).max(bytes);
        let pages = match pages_for_bytes(req_bytes) {
            Some(p) => p,
            None => return null_mut(),
        };
        let prev_pages = wasm32::memory_grow(0, pages);
        if prev_pages == usize::MAX {
            return null_mut();
        }
        let grown_base = match prev_pages.checked_mul(PAGE_SIZE) {
            Some(v) => v,
            None => return null_mut(),
        };
        let grown_end = match prev_pages
            .checked_add(pages)
            .and_then(|p| p.checked_mul(PAGE_SIZE))
        {
            Some(v) => v,
            None => return null_mut(),
        };

        // Guard against returning null (address 0) if a Wasm module was linked with 0 initial pages.
        let safe_grown_base = if grown_base == 0 { HEADER } else { grown_base };

        if st.head != 0 && grown_base == st.limit {
            st.limit = grown_end;
            let start = match align_up(st.head, align) {
                Some(v) => v,
                None => return null_mut(),
            };
            let end = match start.checked_add(bytes) {
                Some(v) => v,
                None => return null_mut(),
            };
            if end <= st.limit {
                st.head = end;
                return start as *mut u8;
            }
        }

        // Non-contiguous growth (or initial growth): switch window to the newly grown region.
        // If our contiguous-estimate grow wasn't large enough on its own, grow the exact deficit.
        let start = match align_up(safe_grown_base, align) {
            Some(v) => v,
            None => return null_mut(),
        };
        let end = match start.checked_add(bytes) {
            Some(v) => v,
            None => return null_mut(),
        };
        let mut final_end = grown_end;
        if end > final_end {
            let extra_pages = match pages_for_bytes(end - final_end) {
                Some(p) => p,
                None => return null_mut(),
            };
            let prev2 = wasm32::memory_grow(0, extra_pages);
            if prev2 == usize::MAX {
                return null_mut();
            }
            let base2 = match prev2.checked_mul(PAGE_SIZE) {
                Some(v) => v,
                None => return null_mut(),
            };
            let end2 = match prev2
                .checked_add(extra_pages)
                .and_then(|p| p.checked_mul(PAGE_SIZE))
            {
                Some(v) => v,
                None => return null_mut(),
            };
            if base2 != final_end {
                return null_mut();
            }
            final_end = end2;
        }
        st.head = end;
        st.limit = final_end;
        start as *mut u8
    }

    // SAFETY: Single-threaded `wasm32` GlobalAlloc implementation; every returned non-null pointer
    // is aligned to `layout.align().max(HEADER)`, backed by `wasm32::memory_grow` linear memory,
    // and preceded by a 16-byte header storing either its power-of-two bucket size or `0`.
    unsafe impl GlobalAlloc for QmeWasmAlloc {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            let size = layout.size().max(1);
            let align = layout.align().max(HEADER);
            // SAFETY: Single-threaded `wasm32` guarantees exclusive mutable access to `HeapState`.
            let st = unsafe { &mut *self.state.get() };

            if align <= HEADER && size <= MAX_BUCKET_SIZE {
                let block = match size.max(HEADER).checked_next_power_of_two() {
                    Some(v) => v,
                    None => return null_mut(),
                };
                let b = (block.trailing_zeros() - MIN_SHIFT) as usize;
                let cached = st.free[b];
                if cached != 0 {
                    // SAFETY: `cached` was pushed in `dealloc` as a valid `HEADER`-aligned block
                    // of size `>= HEADER` storing the next free-list pointer in its first `usize`.
                    let next = unsafe { *(cached as *const usize) };
                    st.free[b] = next;
                    return cached as *mut u8;
                }
                let total = match HEADER.checked_add(block) {
                    Some(v) => v,
                    None => return null_mut(),
                };
                let raw = bump_raw(st, total, HEADER);
                if raw.is_null() {
                    return null_mut();
                }
                // SAFETY: `raw` is non-null, `HEADER`-aligned, and spans `HEADER + block` writable bytes.
                unsafe {
                    *(raw as *mut usize) = block;
                    raw.add(HEADER)
                }
            } else {
                // Large (`> 16 MiB`) or over-aligned (`> 16 B`) allocation: bump-allocated with
                // a `0`-tagged header so `dealloc` never inserts it into a size-class bucket.
                let pad = match align.checked_add(HEADER) {
                    Some(v) => v,
                    None => return null_mut(),
                };
                let total = match size.checked_add(pad) {
                    Some(v) => v,
                    None => return null_mut(),
                };
                let raw = bump_raw(st, total, HEADER);
                if raw.is_null() {
                    return null_mut();
                }
                let aligned = match align_up((raw as usize) + HEADER, align) {
                    Some(v) => v,
                    None => return null_mut(),
                };
                // SAFETY: `aligned >= raw + HEADER`, so `aligned - HEADER` lies inside the
                // freshly allocated region and is `HEADER`-aligned (`align >= HEADER`).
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
            // SAFETY: Single-threaded `wasm32` guarantees exclusive mutable access to `HeapState`.
            let st = unsafe { &mut *self.state.get() };
            // SAFETY: `ptr` was returned by `alloc`, so `ptr - HEADER` holds the `usize` header.
            let block = unsafe { *((ptr as usize - HEADER) as *const usize) };
            if block >= HEADER && block <= MAX_BUCKET_SIZE && block.is_power_of_two() {
                let b = (block.trailing_zeros() - MIN_SHIFT) as usize;
                // SAFETY: Block is `>= HEADER` bytes and exclusively owned by caller until freed.
                unsafe {
                    *(ptr as *mut usize) = st.free[b];
                }
                st.free[b] = ptr as usize;
            }
        }

        unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
            if !ptr.is_null() && layout.align() <= HEADER {
                // SAFETY: `ptr` was returned by `alloc`, so `ptr - HEADER` holds its bucket size.
                let block = unsafe { *((ptr as usize - HEADER) as *const usize) };
                if block >= HEADER && new_size <= block {
                    return ptr;
                }
            }
            let new_layout = match Layout::from_size_align(new_size, layout.align()) {
                Ok(l) => l,
                Err(_) => return null_mut(),
            };
            // SAFETY: Delegates to `alloc`, copies `min(old, new)` bytes, and frees `ptr`.
            unsafe {
                let new_ptr = self.alloc(new_layout);
                if !new_ptr.is_null() {
                    copy_nonoverlapping(ptr, new_ptr, core::cmp::min(layout.size(), new_size));
                    self.dealloc(ptr, layout);
                }
                new_ptr
            }
        }
    }
}
"#;
