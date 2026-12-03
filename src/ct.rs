//! Constant-time primitives and secure memory zeroization.
//!
//! All functions in this module avoid secret-dependent branches and
//! secret-dependent memory accesses (no lookup tables indexed by secrets).

use core::hint::black_box;
use core::ptr;
use core::sync::atomic::{compiler_fence, Ordering};

/// Constant-time equality comparison for two byte slices.
///
/// Returns `1` if `a` and `b` have the same length and identical contents,
/// or `0` otherwise. Execution time depends only on slice length, never on
/// the secret byte values.
#[inline(never)]
pub fn ct_eq(a: &[u8], b: &[u8]) -> u8 {
    if a.len() != b.len() {
        return 0;
    }
    let mut diff: u8 = 0;
    for i in 0..a.len() {
        diff |= black_box(a[i]) ^ black_box(b[i]);
    }
    // Fold all bits of `diff` into bit 0:
    // If diff == 0, ((diff as u16).wrapping_sub(1) >> 8) & 1 == 1.
    // If diff != 0, ((diff as u16).wrapping_sub(1) >> 8) & 1 == 0.
    let d = black_box(diff) as u16;
    ((d.wrapping_sub(1) >> 8) & 1) as u8
}

/// Constant-time conditional selection for `u64`.
///
/// Returns `a` if `choice == 1`, or `b` if `choice == 0`.
/// `choice` must be `0` or `1`.
#[inline(always)]
pub fn ct_select_u64(choice: u64, a: u64, b: u64) -> u64 {
    let mask = 0u64.wrapping_sub(black_box(choice) & 1);
    (a & mask) | (b & !mask)
}

/// Securely zeroizes a mutable slice of bytes using volatile writes
/// and a compiler fence so the compiler cannot elide the wipe.
#[inline(never)]
pub fn ct_zeroize_bytes(buf: &mut [u8]) {
    for b in buf.iter_mut() {
        unsafe {
            ptr::write_volatile(b, 0);
        }
    }
    compiler_fence(Ordering::SeqCst);
}

/// Securely zeroizes a mutable slice of `u64` words using volatile writes
/// and a compiler fence.
#[inline(never)]
pub fn ct_zeroize_u64(buf: &mut [u64]) {
    for w in buf.iter_mut() {
        unsafe {
            ptr::write_volatile(w, 0);
        }
    }
    compiler_fence(Ordering::SeqCst);
}
