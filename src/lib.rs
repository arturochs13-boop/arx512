#![deny(warnings)]

//! # ARX-512
//!
//! Experimental 512-bit block, 512-bit key constant-time ARX symmetric block cipher.
//!
//! ## Modules
//! - [`cipher`]: Core `Arx512` cipher, `Profile` presets, and key schedule.
//! - [`ct`]: Constant-time comparison, selection, and volatile zeroization utilities.

pub mod cipher;
pub mod ct;

pub use cipher::{Arx512, Profile, BLOCK_SIZE, KEY_SIZE, MAX_ROUNDS, STATE_WORDS};
pub use ct::{ct_eq, ct_select_u64, ct_zeroize_bytes, ct_zeroize_u64};
