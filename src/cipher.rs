//! ARX-512: Experimental 512-bit block, 512-bit key constant-time ARX cipher.
//!
//! # Security & Experimental Notice
//! This cipher is an experimental/educational prototype designed to study
//! wide-block ARX architectures, cache-timing resistance (zero secret-dependent
//! lookup tables), adaptable round profiles, and post-quantum symmetric key margins.
//! It MUST NOT replace standardized, audited primitives (e.g., AES-256-GCM,
//! ChaCha20-Poly1305, ML-KEM, ML-DSA) in production systems.

use crate::ct::ct_zeroize_u64;

/// Block size in bytes (512 bits).
pub const BLOCK_SIZE: usize = 64;

/// Master key size in bytes (512 bits).
pub const KEY_SIZE: usize = 64;

/// Number of 64-bit words in the 512-bit state.
pub const STATE_WORDS: usize = 8;

/// Maximum supported rounds (Paranoid profile).
pub const MAX_ROUNDS: usize = 32;

/// Nothing-up-my-sleeve 64-bit asymmetric constants derived from fractional
/// parts of irrational numbers (pi, e, sqrt(2), sqrt(3), sqrt(5), sqrt(7), phi, ln(2)).
const IV_CONSTANTS: [u64; STATE_WORDS] = [
    0x243F_6A88_85A3_08D3, // frac(pi)
    0xB7E1_5162_8AED_2A6A, // frac(e)
    0x6A09_E667_F3BC_C908, // frac(sqrt(2))
    0xBB67_AE85_84CA_A73B, // frac(sqrt(3))
    0x3C6E_F372_FE94_F82B, // frac(sqrt(5))
    0xA54F_F53A_5F1D_36F1, // frac(sqrt(7))
    0x9E37_79B9_7F4A_7C15, // frac(phi) (golden ratio)
    0xB172_17F7_D1CF_79AC, // frac(ln(2))
];

/// Odd mixing multiplier used for round-constant derivation (SplitMix64 constant).
const RC_MIX: u64 = 0xBF58_476D_1CE4_E5B9;

/// Domain-separation tag for key schedule initialization ("ARX512KS" in ASCII).
const DOMAIN_TAG: u64 = 0x4152_5835_3132_4B53;

/// Adaptable security/performance round profiles.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Profile {
    /// 16 rounds: high-throughput experimental profile.
    Fast,
    /// 24 rounds: balanced security margin and speed.
    Balanced,
    /// 32 rounds: maximum security margin profile.
    Paranoid,
}

impl Profile {
    /// Returns the number of rounds for this profile.
    #[inline]
    pub const fn rounds(self) -> usize {
        match self {
            Profile::Fast => 16,
            Profile::Balanced => 24,
            Profile::Paranoid => 32,
        }
    }

    /// Returns a human-readable name for the profile.
    #[inline]
    pub const fn name(self) -> &'static str {
        match self {
            Profile::Fast => "Fast (16 rounds)",
            Profile::Balanced => "Balanced (24 rounds)",
            Profile::Paranoid => "Paranoid (32 rounds)",
        }
    }
}

/// ARX-512 cipher instance holding expanded round keys.
///
/// Round keys are securely zeroized when dropped.
pub struct Arx512 {
    rounds: usize,
    round_keys: [[u64; STATE_WORDS]; MAX_ROUNDS + 1],
}

impl Drop for Arx512 {
    fn drop(&mut self) {
        for rk in self.round_keys.iter_mut() {
            ct_zeroize_u64(rk);
        }
    }
}

/// Forward 64-bit ARX Quarter-Round on 4 words `(a, b, c, d)`.
///
/// Purely arithmetic/bitwise, constant-time, and strictly bijective.
#[inline(always)]
fn qr(a: &mut u64, b: &mut u64, c: &mut u64, d: &mut u64, r1: u32, r2: u32, r3: u32, r4: u32) {
    *a = a.wrapping_add(*b);
    *d = (*d ^ *a).rotate_left(r1);

    *c = c.wrapping_add(*d);
    *b = (*b ^ *c).rotate_left(r2);

    *a = a.wrapping_add(*b);
    *d = (*d ^ *a).rotate_left(r3);

    *c = c.wrapping_add(*d);
    *b = (*b ^ *c).rotate_left(r4);
}

/// Exact mathematical inverse of `qr`.
#[inline(always)]
fn qr_inv(
    a: &mut u64,
    b: &mut u64,
    c: &mut u64,
    d: &mut u64,
    r1: u32,
    r2: u32,
    r3: u32,
    r4: u32,
) {
    *b = b.rotate_right(r4) ^ *c;
    *c = c.wrapping_sub(*d);

    *d = d.rotate_right(r3) ^ *a;
    *a = a.wrapping_sub(*b);

    *b = b.rotate_right(r2) ^ *c;
    *c = c.wrapping_sub(*d);

    *d = d.rotate_right(r1) ^ *a;
    *a = a.wrapping_sub(*b);
}

/// Forward 8-word permutation for even rounds (single 8-cycle).
#[inline(always)]
fn permute_words_even(s: &mut [u64; STATE_WORDS]) {
    *s = [s[3], s[6], s[1], s[4], s[7], s[2], s[5], s[0]];
}

/// Exact inverse of `permute_words_even`.
#[inline(always)]
fn permute_words_even_inv(s: &mut [u64; STATE_WORDS]) {
    *s = [s[7], s[2], s[5], s[0], s[3], s[6], s[1], s[4]];
}

/// Forward 8-word permutation for odd rounds (breaks round translation symmetry).
#[inline(always)]
fn permute_words_odd(s: &mut [u64; STATE_WORDS]) {
    *s = [s[5], s[2], s[7], s[4], s[1], s[6], s[3], s[0]];
}

/// Exact inverse of `permute_words_odd`.
#[inline(always)]
fn permute_words_odd_inv(s: &mut [u64; STATE_WORDS]) {
    *s = [s[7], s[4], s[1], s[6], s[3], s[0], s[5], s[2]];
}

/// Bitsliced GF(2) quadratic involution updating low half (w0..w3) from high half (w4..w7).
/// Combines F_2 algebraic non-linearity with Z_{2^64} ARX carries to thwart both
/// algebraic MITM / Moebius-Bridge invariants and pure ARX differential-linear trails.
#[inline(always)]
fn nl_half_a(w: &mut [u64; STATE_WORDS]) {
    w[0] ^= (!w[4] & w[5]) ^ (w[6].rotate_left(1) & w[7].rotate_left(3));
    w[1] ^= (!w[5] & w[6]) ^ (w[7].rotate_left(5) & w[4].rotate_left(7));
    w[2] ^= (!w[6] & w[7]) ^ (w[4].rotate_left(11) & w[5].rotate_left(13));
    w[3] ^= (!w[7] & w[4]) ^ (w[5].rotate_left(17) & w[6].rotate_left(19));
}

/// Bitsliced GF(2) quadratic involution updating high half (w4..w7) from low half (w0..w3).
#[inline(always)]
fn nl_half_b(w: &mut [u64; STATE_WORDS]) {
    w[4] ^= (!w[0] & w[1]) ^ (w[2].rotate_left(2) & w[3].rotate_left(6));
    w[5] ^= (!w[1] & w[2]) ^ (w[3].rotate_left(10) & w[0].rotate_left(14));
    w[6] ^= (!w[2] & w[3]) ^ (w[0].rotate_left(22) & w[1].rotate_left(26));
    w[7] ^= (!w[3] & w[0]) ^ (w[1].rotate_left(30) & w[2].rotate_left(34));
}

/// Forward hybrid round-key injection:
/// even word indices use modular addition mod 2^64, odd indices use XOR.
#[inline(always)]
fn add_round_key(s: &mut [u64; STATE_WORDS], rk: &[u64; STATE_WORDS]) {
    s[0] = s[0].wrapping_add(rk[0]);
    s[1] ^= rk[1];
    s[2] = s[2].wrapping_add(rk[2]);
    s[3] ^= rk[3];
    s[4] = s[4].wrapping_add(rk[4]);
    s[5] ^= rk[5];
    s[6] = s[6].wrapping_add(rk[6]);
    s[7] ^= rk[7];
}

/// Exact inverse of `add_round_key`.
#[inline(always)]
fn sub_round_key(s: &mut [u64; STATE_WORDS], rk: &[u64; STATE_WORDS]) {
    s[0] = s[0].wrapping_sub(rk[0]);
    s[1] ^= rk[1];
    s[2] = s[2].wrapping_sub(rk[2]);
    s[3] ^= rk[3];
    s[4] = s[4].wrapping_sub(rk[4]);
    s[5] ^= rk[5];
    s[6] = s[6].wrapping_sub(rk[6]);
    s[7] ^= rk[7];
}

/// One full dual-ring (ARX + bitsliced GF(2) quadratic) mixing layer parameterized
/// by public round index `round_idx` to eliminate round automorphisms and MITM bridges.
#[inline(always)]
fn mix_layer(s: &mut [u64; STATE_WORDS], round_idx: usize) {
    let mut w = *s;

    // 1. Column quarter-rounds (rotation set alternates by public round parity)
    if (round_idx & 1) == 0 {
        let [mut w0, mut w1, mut w2, mut w3, mut w4, mut w5, mut w6, mut w7] = w;
        qr(&mut w0, &mut w1, &mut w2, &mut w3, 32, 24, 16, 63);
        qr(&mut w4, &mut w5, &mut w6, &mut w7, 29, 19, 13, 53);
        w = [w0, w1, w2, w3, w4, w5, w6, w7];
    } else {
        let [mut w0, mut w1, mut w2, mut w3, mut w4, mut w5, mut w6, mut w7] = w;
        qr(&mut w0, &mut w1, &mut w2, &mut w3, 27, 17, 11, 59);
        qr(&mut w4, &mut w5, &mut w6, &mut w7, 35, 23, 15, 47);
        w = [w0, w1, w2, w3, w4, w5, w6, w7];
    }

    // 2. Bitsliced GF(2) quadratic involution (cross-ring non-linearity)
    nl_half_a(&mut w);

    // 3. Diagonal / cross-half quarter-rounds
    if (round_idx & 1) == 0 {
        let [mut w0, mut w1, mut w2, mut w3, mut w4, mut w5, mut w6, mut w7] = w;
        qr(&mut w0, &mut w5, &mut w2, &mut w7, 37, 27, 17, 7);
        qr(&mut w4, &mut w1, &mut w6, &mut w3, 41, 31, 11, 5);
        w = [w0, w1, w2, w3, w4, w5, w6, w7];
    } else {
        let [mut w0, mut w1, mut w2, mut w3, mut w4, mut w5, mut w6, mut w7] = w;
        qr(&mut w0, &mut w5, &mut w2, &mut w7, 43, 25, 19, 9);
        qr(&mut w4, &mut w1, &mut w6, &mut w3, 39, 21, 13, 3);
        w = [w0, w1, w2, w3, w4, w5, w6, w7];
    }

    // 4. Complementary bitsliced GF(2) quadratic involution
    nl_half_b(&mut w);

    // 5. Public round-constant injection inside mixing layer (breaks automorphisms)
    w[0] = w[0].wrapping_add(derive_round_constant(round_idx, 0));
    w[5] ^= derive_round_constant(round_idx, 5);

    // 6. Round-parity word permutation
    if (round_idx & 1) == 0 {
        permute_words_even(&mut w);
    } else {
        permute_words_odd(&mut w);
    }

    *s = w;
}

/// Exact inverse of `mix_layer`.
#[inline(always)]
fn mix_layer_inv(s: &mut [u64; STATE_WORDS], round_idx: usize) {
    let mut w = *s;

    // 6. Undo word permutation
    if (round_idx & 1) == 0 {
        permute_words_even_inv(&mut w);
    } else {
        permute_words_odd_inv(&mut w);
    }

    // 5. Undo public round-constant injection
    w[5] ^= derive_round_constant(round_idx, 5);
    w[0] = w[0].wrapping_sub(derive_round_constant(round_idx, 0));

    // 4. Undo complementary GF(2) quadratic layer (self-inverse)
    nl_half_b(&mut w);

    // 3. Undo diagonal QRs
    if (round_idx & 1) == 0 {
        let [mut w0, mut w1, mut w2, mut w3, mut w4, mut w5, mut w6, mut w7] = w;
        qr_inv(&mut w4, &mut w1, &mut w6, &mut w3, 41, 31, 11, 5);
        qr_inv(&mut w0, &mut w5, &mut w2, &mut w7, 37, 27, 17, 7);
        w = [w0, w1, w2, w3, w4, w5, w6, w7];
    } else {
        let [mut w0, mut w1, mut w2, mut w3, mut w4, mut w5, mut w6, mut w7] = w;
        qr_inv(&mut w4, &mut w1, &mut w6, &mut w3, 39, 21, 13, 3);
        qr_inv(&mut w0, &mut w5, &mut w2, &mut w7, 43, 25, 19, 9);
        w = [w0, w1, w2, w3, w4, w5, w6, w7];
    }

    // 2. Undo GF(2) quadratic layer (self-inverse)
    nl_half_a(&mut w);

    // 1. Undo column QRs
    if (round_idx & 1) == 0 {
        let [mut w0, mut w1, mut w2, mut w3, mut w4, mut w5, mut w6, mut w7] = w;
        qr_inv(&mut w4, &mut w5, &mut w6, &mut w7, 29, 19, 13, 53);
        qr_inv(&mut w0, &mut w1, &mut w2, &mut w3, 32, 24, 16, 63);
        w = [w0, w1, w2, w3, w4, w5, w6, w7];
    } else {
        let [mut w0, mut w1, mut w2, mut w3, mut w4, mut w5, mut w6, mut w7] = w;
        qr_inv(&mut w4, &mut w5, &mut w6, &mut w7, 35, 23, 15, 47);
        qr_inv(&mut w0, &mut w1, &mut w2, &mut w3, 27, 17, 11, 59);
        w = [w0, w1, w2, w3, w4, w5, w6, w7];
    }

    *s = w;
}

/// Derives an asymmetric 64-bit round constant from step index `r` and lane `j`.
#[inline(always)]
const fn derive_round_constant(r: usize, j: usize) -> u64 {
    let base = IV_CONSTANTS[(r + j) & 7];
    let idx = ((r as u64).wrapping_add(1))
        .wrapping_mul(RC_MIX)
        .wrapping_add((j as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
    let rot = (((r * 13) + (j * 7) + 5) & 63) as u32;
    (base ^ idx).rotate_left(rot)
}

/// Parses a 64-byte Little-Endian slice into 8 `u64` words.
#[inline(always)]
fn bytes_to_words(bytes: &[u8; BLOCK_SIZE]) -> [u64; STATE_WORDS] {
    let mut words = [0u64; STATE_WORDS];
    for i in 0..STATE_WORDS {
        let off = i * 8;
        words[i] = u64::from_le_bytes([
            bytes[off],
            bytes[off + 1],
            bytes[off + 2],
            bytes[off + 3],
            bytes[off + 4],
            bytes[off + 5],
            bytes[off + 6],
            bytes[off + 7],
        ]);
    }
    words
}

/// Serializes 8 `u64` words into a 64-byte Little-Endian array.
#[inline(always)]
fn words_to_bytes(words: &[u64; STATE_WORDS]) -> [u8; BLOCK_SIZE] {
    let mut out = [0u8; BLOCK_SIZE];
    for i in 0..STATE_WORDS {
        let le = words[i].to_le_bytes();
        let off = i * 8;
        out[off..off + 8].copy_from_slice(&le);
    }
    out
}

impl Arx512 {
    /// Creates a new `Arx512` instance for the given 512-bit master key and `Profile`.
    pub fn new(key: &[u8; KEY_SIZE], profile: Profile) -> Self {
        Self::with_rounds(key, profile.rounds())
    }

    /// Creates a new `Arx512` instance with a custom number of rounds (`1..=MAX_ROUNDS`).
    ///
    /// Useful for reduced-round cryptanalysis and diffusion testing.
    ///
    /// # Panics
    /// Panics if `rounds == 0` or `rounds > MAX_ROUNDS`.
    pub fn with_rounds(key: &[u8; KEY_SIZE], rounds: usize) -> Self {
        assert!(
            rounds >= 1 && rounds <= MAX_ROUNDS,
            "rounds must be in 1..={}",
            MAX_ROUNDS
        );

        let master = bytes_to_words(key);
        let mut ks = [0u64; STATE_WORDS];
        for i in 0..STATE_WORDS {
            // Asymmetric initialization prevents all-zero / all-ones / symmetric weak keys.
            ks[i] = master[i] ^ IV_CONSTANTS[i].wrapping_add(DOMAIN_TAG ^ (rounds as u64));
        }

        // Pre-whiten the key schedule state with 4 dual-ring mixing rounds so even
        // a 1-bit key difference or sparse key saturates all 512 bits before RK_0.
        for pre in 0..4 {
            ks[pre & 7] = ks[pre & 7].wrapping_add(derive_round_constant(pre, 0));
            ks[(pre + 4) & 7] ^= derive_round_constant(pre, 4);
            mix_layer(&mut ks, pre);
        }

        let mut round_keys = [[0u64; STATE_WORDS]; MAX_ROUNDS + 1];
        for r in 0..=rounds {
            // Two non-linear dual-ring mixing steps per subkey prevent MITM / LEA-style
            // adjacent subkey decoupling.
            for step in 0..2 {
                let idx = r * 2 + step + 4;
                let lane_a = (r + step) & 7;
                let lane_b = (r + step + 3) & 7;
                ks[lane_a] = ks[lane_a].wrapping_add(derive_round_constant(idx, 1));
                ks[lane_b] ^= derive_round_constant(idx, 5);
                mix_layer(&mut ks, idx);
            }

            // One-way feedforward from master key (public indices only)
            for i in 0..STATE_WORDS {
                let src = (i + r) & 7;
                let rot = (((r * 7) + (i * 11)) & 63) as u32;
                round_keys[r][i] = ks[i] ^ master[src].rotate_left(rot);
            }
        }

        ct_zeroize_u64(&mut ks);

        Self { rounds, round_keys }
    }

    /// Returns the number of rounds configured for this instance.
    #[inline]
    pub fn rounds(&self) -> usize {
        self.rounds
    }

    /// Encrypts a single 512-bit (64-byte) block in constant time.
    pub fn encrypt_block(&self, plaintext: &[u8; BLOCK_SIZE]) -> [u8; BLOCK_SIZE] {
        let mut state = bytes_to_words(plaintext);

        for r in 0..self.rounds {
            add_round_key(&mut state, &self.round_keys[r]);
            mix_layer(&mut state, r);
        }
        // Final post-whitening key addition
        add_round_key(&mut state, &self.round_keys[self.rounds]);

        let out = words_to_bytes(&state);
        ct_zeroize_u64(&mut state);
        out
    }

    /// Decrypts a single 512-bit (64-byte) block in constant time.
    pub fn decrypt_block(&self, ciphertext: &[u8; BLOCK_SIZE]) -> [u8; BLOCK_SIZE] {
        let mut state = bytes_to_words(ciphertext);

        // Undo final post-whitening key addition
        sub_round_key(&mut state, &self.round_keys[self.rounds]);
        for r in (0..self.rounds).rev() {
            mix_layer_inv(&mut state, r);
            sub_round_key(&mut state, &self.round_keys[r]);
        }

        let out = words_to_bytes(&state);
        ct_zeroize_u64(&mut state);
        out
    }

    /// Encrypts 4 independent 512-bit blocks in parallel to maximize
    /// instruction-level parallelism (ILP) in CTR or parallel modes.
    pub fn encrypt_blocks_4(&self, blocks: &[[u8; BLOCK_SIZE]; 4]) -> [[u8; BLOCK_SIZE]; 4] {
        let mut s0 = bytes_to_words(&blocks[0]);
        let mut s1 = bytes_to_words(&blocks[1]);
        let mut s2 = bytes_to_words(&blocks[2]);
        let mut s3 = bytes_to_words(&blocks[3]);

        for r in 0..self.rounds {
            let rk = &self.round_keys[r];
            add_round_key(&mut s0, rk);
            add_round_key(&mut s1, rk);
            add_round_key(&mut s2, rk);
            add_round_key(&mut s3, rk);

            mix_layer(&mut s0, r);
            mix_layer(&mut s1, r);
            mix_layer(&mut s2, r);
            mix_layer(&mut s3, r);
        }

        let rk_last = &self.round_keys[self.rounds];
        add_round_key(&mut s0, rk_last);
        add_round_key(&mut s1, rk_last);
        add_round_key(&mut s2, rk_last);
        add_round_key(&mut s3, rk_last);

        let out = [
            words_to_bytes(&s0),
            words_to_bytes(&s1),
            words_to_bytes(&s2),
            words_to_bytes(&s3),
        ];
        ct_zeroize_u64(&mut s0);
        ct_zeroize_u64(&mut s1);
        ct_zeroize_u64(&mut s2);
        ct_zeroize_u64(&mut s3);
        out
    }

    /// Decrypts 4 independent 512-bit blocks in parallel in constant time.
    pub fn decrypt_blocks_4(&self, blocks: &[[u8; BLOCK_SIZE]; 4]) -> [[u8; BLOCK_SIZE]; 4] {
        let mut s0 = bytes_to_words(&blocks[0]);
        let mut s1 = bytes_to_words(&blocks[1]);
        let mut s2 = bytes_to_words(&blocks[2]);
        let mut s3 = bytes_to_words(&blocks[3]);

        let rk_last = &self.round_keys[self.rounds];
        sub_round_key(&mut s0, rk_last);
        sub_round_key(&mut s1, rk_last);
        sub_round_key(&mut s2, rk_last);
        sub_round_key(&mut s3, rk_last);

        for r in (0..self.rounds).rev() {
            mix_layer_inv(&mut s0, r);
            mix_layer_inv(&mut s1, r);
            mix_layer_inv(&mut s2, r);
            mix_layer_inv(&mut s3, r);

            let rk = &self.round_keys[r];
            sub_round_key(&mut s0, rk);
            sub_round_key(&mut s1, rk);
            sub_round_key(&mut s2, rk);
            sub_round_key(&mut s3, rk);
        }

        let out = [
            words_to_bytes(&s0),
            words_to_bytes(&s1),
            words_to_bytes(&s2),
            words_to_bytes(&s3),
        ];
        ct_zeroize_u64(&mut s0);
        ct_zeroize_u64(&mut s1);
        ct_zeroize_u64(&mut s2);
        ct_zeroize_u64(&mut s3);
        out
    }
}
