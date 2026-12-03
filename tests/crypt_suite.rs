#![deny(warnings)]

use arx512::{
    ct_eq, ct_select_u64, ct_zeroize_bytes, ct_zeroize_u64, Arx512, Profile, BLOCK_SIZE, KEY_SIZE,
    MAX_ROUNDS,
};
use std::hint::black_box;
use std::time::Instant;

struct SplitMix64(u64);

impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn fill_bytes(&mut self, buf: &mut [u8]) {
        let mut i = 0;
        while i < buf.len() {
            let w = self.next_u64().to_le_bytes();
            let take = (buf.len() - i).min(8);
            buf[i..i + take].copy_from_slice(&w[..take]);
            i += take;
        }
    }
}

fn hamming_distance(a: &[u8; BLOCK_SIZE], b: &[u8; BLOCK_SIZE]) -> u32 {
    let mut d = 0u32;
    for i in 0..BLOCK_SIZE {
        d += (a[i] ^ b[i]).count_ones();
    }
    d
}

#[test]
fn test_boundary_vectors_and_all_profiles() {
    let zero_block = [0x00u8; BLOCK_SIZE];
    let ff_block = [0xFFu8; BLOCK_SIZE];
    let zero_key = [0x00u8; KEY_SIZE];
    let ff_key = [0xFFu8; KEY_SIZE];

    let keys = [zero_key, ff_key];
    let blocks = [zero_block, ff_block];
    let profiles = [Profile::Fast, Profile::Balanced, Profile::Paranoid];

    for &profile in &profiles {
        for key in &keys {
            let cipher = Arx512::new(key, profile);
            for pt in &blocks {
                let ct = cipher.encrypt_block(pt);
                assert_ne!(
                    &ct[..],
                    &pt[..],
                    "Ciphertext must differ from plaintext for {:?}",
                    profile
                );
                let dec = cipher.decrypt_block(&ct);
                assert_eq!(
                    ct_eq(pt, &dec),
                    1,
                    "Round-trip failed for boundary vector on {:?}",
                    profile
                );
            }
        }
    }
}

#[test]
fn test_round_trip_all_round_counts_and_single_bit_positions() {
    let mut rng = SplitMix64(0xCAFE_BABE_1234_5678);
    let mut key = [0u8; KEY_SIZE];
    let mut base_pt = [0u8; BLOCK_SIZE];
    rng.fill_bytes(&mut key);
    rng.fill_bytes(&mut base_pt);

    // Every round count 1..=MAX_ROUNDS must be strictly invertible
    for rounds in 1..=MAX_ROUNDS {
        let cipher = Arx512::with_rounds(&key, rounds);
        let ct = cipher.encrypt_block(&base_pt);
        let dec = cipher.decrypt_block(&ct);
        assert_eq!(dec, base_pt, "Round-trip failed at rounds={}", rounds);
    }

    // Single-bit flips at representative positions across all 512 bits
    let positions = [0usize, 1, 7, 8, 63, 64, 127, 255, 256, 383, 504, 511];
    for &profile in &[Profile::Fast, Profile::Balanced, Profile::Paranoid] {
        let cipher = Arx512::new(&key, profile);
        let ct_base = cipher.encrypt_block(&base_pt);
        for &pos in &positions {
            let mut pt_mod = base_pt;
            pt_mod[pos / 8] ^= 1 << (pos % 8);
            let ct_mod = cipher.encrypt_block(&pt_mod);
            assert_ne!(ct_mod, ct_base, "1-bit PT flip at {} produced same CT", pos);
            let dec = cipher.decrypt_block(&ct_mod);
            assert_eq!(dec, pt_mod, "Decrypt mismatch for 1-bit flip at {}", pos);
        }
    }
}

#[test]
fn test_profile_domain_separation() {
    let key = [0x5Au8; KEY_SIZE];
    let pt = [0xA5u8; BLOCK_SIZE];

    let ct_fast = Arx512::new(&key, Profile::Fast).encrypt_block(&pt);
    let ct_bal = Arx512::new(&key, Profile::Balanced).encrypt_block(&pt);
    let ct_para = Arx512::new(&key, Profile::Paranoid).encrypt_block(&pt);

    assert_ne!(ct_fast, ct_bal);
    assert_ne!(ct_bal, ct_para);
    assert_ne!(ct_fast, ct_para);
}

#[test]
fn test_avalanche_sac_plaintext_and_key() {
    let mut rng = SplitMix64(0x9876_5432_10FE_DCBA);
    let trials = 512usize; // Tests every single bit position 0..511

    for &profile in &[Profile::Fast, Profile::Balanced, Profile::Paranoid] {
        let mut pt_sum = 0u64;
        let mut key_sum = 0u64;

        for bit in 0..trials {
            let mut key = [0u8; KEY_SIZE];
            let mut pt = [0u8; BLOCK_SIZE];
            rng.fill_bytes(&mut key);
            rng.fill_bytes(&mut pt);

            let c1 = Arx512::new(&key, profile);
            let ct1 = c1.encrypt_block(&pt);

            // Plaintext 1-bit flip
            let mut pt2 = pt;
            pt2[bit / 8] ^= 1 << (bit % 8);
            let ct2 = c1.encrypt_block(&pt2);
            pt_sum += hamming_distance(&ct1, &ct2) as u64;

            // Key 1-bit flip
            let mut key2 = key;
            key2[bit / 8] ^= 1 << (bit % 8);
            let c2 = Arx512::new(&key2, profile);
            let ct3 = c2.encrypt_block(&pt);
            key_sum += hamming_distance(&ct1, &ct3) as u64;
        }

        let pt_pct = (pt_sum as f64 / (trials as f64 * 512.0)) * 100.0;
        let key_pct = (key_sum as f64 / (trials as f64 * 512.0)) * 100.0;

        assert!(
            (47.0..=53.0).contains(&pt_pct),
            "{:?} PT SAC out of range: {:.2}%",
            profile,
            pt_pct
        );
        assert!(
            (47.0..=53.0).contains(&key_pct),
            "{:?} Key SAC out of range: {:.2}%",
            profile,
            key_pct
        );
    }
}

#[test]
fn test_reduced_round_diffusion() {
    let mut rng = SplitMix64(0x1122_3344_5566_7788);
    let mut key = [0u8; KEY_SIZE];
    rng.fill_bytes(&mut key);

    let trials = 128usize;
    let mut avgs = Vec::new();
    for rounds in [1usize, 2, 3, 4, 16] {
        let cipher = Arx512::with_rounds(&key, rounds);
        let mut sum = 0u64;
        for t in 0..trials {
            let mut pt = [0u8; BLOCK_SIZE];
            rng.fill_bytes(&mut pt);
            let ct1 = cipher.encrypt_block(&pt);
            let mut pt2 = pt;
            let bit = (t * 4) % 512;
            pt2[bit / 8] ^= 1 << (bit % 8);
            let ct2 = cipher.encrypt_block(&pt2);
            sum += hamming_distance(&ct1, &ct2) as u64;
        }
        let avg_pct = (sum as f64 / (trials as f64 * 512.0)) * 100.0;
        avgs.push((rounds, avg_pct));
    }

    // 1 round already achieves significant cross-word diffusion (>10%),
    // and by 3-4 rounds should be near full 50% diffusion.
    assert!(avgs[0].1 > 10.0, "Round 1 diffusion too low: {:?}", avgs);
    assert!(
        avgs[2].1 > 45.0 && avgs[2].1 < 55.0,
        "Round 3 diffusion not saturated: {:?}",
        avgs
    );
    assert!(
        avgs[3].1 > 47.0 && avgs[3].1 < 53.0,
        "Round 4 diffusion not saturated: {:?}",
        avgs
    );
    assert!(
        avgs[4].1 > 47.0 && avgs[4].1 < 53.0,
        "Round 16 diffusion not saturated: {:?}",
        avgs
    );
}

#[test]
fn test_output_bit_and_byte_uniformity() {
    let key = [0x3Cu8; KEY_SIZE];
    let cipher = Arx512::new(&key, Profile::Balanced);

    let num_blocks = 4096usize; // 262,144 bytes = 2,097,152 bits
    let mut byte_counts = [0usize; 256];
    let mut ones = 0usize;
    let total_bytes = num_blocks * BLOCK_SIZE;
    let total_bits = total_bytes * 8;

    for ctr in 0..num_blocks {
        let mut pt = [0u8; BLOCK_SIZE];
        pt[0..8].copy_from_slice(&(ctr as u64).to_le_bytes());
        let ct = cipher.encrypt_block(&pt);
        for &b in &ct {
            byte_counts[b as usize] += 1;
            ones += b.count_ones() as usize;
        }
    }

    let ones_pct = (ones as f64 / total_bits as f64) * 100.0;
    assert!(
        (49.5..=50.5).contains(&ones_pct),
        "Bit 1 proportion out of expected range: {:.4}%",
        ones_pct
    );

    // Chi-squared test for uniform byte distribution (df = 255)
    let expected = total_bytes as f64 / 256.0;
    let mut chi2 = 0.0f64;
    for &count in &byte_counts {
        let diff = count as f64 - expected;
        chi2 += (diff * diff) / expected;
    }
    // For df=255, mean=255, std~=22.58; [170, 350] covers >3.7 sigma
    assert!(
        (170.0..=350.0).contains(&chi2),
        "Byte uniformity chi-squared out of range: {:.2}",
        chi2
    );
}

#[test]
fn test_constant_time_primitives_and_zeroize() {
    let a = [0x42u8; 64];
    let b = [0x42u8; 64];
    assert_eq!(ct_eq(&a, &b), 1);
    assert_eq!(ct_eq(&a, &b[..16]), 0);

    // Every single byte and bit difference across the full 64-byte block must return 0
    for byte_idx in 0..64 {
        for bit_idx in 0..8 {
            let mut c = a;
            c[byte_idx] ^= 1 << bit_idx;
            assert_eq!(
                ct_eq(&a, &c),
                0,
                "ct_eq failed to detect diff at byte={}, bit={}",
                byte_idx,
                bit_idx
            );
        }
    }

    assert_eq!(ct_select_u64(1, 0xAAAA, 0xBBBB), 0xAAAA);
    assert_eq!(ct_select_u64(0, 0xAAAA, 0xBBBB), 0xBBBB);
    assert_eq!(ct_select_u64(1, u64::MAX, 0), u64::MAX);
    assert_eq!(ct_select_u64(0, u64::MAX, 1 << 63), 1 << 63);

    let mut secret_bytes = [0x7Fu8; 64];
    ct_zeroize_bytes(&mut secret_bytes);
    assert!(secret_bytes.iter().all(|&x| x == 0));

    let mut secret_words = [0xDEAD_BEEF_CAFE_BABEu64; 8];
    ct_zeroize_u64(&mut secret_words);
    assert!(secret_words.iter().all(|&x| x == 0));
}

#[test]
fn test_timing_consistency_smoke() {
    let c0 = Arx512::new(&[0x00u8; KEY_SIZE], Profile::Balanced);
    let c1 = Arx512::new(&[0xFFu8; KEY_SIZE], Profile::Balanced);

    let samples = 20_000usize;
    let mut s0 = [0x00u8; BLOCK_SIZE];
    let mut s1 = [0xAAu8; BLOCK_SIZE];

    // Warmup
    for _ in 0..1_000 {
        s0 = c0.encrypt_block(black_box(&s0));
        s1 = c1.encrypt_block(black_box(&s1));
    }

    let t0 = Instant::now();
    for _ in 0..samples {
        s0 = c0.encrypt_block(black_box(&s0));
    }
    let d0 = t0.elapsed().as_secs_f64();
    black_box(s0);

    let t1 = Instant::now();
    for _ in 0..samples {
        s1 = c1.encrypt_block(black_box(&s1));
    }
    let d1 = t1.elapsed().as_secs_f64();
    black_box(s1);

    let ratio = if d0 > d1 { d0 / d1 } else { d1 / d0 };
    // Allow generous OS scheduling jitter in unit tests while catching gross branches
    assert!(
        ratio < 2.0,
        "Timing ratio too divergent: {:.4}x (d0={:.6}s, d1={:.6}s)",
        ratio,
        d0,
        d1
    );
}
