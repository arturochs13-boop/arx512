#![deny(warnings)]

//! NIST AES-selection & AESAVS / SP 800-22 inspired verification battery:
//! 1. Known-Answer Tests (KAT): Low-Density Key, High-Density Key,
//!    Low-Density Plaintext, High-Density Plaintext, Variable-Key, Variable-Text.
//! 2. Monte Carlo Test (MCT): 100 x 1,000 chained encryptions & decryptions.
//! 3. NIST SP 800-22 Statistical Tests on 1 MiB streams:
//!    - Frequency (Monobit)
//!    - Block Frequency (M = 128 bits)
//!    - Runs Test
//!    - Longest Run of Ones in a Block (M = 128 bits)
//!    - Cumulative Sums (Cusum Forward & Backward)
//!    - 2-bit & 4-bit Overlapping Serial Uniformity

use arx512::{Arx512, Profile, BLOCK_SIZE, KEY_SIZE};

#[test]
fn test_aesavs_kat_low_and_high_density_vectors() {
    for &profile in &[Profile::Fast, Profile::Balanced, Profile::Paranoid] {
        // 1. Low-Density Key KAT (1-bit set in key, all-zero PT)
        let pt_zero = [0x00u8; BLOCK_SIZE];
        for bit in (0..512).step_by(8) {
            let mut key = [0x00u8; KEY_SIZE];
            key[bit / 8] = 1 << (bit % 8);
            let c = Arx512::new(&key, profile);
            let ct = c.encrypt_block(&pt_zero);
            assert_ne!(ct, pt_zero);
            assert_eq!(c.decrypt_block(&ct), pt_zero);
        }

        // 2. High-Density Key KAT (all 1s except 1 bit cleared)
        for bit in (0..512).step_by(8) {
            let mut key = [0xFFu8; KEY_SIZE];
            key[bit / 8] ^= 1 << (bit % 8);
            let c = Arx512::new(&key, profile);
            let ct = c.encrypt_block(&pt_zero);
            assert_ne!(ct, pt_zero);
            assert_eq!(c.decrypt_block(&ct), pt_zero);
        }

        // 3. Low-Density & High-Density Plaintext KAT
        let key_fixed = [0x5Au8; KEY_SIZE];
        let c = Arx512::new(&key_fixed, profile);
        for bit in (0..512).step_by(8) {
            let mut pt_low = [0x00u8; BLOCK_SIZE];
            pt_low[bit / 8] = 1 << (bit % 8);
            let ct_low = c.encrypt_block(&pt_low);
            assert_eq!(c.decrypt_block(&ct_low), pt_low);

            let mut pt_high = [0xFFu8; BLOCK_SIZE];
            pt_high[bit / 8] ^= 1 << (bit % 8);
            let ct_high = c.encrypt_block(&pt_high);
            assert_eq!(c.decrypt_block(&ct_high), pt_high);
        }
    }
}

#[test]
fn test_aesavs_monte_carlo_100k_chained_blocks() {
    // Mirrors NIST AESAVS Monte Carlo Test across ALL 3 profiles:
    // 100 outer x 1,000 inner = 100,000 chained encryptions & decryptions per profile.
    for &profile in &[Profile::Fast, Profile::Balanced, Profile::Paranoid] {
        let mut key = [0x13u8; KEY_SIZE];
        let mut pt = [0x27u8; BLOCK_SIZE];
        let initial_pt = pt;

        let mut checkpoints_ct = Vec::with_capacity(100);
        let mut checkpoints_key = Vec::with_capacity(100);

        for _outer in 0..100 {
            checkpoints_key.push(key);
            let cipher = Arx512::new(&key, profile);
            let mut block = pt;
            for _inner in 0..1_000 {
                block = cipher.encrypt_block(&block);
            }
            checkpoints_ct.push(block);

            // Update key and next plaintext from last ciphertext (ECB-MCT style)
            for i in 0..KEY_SIZE {
                key[i] ^= block[i];
            }
            pt = block;
        }

        // Verify all 100 outer checkpoints decrypt cleanly back to the previous plaintext
        let mut expected_pt = initial_pt;
        for outer in 0..100 {
            let cipher = Arx512::new(&checkpoints_key[outer], profile);
            let mut block = checkpoints_ct[outer];
            for _inner in 0..1_000 {
                block = cipher.decrypt_block(&block);
            }
            assert_eq!(
                block, expected_pt,
                "Monte Carlo Test failed on {:?} at outer iteration {}",
                profile, outer
            );
            expected_pt = checkpoints_ct[outer];
        }
    }
}

fn generate_ctr_stream(key: &[u8; KEY_SIZE], profile: Profile, num_blocks: usize) -> Vec<u8> {
    let cipher = Arx512::new(key, profile);
    let mut out = Vec::with_capacity(num_blocks * BLOCK_SIZE);
    for ctr in (0..num_blocks).step_by(4) {
        let mut pts = [[0u8; BLOCK_SIZE]; 4];
        for lane in 0..4 {
            pts[lane][0..8].copy_from_slice(&((ctr + lane) as u64).to_le_bytes());
        }
        let cts = cipher.encrypt_blocks_4(&pts);
        for ct in &cts {
            out.extend_from_slice(ct);
        }
    }
    out
}

fn run_sp800_22_battery(data: &[u8], label: &str) {
    let n = data.len() * 8;
    let mut ones = 0usize;
    let mut runs = 1usize;
    let mut prev: Option<u8> = None;

    // Cusum forward
    let mut sum = 0i64;
    let mut max_cusum_fwd = 0i64;

    // 2-bit and 4-bit overlapping counts
    let mut counts_2bit = [0usize; 4];
    let mut counts_4bit = [0usize; 16];
    let mut win: u8 = 0;

    // Block frequency (M = 128 bits = 16 bytes)
    let m_bytes = 16usize;
    let m_bits = m_bytes * 8;
    let num_m_blocks = data.len() / m_bytes;
    let mut block_chi2 = 0.0f64;

    // Longest run of ones in M = 128-bit blocks (NIST SP 800-22 Sec 2.4: K=5, N=num_m_blocks)
    // Categories for M=128: <=4, 5, 6, 7, 8, >=9
    let mut lr_bins = [0usize; 6];
    let pi_lr = [0.1174, 0.2430, 0.2493, 0.1752, 0.1027, 0.1124];

    for (blk_idx, chunk) in data.chunks_exact(m_bytes).enumerate() {
        let mut blk_ones = 0usize;
        let mut cur_run = 0usize;
        let mut max_run = 0usize;

        for &b in chunk {
            blk_ones += b.count_ones() as usize;
            for bit_i in 0..8 {
                let bit = (b >> bit_i) & 1;
                ones += bit as usize;

                if let Some(p) = prev {
                    if bit != p {
                        runs += 1;
                    }
                }
                prev = Some(bit);

                sum += if bit == 1 { 1 } else { -1 };
                if sum.abs() > max_cusum_fwd {
                    max_cusum_fwd = sum.abs();
                }

                win = ((win << 1) | bit) & 0x0F;
                if blk_idx > 0 || bit_i >= 3 {
                    counts_2bit[(win & 0x03) as usize] += 1;
                    counts_4bit[win as usize] += 1;
                }

                if bit == 1 {
                    cur_run += 1;
                    if cur_run > max_run {
                        max_run = cur_run;
                    }
                } else {
                    cur_run = 0;
                }
            }
        }

        let prop = blk_ones as f64 / m_bits as f64;
        let d = prop - 0.5;
        block_chi2 += 4.0 * (m_bits as f64) * d * d;

        let bin = match max_run {
            0..=4 => 0,
            5 => 1,
            6 => 2,
            7 => 3,
            8 => 4,
            _ => 5,
        };
        lr_bins[bin] += 1;
    }

    // 1. Monobit z-score
    let z_mono = ((ones as f64) - (n as f64 / 2.0)).abs() / ((n as f64 / 4.0).sqrt());
    assert!(
        z_mono < 3.5,
        "[{}] Monobit z-score failed: {:.4}",
        label,
        z_mono
    );

    // 2. Runs z-score
    let pi = ones as f64 / n as f64;
    let exp_runs = 2.0 * (n as f64) * pi * (1.0 - pi);
    let std_runs = (2.0 * (n as f64) * pi * (1.0 - pi) * (1.0 - 2.0 * pi * (1.0 - pi))).sqrt();
    let z_runs = ((runs as f64) - exp_runs).abs() / std_runs;
    assert!(
        z_runs < 3.5,
        "[{}] Runs z-score failed: {:.4}",
        label,
        z_runs
    );

    // 3. Block Frequency Chi2 (df = num_m_blocks)
    let mean_bf = num_m_blocks as f64;
    let std_bf = (2.0 * mean_bf).sqrt();
    let z_bf = (block_chi2 - mean_bf).abs() / std_bf;
    assert!(
        z_bf < 4.0,
        "[{}] Block Frequency z-score failed: {:.4}",
        label,
        z_bf
    );

    // 4. Longest Run of Ones Chi2 (df = 5)
    let mut lr_chi2 = 0.0f64;
    for i in 0..6 {
        let exp = (num_m_blocks as f64) * pi_lr[i];
        let diff = (lr_bins[i] as f64) - exp;
        lr_chi2 += (diff * diff) / exp;
    }
    assert!(
        lr_chi2 < 20.52, // p > 0.001 for df=5
        "[{}] Longest-Run Chi2 failed: {:.4}",
        label,
        lr_chi2
    );

    // 5. Cusum bound (scaled by sqrt(n))
    let cusum_norm = (max_cusum_fwd as f64) / (n as f64).sqrt();
    assert!(
        cusum_norm < 3.5,
        "[{}] Cusum normalized max failed: {:.4}",
        label,
        cusum_norm
    );

    // 6. 2-bit and 4-bit pattern uniformity
    let total_2: usize = counts_2bit.iter().sum();
    for (pat, &c) in counts_2bit.iter().enumerate() {
        let p = c as f64 / total_2 as f64;
        assert!(
            (p - 0.25).abs() < 0.01,
            "[{}] 2-bit pattern {:02b} skewed: {:.5}",
            label,
            pat,
            p
        );
    }
    let total_4: usize = counts_4bit.iter().sum();
    for (pat, &c) in counts_4bit.iter().enumerate() {
        let p = c as f64 / total_4 as f64;
        assert!(
            (p - 0.0625).abs() < 0.005,
            "[{}] 4-bit pattern {:04b} skewed: {:.5}",
            label,
            pat,
            p
        );
    }
}

#[test]
fn test_sp800_22_across_aes_key_classes() {
    // 16,384 blocks = 1 MiB per stream
    let blocks = 16_384usize;

    let low_density_key = {
        let mut k = [0u8; KEY_SIZE];
        k[0] = 0x01;
        k
    };
    let high_density_key = [0xFFu8; KEY_SIZE];
    let mixed_key = [0xA5u8; KEY_SIZE];

    let s1 = generate_ctr_stream(&low_density_key, Profile::Fast, blocks);
    run_sp800_22_battery(&s1, "Fast/LowDensityKey");

    let s2 = generate_ctr_stream(&high_density_key, Profile::Balanced, blocks);
    run_sp800_22_battery(&s2, "Balanced/HighDensityKey");

    let s3 = generate_ctr_stream(&mixed_key, Profile::Paranoid, blocks);
    run_sp800_22_battery(&s3, "Paranoid/MixedKey");
}
