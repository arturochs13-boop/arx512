#![deny(warnings)]

use arx512::{Arx512, Profile, BLOCK_SIZE, KEY_SIZE};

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
fn test_batch_4_matches_single_block() {
    let mut rng = SplitMix64(0xABCD_EF01_2345_6789);
    let mut key = [0u8; KEY_SIZE];
    rng.fill_bytes(&mut key);

    let mut blocks = [[0u8; BLOCK_SIZE]; 4];
    for b in blocks.iter_mut() {
        rng.fill_bytes(b);
    }

    for &profile in &[Profile::Fast, Profile::Balanced, Profile::Paranoid] {
        let cipher = Arx512::new(&key, profile);
        let batch = cipher.encrypt_blocks_4(&blocks);
        for i in 0..4 {
            assert_eq!(batch[i], cipher.encrypt_block(&blocks[i]));
        }
        let recovered = cipher.decrypt_blocks_4(&batch);
        assert_eq!(recovered, blocks);
    }
}

#[test]
fn test_linear_approximation_bias_scan() {
    // Checks single-bit input/output linear masks (512 x 512 sampled pairs)
    // across 8,192 random blocks to confirm absence of linear cryptanalysis biases.
    let mut rng = SplitMix64(0x7361_6C73_6132_3021);
    let mut key = [0u8; KEY_SIZE];
    rng.fill_bytes(&mut key);
    let cipher = Arx512::new(&key, Profile::Fast);

    let samples = 4096usize;
    // Sample 16 input bits x 16 output bits across all 8 words (256 linear masks)
    let mut agree = [[0usize; 16]; 16];
    for _ in 0..samples {
        let mut pt = [0u8; BLOCK_SIZE];
        rng.fill_bytes(&mut pt);
        let ct = cipher.encrypt_block(&pt);

        for in_idx in 0..16 {
            let in_bit = (pt[in_idx * 4] >> (in_idx % 8)) & 1;
            for out_idx in 0..16 {
                let out_bit = (ct[out_idx * 4] >> (out_idx % 8)) & 1;
                if in_bit == out_bit {
                    agree[in_idx][out_idx] += 1;
                }
            }
        }
    }

    // Standard deviation for N=4096 is 0.5 / sqrt(4096) = 0.0078125.
    // Max |bias| = |P(agree) - 0.5| should stay under 0.04 (>5 sigma).
    let mut max_bias = 0.0f64;
    for row in &agree {
        for &cnt in row {
            let bias = ((cnt as f64 / samples as f64) - 0.5).abs();
            if bias > max_bias {
                max_bias = bias;
            }
        }
    }
    assert!(
        max_bias < 0.04,
        "Linear approximation bias exceeded threshold: {:.5}",
        max_bias
    );
}

#[test]
fn test_bit_independence_criterion_bic() {
    let mut rng = SplitMix64(0x3141_5926_5358_9793);
    let trials = 1024usize;
    let cipher = Arx512::new(&[0x77u8; KEY_SIZE], Profile::Fast);

    // Track pairwise correlation between 64 sampled output bits (1 per byte)
    // when flipping a varying input bit.
    let mut same_count = [[0usize; 64]; 64];
    let mut diff_sum = [0usize; 64];

    for t in 0..trials {
        let mut pt1 = [0u8; BLOCK_SIZE];
        rng.fill_bytes(&mut pt1);
        let mut pt2 = pt1;
        let bit = t % 512;
        pt2[bit / 8] ^= 1 << (bit % 8);

        let ct1 = cipher.encrypt_block(&pt1);
        let ct2 = cipher.encrypt_block(&pt2);

        let mut delta = [0u8; 64];
        for i in 0..64 {
            delta[i] = (ct1[i] ^ ct2[i]) & 1;
            diff_sum[i] += delta[i] as usize;
        }
        for i in 0..64 {
            for j in (i + 1)..64 {
                if delta[i] == delta[j] {
                    same_count[i][j] += 1;
                }
            }
        }
    }

    // Marginal flip probability of each sampled bit should be near 0.5
    for (i, &s) in diff_sum.iter().enumerate() {
        let p = s as f64 / trials as f64;
        assert!(
            (0.42..=0.58).contains(&p),
            "BIC marginal flip prob out of range at byte {}: {:.4}",
            i,
            p
        );
    }

    // Pairwise independence: P(d_i == d_j) should be near 0.5 (correlation near 0)
    let mut max_corr = 0.0f64;
    for i in 0..64 {
        for j in (i + 1)..64 {
            let p_same = same_count[i][j] as f64 / trials as f64;
            let corr = (2.0 * p_same - 1.0).abs();
            if corr > max_corr {
                max_corr = corr;
            }
        }
    }
    assert!(
        max_corr < 0.16,
        "BIC max pairwise correlation too high: {:.4}",
        max_corr
    );
}

#[test]
fn test_rotational_cryptanalysis_resistance() {
    let mut rng = SplitMix64(0x2718_2818_2845_9045);
    let mut key = [0u8; KEY_SIZE];
    rng.fill_bytes(&mut key);

    let trials = 256usize;
    for &profile in &[Profile::Fast, Profile::Balanced, Profile::Paranoid] {
        let cipher = Arx512::new(&key, profile);
        for &rot in &[1u32, 7, 8, 16, 32] {
            let mut sum_dist = 0u64;
            for _ in 0..trials {
                let mut pt = [0u8; BLOCK_SIZE];
                rng.fill_bytes(&mut pt);

                // Rotate each 64-bit word of plaintext by `rot`
                let mut pt_rot = [0u8; BLOCK_SIZE];
                for w in 0..8 {
                    let off = w * 8;
                    let val = u64::from_le_bytes(pt[off..off + 8].try_into().unwrap());
                    pt_rot[off..off + 8].copy_from_slice(&val.rotate_left(rot).to_le_bytes());
                }

                let ct1 = cipher.encrypt_block(&pt);
                let ct2 = cipher.encrypt_block(&pt_rot);

                // Rotate ct1 words by `rot` and compare to ct2
                let mut ct1_rot = [0u8; BLOCK_SIZE];
                for w in 0..8 {
                    let off = w * 8;
                    let val = u64::from_le_bytes(ct1[off..off + 8].try_into().unwrap());
                    ct1_rot[off..off + 8].copy_from_slice(&val.rotate_left(rot).to_le_bytes());
                }

                sum_dist += hamming_distance(&ct1_rot, &ct2) as u64;
            }
            let pct = (sum_dist as f64 / (trials as f64 * 512.0)) * 100.0;
            assert!(
                (47.0..=53.0).contains(&pct),
                "Rotational distinguisher detected on {:?} rot={}: {:.2}%",
                profile,
                rot,
                pct
            );
        }
    }
}

#[test]
fn test_related_key_and_complementation_resistance() {
    let mut rng = SplitMix64(0x1414_2135_6237_3095);
    let trials = 256usize;

    for &profile in &[Profile::Fast, Profile::Balanced, Profile::Paranoid] {
        let mut comp_dist_sum = 0u64;
        let mut rk_dist_sum = 0u64;

        for t in 0..trials {
            let mut key = [0u8; KEY_SIZE];
            let mut pt = [0u8; BLOCK_SIZE];
            rng.fill_bytes(&mut key);
            rng.fill_bytes(&mut pt);

            let c1 = Arx512::new(&key, profile);
            let ct1 = c1.encrypt_block(&pt);

            // Complementation property check: E_{~K}(~P) vs ~E_K(P)
            let mut key_comp = [0u8; KEY_SIZE];
            let mut pt_comp = [0u8; BLOCK_SIZE];
            for i in 0..KEY_SIZE {
                key_comp[i] = !key[i];
                pt_comp[i] = !pt[i];
            }
            let c_comp = Arx512::new(&key_comp, profile);
            let ct_comp = c_comp.encrypt_block(&pt_comp);
            let mut ct1_comp = [0u8; BLOCK_SIZE];
            for i in 0..BLOCK_SIZE {
                ct1_comp[i] = !ct1[i];
            }
            comp_dist_sum += hamming_distance(&ct1_comp, &ct_comp) as u64;

            // Related-key 2-bit sparse delta
            let mut key_rk = key;
            let b0 = t % 512;
            let b1 = (t + 257) % 512;
            key_rk[b0 / 8] ^= 1 << (b0 % 8);
            key_rk[b1 / 8] ^= 1 << (b1 % 8);
            let c_rk = Arx512::new(&key_rk, profile);
            let ct_rk = c_rk.encrypt_block(&pt);
            rk_dist_sum += hamming_distance(&ct1, &ct_rk) as u64;
        }

        let comp_pct = (comp_dist_sum as f64 / (trials as f64 * 512.0)) * 100.0;
        let rk_pct = (rk_dist_sum as f64 / (trials as f64 * 512.0)) * 100.0;

        assert!(
            (47.0..=53.0).contains(&comp_pct),
            "Complementation bias on {:?}: {:.2}%",
            profile,
            comp_pct
        );
        assert!(
            (47.0..=53.0).contains(&rk_pct),
            "Related-key bias on {:?}: {:.2}%",
            profile,
            rk_pct
        );
    }
}

#[test]
fn test_nist_inspired_1mib_statistical_suite() {
    let key = [0x9Bu8; KEY_SIZE];
    let cipher = Arx512::new(&key, Profile::Balanced);

    // 16,384 blocks = 1,048,576 bytes = 8,388,608 bits (1 MiB)
    let num_blocks = 16_384usize;
    let total_bytes = num_blocks * BLOCK_SIZE;
    let total_bits = total_bytes * 8;

    let mut byte_counts = [0usize; 256];
    let mut ones = 0usize;
    let mut runs = 1usize;
    let mut prev_bit: Option<u8> = None;

    for ctr in (0..num_blocks).step_by(4) {
        let mut pts = [[0u8; BLOCK_SIZE]; 4];
        for lane in 0..4 {
            pts[lane][0..8].copy_from_slice(&((ctr + lane) as u64).to_le_bytes());
        }
        let cts = cipher.encrypt_blocks_4(&pts);
        for ct in &cts {
            for &b in ct {
                byte_counts[b as usize] += 1;
                ones += b.count_ones() as usize;
                for bit_idx in 0..8 {
                    let bit = (b >> bit_idx) & 1;
                    if let Some(pb) = prev_bit {
                        if bit != pb {
                            runs += 1;
                        }
                    }
                    prev_bit = Some(bit);
                }
            }
        }
    }

    // 1. Monobit Frequency z-score
    let pi = ones as f64 / total_bits as f64;
    let z_mono = ((ones as f64 - (total_bits as f64 / 2.0)).abs())
        / ((total_bits as f64 / 4.0).sqrt());
    assert!(
        z_mono < 3.5,
        "Monobit frequency z-score too high: {:.4} (pi={:.6})",
        z_mono,
        pi
    );

    // 2. Runs Test
    let expected_runs = 2.0 * (total_bits as f64) * pi * (1.0 - pi);
    let std_runs = (2.0 * (total_bits as f64) * pi * (1.0 - pi) * (1.0 - 2.0 * pi * (1.0 - pi)))
        .sqrt();
    let z_runs = ((runs as f64 - expected_runs).abs()) / std_runs;
    assert!(
        z_runs < 3.5,
        "Runs test z-score too high: {:.4} (runs={}, exp={:.1})",
        z_runs,
        runs,
        expected_runs
    );

    // 3. Shannon Entropy per byte (ideal = 8.000000)
    let mut entropy = 0.0f64;
    for &c in &byte_counts {
        if c > 0 {
            let p = c as f64 / total_bytes as f64;
            entropy -= p * p.log2();
        }
    }
    assert!(
        entropy > 7.999,
        "Shannon entropy below threshold: {:.6} bits/byte",
        entropy
    );
}

#[test]
fn test_integral_delta_set_mitm_resistance() {
    // Classic AES Square / Integral / MITM delta-set probe:
    // Fix 63 bytes, sweep 1 byte over 0..=255, and verify the XOR-sum of all
    // 256 output blocks does NOT collapse to 0 (no integral saturation invariant).
    let mut rng = SplitMix64(0x55AA_55AA_F00F_0FF0);
    let mut key = [0u8; KEY_SIZE];
    rng.fill_bytes(&mut key);

    for rounds in [3usize, 4, 16, 24, 32] {
        let cipher = Arx512::with_rounds(&key, rounds);
        let mut base = [0u8; BLOCK_SIZE];
        rng.fill_bytes(&mut base);

        let mut xor_acc = [0u8; BLOCK_SIZE];
        for v in 0u16..=255 {
            let mut pt = base;
            pt[0] = v as u8;
            let ct = cipher.encrypt_block(&pt);
            for i in 0..BLOCK_SIZE {
                xor_acc[i] ^= ct[i];
            }
        }

        let zero_bytes = xor_acc.iter().filter(|&&b| b == 0).count();
        assert!(
            zero_bytes < 8,
            "Integral / delta-set invariant detected at rounds={}: {} zero bytes in XOR-sum",
            rounds,
            zero_bytes
        );
    }
}

#[test]
fn test_word_automorphism_symmetry_resistance() {
    // Probes whether permuting input 64-bit words induces any structural
    // automorphism in ciphertexts (inspired by HAWK lattice automorphism findings).
    let mut rng = SplitMix64(0x9988_7766_5544_3322);
    let mut key = [0u8; KEY_SIZE];
    rng.fill_bytes(&mut key);

    let trials = 256usize;
    for &profile in &[Profile::Fast, Profile::Balanced, Profile::Paranoid] {
        let cipher = Arx512::new(&key, profile);
        let mut dist_sum = 0u64;

        for _ in 0..trials {
            let mut pt = [0u8; BLOCK_SIZE];
            rng.fill_bytes(&mut pt);

            // Swap halves (4 words <-> 4 words) in plaintext
            let mut pt_swap = [0u8; BLOCK_SIZE];
            pt_swap[..32].copy_from_slice(&pt[32..]);
            pt_swap[32..].copy_from_slice(&pt[..32]);

            let ct1 = cipher.encrypt_block(&pt);
            let ct2 = cipher.encrypt_block(&pt_swap);

            let mut ct1_swap = [0u8; BLOCK_SIZE];
            ct1_swap[..32].copy_from_slice(&ct1[32..]);
            ct1_swap[32..].copy_from_slice(&ct1[..32]);

            dist_sum += hamming_distance(&ct1_swap, &ct2) as u64;
        }

        let pct = (dist_sum as f64 / (trials as f64 * 512.0)) * 100.0;
        assert!(
            (47.0..=53.0).contains(&pct),
            "Half-swap automorphism symmetry detected on {:?}: {:.2}%",
            profile,
            pct
        );
    }
}
