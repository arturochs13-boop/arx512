#![deny(warnings)]

use arx512::{ct_eq, Arx512, Profile, BLOCK_SIZE, KEY_SIZE};
use std::hint::black_box;
use std::time::Instant;

/// Deterministic SplitMix64 PRNG for reproducible test vectors and benchmarks.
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

fn hex_str(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        s.push_str(&format!("{:02x}", b));
    }
    s
}

fn hamming_distance(a: &[u8; BLOCK_SIZE], b: &[u8; BLOCK_SIZE]) -> u32 {
    let mut dist = 0u32;
    for i in 0..BLOCK_SIZE {
        dist += (a[i] ^ b[i]).count_ones();
    }
    dist
}

fn bench_profile(profile: Profile, blocks: usize) {
    let mut rng = SplitMix64(0xDEAD_BEEF_CAFE_BABE);
    let mut key = [0u8; KEY_SIZE];
    let mut block = [0u8; BLOCK_SIZE];
    rng.fill_bytes(&mut key);
    rng.fill_bytes(&mut block);

    let cipher = Arx512::new(&key, profile);

    // Warmup
    let mut state = block;
    for _ in 0..10_000 {
        state = cipher.encrypt_block(black_box(&state));
    }

    // Encryption throughput
    let start_enc = Instant::now();
    for _ in 0..blocks {
        state = cipher.encrypt_block(black_box(&state));
    }
    let elapsed_enc = start_enc.elapsed();
    black_box(state);

    // Decryption throughput
    let start_dec = Instant::now();
    for _ in 0..blocks {
        state = cipher.decrypt_block(black_box(&state));
    }
    let elapsed_dec = start_dec.elapsed();
    black_box(state);

    let total_bytes = (blocks * BLOCK_SIZE) as f64;
    let enc_secs = elapsed_enc.as_secs_f64();
    let dec_secs = elapsed_dec.as_secs_f64();
    let enc_mbs = (total_bytes / (1024.0 * 1024.0)) / enc_secs;
    let dec_mbs = (total_bytes / (1024.0 * 1024.0)) / dec_secs;
    let enc_ns_per_block = (elapsed_enc.as_nanos() as f64) / (blocks as f64);
    let dec_ns_per_block = (elapsed_dec.as_nanos() as f64) / (blocks as f64);

    println!(
        "  {:<22} | Enc: {:7.2} MB/s ({:6.2} ns/blk) | Dec: {:7.2} MB/s ({:6.2} ns/blk)",
        profile.name(),
        enc_mbs,
        enc_ns_per_block,
        dec_mbs,
        dec_ns_per_block
    );

    // 4-block parallel batch throughput (ILP / CTR-mode style)
    let batch_iters = blocks / 4;
    let mut batch = [block; 4];
    for i in 0..4 {
        batch[i][0] ^= i as u8;
    }
    let start_b4 = Instant::now();
    for _ in 0..batch_iters {
        batch = cipher.encrypt_blocks_4(black_box(&batch));
    }
    let elapsed_b4 = start_b4.elapsed();
    black_box(batch);
    let b4_secs = elapsed_b4.as_secs_f64();
    let b4_mbs = (total_bytes / (1024.0 * 1024.0)) / b4_secs;
    let b4_ns = (elapsed_b4.as_nanos() as f64) / (blocks as f64);
    println!(
        "  {:<22} | 4x-Parallel Enc: {:7.2} MB/s ({:6.2} ns/blk)",
        "",
        b4_mbs,
        b4_ns
    );
}

fn run_timing_consistency_check(profile: Profile, samples: usize) {
    let key_zero = [0x00u8; KEY_SIZE];
    let key_ff = [0xFFu8; KEY_SIZE];
    let pt_zero = [0x00u8; BLOCK_SIZE];
    let pt_alt = [0xAAu8; BLOCK_SIZE];

    let c_zero = Arx512::new(&key_zero, profile);
    let c_ff = Arx512::new(&key_ff, profile);

    let measure = |c: &Arx512, pt: &[u8; BLOCK_SIZE]| -> f64 {
        let mut s = *pt;
        // Warmup
        for _ in 0..5_000 {
            s = c.encrypt_block(black_box(&s));
        }
        let t0 = Instant::now();
        for _ in 0..samples {
            s = c.encrypt_block(black_box(&s));
        }
        let dt = t0.elapsed();
        black_box(s);
        (dt.as_nanos() as f64) / (samples as f64)
    };

    let t_zz = measure(&c_zero, &pt_zero);
    let t_fa = measure(&c_ff, &pt_alt);
    let ratio = if t_zz > t_fa { t_zz / t_fa } else { t_fa / t_zz };

    println!(
        "  {:<22} | Key0/PT0: {:6.2} ns/blk | KeyFF/PTAA: {:6.2} ns/blk | Ratio: {:.4}x",
        profile.name(),
        t_zz,
        t_fa,
        ratio
    );
}

fn run_avalanche_report(profile: Profile, trials: usize) {
    let mut rng = SplitMix64(0x1234_5678_9ABC_DEF0);
    let mut pt_bits_sum = 0u64;
    let mut key_bits_sum = 0u64;

    for t in 0..trials {
        let mut key = [0u8; KEY_SIZE];
        let mut pt = [0u8; BLOCK_SIZE];
        rng.fill_bytes(&mut key);
        rng.fill_bytes(&mut pt);

        let cipher = Arx512::new(&key, profile);
        let ct1 = cipher.encrypt_block(&pt);

        // 1-bit plaintext flip
        let bit_pos = t % 512;
        let mut pt2 = pt;
        pt2[bit_pos / 8] ^= 1 << (bit_pos % 8);
        let ct2 = cipher.encrypt_block(&pt2);
        pt_bits_sum += hamming_distance(&ct1, &ct2) as u64;

        // 1-bit key flip
        let mut key2 = key;
        key2[bit_pos / 8] ^= 1 << (bit_pos % 8);
        let cipher2 = Arx512::new(&key2, profile);
        let ct3 = cipher2.encrypt_block(&pt);
        key_bits_sum += hamming_distance(&ct1, &ct3) as u64;
    }

    let pt_avg = (pt_bits_sum as f64) / (trials as f64);
    let key_avg = (key_bits_sum as f64) / (trials as f64);
    println!(
        "  {:<22} | PT SAC: {:6.2}/512 ({:5.2}%) | Key SAC: {:6.2}/512 ({:5.2}%)",
        profile.name(),
        pt_avg,
        (pt_avg / 512.0) * 100.0,
        key_avg,
        (key_avg / 512.0) * 100.0
    );
}

fn run_reduced_round_diffusion() {
    let mut rng = SplitMix64(0x0F1E_2D3C_4B5A_6978);
    let mut key = [0u8; KEY_SIZE];
    let mut pt = [0u8; BLOCK_SIZE];
    rng.fill_bytes(&mut key);
    rng.fill_bytes(&mut pt);

    let trials = 200usize;
    for rounds in [1usize, 2, 3, 4, 8, 16, 24, 32] {
        let cipher = Arx512::with_rounds(&key, rounds);
        let mut sum = 0u64;
        for t in 0..trials {
            rng.fill_bytes(&mut pt);
            let ct1 = cipher.encrypt_block(&pt);
            let mut pt2 = pt;
            let bit = t % 512;
            pt2[bit / 8] ^= 1 << (bit % 8);
            let ct2 = cipher.encrypt_block(&pt2);
            sum += hamming_distance(&ct1, &ct2) as u64;
        }
        let avg = (sum as f64) / (trials as f64);
        println!(
            "  Rounds {:2} | Avg flipped bits: {:6.2}/512 ({:5.2}%)",
            rounds,
            avg,
            (avg / 512.0) * 100.0
        );
    }
}

fn main() {
    println!("======================================================================");
    println!("  ARX-512 Experimental 512-bit Block Cipher - CLI & Benchmark Suite");
    println!("  WARNING: Experimental prototype. Not for production cryptography.");
    println!("======================================================================");

    // 1. Deterministic self-test vector
    let key = [0x11u8; KEY_SIZE];
    let pt = [0x42u8; BLOCK_SIZE];
    let cipher = Arx512::new(&key, Profile::Balanced);
    let ct = cipher.encrypt_block(&pt);
    let dec = cipher.decrypt_block(&ct);
    assert_eq!(ct_eq(&pt, &dec), 1, "Round-trip verification failed!");

    println!("\n[1] Sample Vector (Balanced / 24 rounds):");
    println!("  Key[0..16] : {}...", hex_str(&key[..16]));
    println!("  PT [0..16] : {}...", hex_str(&pt[..16]));
    println!("  CT [0..16] : {}...", hex_str(&ct[..16]));
    println!("  Round-trip : PASS (ct_eq == 1)");

    // 2. Avalanche (SAC) across profiles
    println!("\n[2] Strict Avalanche Criterion (SAC, 500 trials per profile):");
    for p in [Profile::Fast, Profile::Balanced, Profile::Paranoid] {
        run_avalanche_report(p, 500);
    }

    // 3. Reduced-round diffusion
    println!("\n[3] Reduced-Round Diffusion (1-bit PT flip, 200 trials):");
    run_reduced_round_diffusion();

    // 4. Throughput benchmark
    let bench_blocks = 200_000usize;
    println!(
        "\n[4] Throughput Benchmark ({} blocks = {:.2} MiB per profile):",
        bench_blocks,
        (bench_blocks * BLOCK_SIZE) as f64 / (1024.0 * 1024.0)
    );
    for p in [Profile::Fast, Profile::Balanced, Profile::Paranoid] {
        bench_profile(p, bench_blocks);
    }

    // 5. Timing consistency
    println!("\n[5] Timing Consistency Comparison (200,000 blocks per input class):");
    for p in [Profile::Fast, Profile::Balanced, Profile::Paranoid] {
        run_timing_consistency_check(p, 200_000);
    }

    println!("\nAll CLI checks completed successfully.");
}
