//! PHI benchmark harness.
//!
//! Run with `cargo run --release --example attacks`.
//! An optional substring filter selects benchmarks, e.g.
//! `cargo run --release --example attacks -- wiener`.

use std::env;
use std::hint::black_box;
use std::sync::atomic::AtomicBool;
use std::time::Instant;

use num_bigint::{BigInt, BigUint, Sign};
use num_integer::Integer;
use num_traits::{One, Zero};

use phi::attacks::{
    common_factor, common_modulus, ecm, fermat, franklin_reiter, hastad, low_exponent,
    pollard_brent, pollard_pm1, wiener,
};
use phi::math::integer_root::{exact_nth_root, nth_root};
use phi::rsa::{Attack, CipherPair, RsaProblem, Solver, SolverConfig};

const WARMUP: usize = 2;
const SAMPLES: usize = 11;
/// Smallest time a single measured sample should span before per-iteration times
/// are derived from it, so timer granularity does not distort fast operations.
const MIN_SAMPLE_NS: u128 = 200_000;
const MAX_BATCH: u64 = 1_000_000;

struct Summary {
    median_us: f64,
    min_us: f64,
    max_us: f64,
    mean_us: f64,
    sd_us: f64,
}

fn summarize(samples_us: &mut [f64]) -> Summary {
    samples_us.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let n = samples_us.len();
    let median = if n % 2 == 1 {
        samples_us[n / 2]
    } else {
        (samples_us[n / 2 - 1] + samples_us[n / 2]) / 2.0
    };
    let min = samples_us[0];
    let max = samples_us[n - 1];
    let mean = samples_us.iter().sum::<f64>() / n as f64;
    let variance = samples_us.iter().map(|v| (v - mean).powi(2)).sum::<f64>()
        / (n.saturating_sub(1).max(1) as f64);
    Summary {
        median_us: median,
        min_us: min,
        max_us: max,
        mean_us: mean,
        sd_us: variance.sqrt(),
    }
}

fn fmt_time(us: f64) -> String {
    if us >= 1_000_000.0 {
        format!("{:.3}s", us / 1_000_000.0)
    } else if us >= 1_000.0 {
        format!("{:.3}ms", us / 1_000.0)
    } else {
        format!("{:.3}us", us)
    }
}

struct Harness {
    filter: Option<String>,
}

impl Harness {
    fn want(&self, name: &str) -> bool {
        match &self.filter {
            Some(filter) => name.contains(filter.as_str()),
            None => true,
        }
    }

    fn section(&self, title: &str) {
        if self.want(title) {
            println!("\n=== {title} ===");
        }
    }

    /// Runs `f` with warm-up and repeated timed batches; `f` returns success.
    fn bench(&self, name: &str, mut f: impl FnMut() -> bool) {
        if !self.want(name) {
            return;
        }

        for _ in 0..WARMUP {
            black_box(f());
        }

        let mut batch = 1u64;
        loop {
            let start = Instant::now();
            for _ in 0..batch {
                black_box(f());
            }
            if start.elapsed().as_nanos() >= MIN_SAMPLE_NS || batch >= MAX_BATCH {
                break;
            }
            batch = (batch * 2).max(1);
        }

        let mut samples_us = Vec::with_capacity(SAMPLES);
        let mut successes = 0usize;
        let mut total = 0usize;
        for _ in 0..SAMPLES {
            let start = Instant::now();
            for _ in 0..batch {
                successes += usize::from(f());
                total += 1;
            }
            samples_us.push(start.elapsed().as_secs_f64() * 1e6 / batch as f64);
            black_box(successes);
        }

        let stats = summarize(&mut samples_us);
        println!(
            "  {name:<32} median={} min={} max={} mean={} sd={} n={batch} ok={successes}/{total}",
            fmt_time(stats.median_us),
            fmt_time(stats.min_us),
            fmt_time(stats.max_us),
            fmt_time(stats.mean_us),
            fmt_time(stats.sd_us),
        );
    }
}

// Deterministic fixtures

/// Deterministic xorshift64* sequence used to build reproducible inputs.
fn patterned_integer(bits: usize, seed: u64) -> BigUint {
    let byte_count = bits.div_ceil(8);
    let mut state = seed;
    let mut bytes = Vec::with_capacity(byte_count);

    for _ in 0..byte_count {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        bytes.push((state >> 32) as u8);
    }

    let excess_bits = byte_count * 8 - bits;
    bytes[0] &= 0xff >> excess_bits;
    bytes[0] |= 1 << (7 - excess_bits);
    *bytes.last_mut().unwrap() |= 1;
    BigUint::from_bytes_be(&bytes)
}

/// Deterministic Miller-Rabin (7 bases, valid for n < 2^64).
fn is_prime_u64(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    for p in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        if n == p {
            return true;
        }
        if n.is_multiple_of(p) {
            return false;
        }
    }
    let mut d = n - 1;
    let mut s = 0u32;
    while d.is_multiple_of(2) {
        d /= 2;
        s += 1;
    }
    for a in [2u64, 325, 9_375, 28_178, 450_775, 9_780_504, 1_795_265_022] {
        let mut x = modpow_u64(a % n, d, n);
        if x == 1 || x == n - 1 {
            continue;
        }
        let mut witness = true;
        for _ in 1..s {
            x = (x as u128 * x as u128 % n as u128) as u64;
            if x == n - 1 {
                witness = false;
                break;
            }
        }
        if witness {
            return false;
        }
    }
    true
}

fn modpow_u64(mut base: u64, mut exp: u64, modulus: u64) -> u64 {
    let mut result = 1u64;
    base %= modulus;
    while exp > 0 {
        if exp & 1 == 1 {
            result = (result as u128 * base as u128 % modulus as u128) as u64;
        }
        base = (base as u128 * base as u128 % modulus as u128) as u64;
        exp >>= 1;
    }
    result
}

fn next_prime(start: u64) -> u64 {
    let mut n = start | 1;
    while !is_prime_u64(n) {
        n += 2;
    }
    n
}

fn semiprime_bits(bits: usize, seed: u64) -> (BigUint, BigUint, BigUint) {
    let half = bits / 2;
    let p = BigUint::from(next_prime((1u64 << half.saturating_sub(1)) + seed));
    let q = BigUint::from(next_prime(
        (1u64 << half.saturating_sub(1)) + seed + 1 + 1_000_003,
    ));
    let q = if q == p { &q + 2u32 } else { q };
    let n = &p * &q;
    (p, q, n)
}

fn inv_mod(a: &BigUint, m: &BigUint) -> BigUint {
    let egcd = BigInt::from_biguint(Sign::Plus, a.clone())
        .extended_gcd(&BigInt::from_biguint(Sign::Plus, m.clone()));
    assert!(egcd.gcd.is_one());
    egcd.x
        .mod_floor(&BigInt::from_biguint(Sign::Plus, m.clone()))
        .to_biguint()
        .unwrap()
}

// Arithmetic primitives

fn bench_arithmetic(h: &Harness) {
    h.section("Arithmetic primitives");

    for bits in [64usize, 128, 256, 512, 1024, 2048, 4096] {
        let a = patterned_integer(bits, 0x5048_4901 ^ bits as u64);
        let b = patterned_integer(bits, 0x5048_4902 ^ bits as u64);
        let modulus = patterned_integer(bits, 0x5048_4903 ^ bits as u64) | BigUint::one();
        let mut inv_base = patterned_integer(bits, 0x5048_4904 ^ bits as u64);
        while !inv_base.gcd(&modulus).is_one() {
            inv_base += 2u32;
        }

        h.bench(&format!("mul {bits}-bit"), || {
            black_box(&a * &b);
            true
        });
        h.bench(&format!("div_rem {bits}-bit"), || {
            black_box((&a * &b).div_rem(&b));
            true
        });
        h.bench(&format!("modmul {bits}-bit"), || {
            black_box((&a * &b) % &modulus);
            true
        });
        h.bench(&format!("gcd {bits}-bit"), || {
            black_box(a.gcd(&b));
            true
        });
        h.bench(&format!("ext_gcd {bits}-bit"), || {
            let big_a = BigInt::from_biguint(Sign::Plus, a.clone());
            let big_b = BigInt::from_biguint(Sign::Plus, b.clone());
            black_box(big_a.extended_gcd(&big_b));
            true
        });
        h.bench(&format!("sqrt {bits}-bit"), || {
            black_box(&a * &b).sqrt();
            true
        });
        h.bench(&format!("nth_root3 {bits}-bit"), || {
            black_box(nth_root(&(&a * &b), 3));
            true
        });
        h.bench(&format!("modpow e=65537 {bits}-bit"), || {
            black_box(a.modpow(&BigUint::from(65_537u32), &modulus));
            true
        });
        h.bench(&format!("modpow full-exp {bits}-bit"), || {
            black_box(a.modpow(&b, &modulus));
            true
        });
        h.bench(&format!("mod_inverse {bits}-bit"), || {
            black_box(inv_mod(&inv_base, &modulus));
            true
        });
        h.bench(&format!("exact_nth_root3 {bits}-bit"), || {
            black_box(exact_nth_root(&(&a * &b), 3));
            true
        });
    }
}

// Factorization algorithms

fn bench_pollard_brent(h: &Harness) {
    h.section("Pollard-Brent");

    let (_, _, n_small) = semiprime_bits(20, 0);
    let (_, _, n_med) = semiprime_bits(47, 0);
    let (_, _, n_large) = semiprime_bits(63, 0);
    let square = BigUint::from(1_000_003u64).pow(2);
    let prime = BigUint::from(1_000_003u64);

    let cfg = |budget| pollard_brent::Config {
        max_iterations: budget,
        deterministic: false,
        ..pollard_brent::Config::default()
    };

    h.bench("brent small 20-bit n", || {
        pollard_brent::factor_with_config(&n_small, &cfg(100_000), &AtomicBool::new(false))
            .is_some()
    });
    h.bench("brent medium 47-bit n", || {
        pollard_brent::factor_with_config(&n_med, &cfg(500_000), &AtomicBool::new(false)).is_some()
    });
    h.bench("brent large 63-bit n", || {
        pollard_brent::factor_with_config(&n_large, &cfg(1_000_000), &AtomicBool::new(false))
            .is_some()
    });
    h.bench("brent repeated factor", || {
        pollard_brent::factor_with_config(&square, &cfg(100_000), &AtomicBool::new(false)).is_some()
    });
    h.bench("brent prime input (fail)", || {
        pollard_brent::factor_with_config(&prime, &cfg(100_000), &AtomicBool::new(false)).is_some()
    });
    h.bench("brent tiny budget (fail)", || {
        pollard_brent::factor_with_config(&n_large, &cfg(32), &AtomicBool::new(false)).is_some()
    });
}

fn bench_pollard_pm1(h: &Harness) {
    h.section("Pollard p-1");

    let stage1_n = BigUint::from(611u64);
    let stage2_n = BigUint::from(3127u64);
    // 1_050_589 = 1019 * 1031; 1019 - 1 = 2 * 509, so stage 2 with b1=100, b2=1000 catches 509.
    let stage2_big = BigUint::from(1_050_589u64);
    let prime = BigUint::from(1_000_003u64);

    h.bench("p-1 stage1 611 b1=20", || {
        pollard_pm1::factor(
            &stage1_n,
            &pollard_pm1::Config { bound: 20, base: 2 },
            &AtomicBool::new(false),
        )
        .is_some()
    });
    h.bench("p-1 stage2 3127 b1=10 b2=50", || {
        pollard_pm1::factor_with_stage2(
            &stage2_n,
            &pollard_pm1::Config { bound: 10, base: 2 },
            50,
            &AtomicBool::new(false),
        )
        .is_some()
    });
    h.bench("p-1 stage2 1050589 b1=100 b2=1000", || {
        pollard_pm1::factor_with_stage2(
            &stage2_big,
            &pollard_pm1::Config {
                bound: 100,
                base: 2,
            },
            1_000,
            &AtomicBool::new(false),
        )
        .is_some()
    });
    for bound in [10_000u64, 100_000, 1_000_000] {
        h.bench(&format!("p-1 stage2 fail b2={bound}"), || {
            pollard_pm1::factor_with_stage2(
                &prime,
                &pollard_pm1::Config {
                    bound: 100,
                    base: 2,
                },
                bound,
                &AtomicBool::new(false),
            )
            .is_some()
        });
    }
}

fn bench_fermat(h: &Harness) {
    h.section("Fermat");

    let close = BigUint::from(1_000_003u64) * BigUint::from(1_000_033u64);
    let moderate = BigUint::from(1_000_003u64) * BigUint::from(1_010_033u64);
    let distant = BigUint::from(3u64) * BigUint::from(1_000_003u64);
    let square = BigUint::from(1_000_003u64).pow(2);

    h.bench("fermat close factors", || {
        fermat::factor(&close, 100_000, &AtomicBool::new(false)).is_some()
    });
    h.bench("fermat moderate separation", || {
        fermat::factor(&moderate, 100_000, &AtomicBool::new(false)).is_some()
    });
    h.bench("fermat distant (bounded fail)", || {
        fermat::factor(&distant, 100, &AtomicBool::new(false)).is_some()
    });
    h.bench("fermat perfect square", || {
        fermat::factor(&square, 10, &AtomicBool::new(false)).is_some()
    });
}

fn bench_ecm(h: &Harness) {
    h.section("ECM");

    let n20 = BigUint::from(611u64);
    let n21 = BigUint::from(2533u64);
    let (_, _, n40) = semiprime_bits(40, 0);

    h.bench("ecm stage1 611 b1=20 c=5", || {
        ecm::ecm_stage1(&n20, 20, 5, &AtomicBool::new(false)).is_some()
    });
    h.bench("ecm stage1 40-bit b1=20 c=10", || {
        ecm::ecm_stage1(&n40, 20, 10, &AtomicBool::new(false)).is_some()
    });
    h.bench("ecm stage1 40-bit b1=100 c=10", || {
        ecm::ecm_stage1(&n40, 100, 10, &AtomicBool::new(false)).is_some()
    });
    h.bench("ecm stage2 2533 b1=2 b2=50 c=10", || {
        ecm::ecm_stage2(&n21, 2, 50, 10, &AtomicBool::new(false)).is_some()
    });
    h.bench("ecm stage2 b1=20 b2=200 c=10", || {
        ecm::ecm_stage2(&n21, 20, 200, 10, &AtomicBool::new(false)).is_some()
    });
    h.bench("ecm prime input (fail)", || {
        ecm::ecm_stage1(
            &BigUint::from(1_000_003u64),
            100,
            5,
            &AtomicBool::new(false),
        )
        .is_some()
    });
    h.bench("ecm stage2 fail b2=2000 c=10", || {
        ecm::ecm_stage2(
            &BigUint::from(1_000_003u64),
            20,
            2_000,
            10,
            &AtomicBool::new(false),
        )
        .is_some()
    });
}

fn bench_complete_factorization(h: &Harness) {
    h.section("Complete factorization");

    let (_, _, n40) = semiprime_bits(40, 0);
    let (_, _, n60) = semiprime_bits(60, 0);
    let p2 = BigUint::from(101u32);
    let repeated = &p2 * &p2;
    let prime = BigUint::from(1_000_003u64);

    let mut solver = Solver::new(SolverConfig {
        parallel: false,
        ..SolverConfig::default()
    });

    let mut run = |n: &BigUint| {
        let start = Instant::now();
        let cancel = AtomicBool::new(false);
        solver.factor_completely(n, &start, &cancel).is_some()
    };

    h.bench("factor_completely 40-bit", || run(&n40));
    h.bench("factor_completely 60-bit", || run(&n60));
    h.bench("factor_completely repeated", || run(&repeated));
    h.bench("factor_completely prime", || run(&prime));
    h.bench("factor_completely 0 (fail)", || run(&BigUint::zero()));
}

// RSA attacks

fn bench_rsa_attacks(h: &Harness) {
    h.section("RSA attacks");

    let p = BigUint::from(1009u64);
    let q = BigUint::from(1013u64);
    let n = &p * &q;
    let e_wiener = BigUint::from(816_077u32);
    let d_far = BigUint::from(1_000_003u64);
    let phi = &(p.clone() - BigUint::one()) * &(q.clone() - BigUint::one());
    let e_far = inv_mod(&d_far, &phi);

    h.bench("wiener vulnerable", || {
        wiener::factor(&n, &e_wiener).is_some()
    });
    h.bench("wiener non-vulnerable", || {
        wiener::factor(&n, &e_far).is_some()
    });

    // Håstad: e=3, three moduli, m=42.
    let m_h = BigUint::from(42u32);
    let e3 = 3u32;
    let n1 = BigUint::from(10_403u32);
    let n2 = BigUint::from(11_663u32);
    let n3 = BigUint::from(16_637u32);
    let c1 = m_h.modpow(&BigUint::from(e3), &n1);
    let c2 = m_h.modpow(&BigUint::from(e3), &n2);
    let c3 = m_h.modpow(&BigUint::from(e3), &n3);
    let hs_cts = [c1.clone(), c2.clone(), c3.clone()];
    let hs_mods = [n1.clone(), n2.clone(), n3.clone()];
    h.bench("hastad e=3 valid", || {
        hastad::recover(&hs_cts, &hs_mods, e3).is_some()
    });
    h.bench("hastad e=3 negative", || {
        hastad::recover(&[BigUint::from(1u32)], std::slice::from_ref(&n1), e3).is_some()
    });

    // Common modulus: e1=3, e2=5, m=17.
    let m_cm = BigUint::from(17u32);
    let cm_c1 = m_cm.modpow(&BigUint::from(3u32), &n);
    let cm_c2 = m_cm.modpow(&BigUint::from(5u32), &n);
    h.bench("common modulus valid", || {
        common_modulus::recover(
            &n,
            &BigUint::from(3u32),
            &cm_c1,
            &BigUint::from(5u32),
            &cm_c2,
        )
        .is_some()
    });
    h.bench("common modulus negative", || {
        common_modulus::recover(
            &n,
            &BigUint::from(3u32),
            &cm_c1,
            &BigUint::from(9u32),
            &cm_c2,
        )
        .is_some()
    });

    // Franklin-Reiter: m=42, d=7, e=3.
    let m_fr = BigUint::from(42u32);
    let offset = BigUint::from(7u32);
    let fr_c1 = m_fr.modpow(&BigUint::from(3u32), &n);
    let fr_c2 = (&m_fr + &offset).modpow(&BigUint::from(3u32), &n);
    h.bench("franklin-reiter valid", || {
        franklin_reiter::franklin_reiter_e3(&n, &BigUint::from(3u32), &fr_c1, &fr_c2, &offset)
            .is_some()
    });
    h.bench("franklin-reiter negative", || {
        franklin_reiter::franklin_reiter_e3(
            &n,
            &BigUint::from(3u32),
            &fr_c1,
            &BigUint::from(2u32),
            &offset,
        )
        .is_some()
    });

    // Low exponent: m=10, e=3.
    let le_c = BigUint::from(10u32).modpow(&BigUint::from(3u32), &n);
    h.bench("low exponent valid", || {
        low_exponent::recover(&n, &BigUint::from(3u32), &le_c).is_some()
    });
    h.bench("low exponent negative", || {
        low_exponent::recover(&BigUint::from(10u32), &BigUint::from(3u32), &le_c).is_some()
    });

    // Shared factor batch GCD.
    let shared = vec![
        BigUint::from(101u32) * BigUint::from(103u32),
        BigUint::from(101u32) * BigUint::from(107u32),
        BigUint::from(109u32) * BigUint::from(113u32),
    ];
    h.bench("shared factor batch gcd", || {
        !common_factor::find_shared_factor_components(&shared).is_empty()
    });
}

// Solver pipeline

fn bench_solver(h: &Harness) {
    h.section("Solver pipeline");

    let (_, _, n40) = semiprime_bits(40, 0);
    let (_, _, n55) = semiprime_bits(55, 0);
    let mut solver_seq = Solver::new(SolverConfig {
        parallel: false,
        ..SolverConfig::default()
    });
    let mut solver_par = Solver::new(SolverConfig {
        parallel: true,
        ..SolverConfig::default()
    });

    h.bench("solver factor sequential 40-bit", || {
        solver_seq.factor(&n40).is_some()
    });
    h.bench("solver factor parallel 40-bit", || {
        solver_par.factor(&n40).is_some()
    });
    h.bench("solver factor sequential 55-bit", || {
        solver_seq.factor(&n55).is_some()
    });
    h.bench("solver factor parallel 55-bit", || {
        solver_par.factor(&n55).is_some()
    });

    for threads in [1usize, 2, 4, 8] {
        let mut solver = Solver::new(SolverConfig {
            parallel: true,
            threads,
            ..SolverConfig::default()
        });
        h.bench(&format!("solver parallel {threads} threads 55-bit"), || {
            solver.factor(&n55).is_some()
        });
    }

    // Single-problem decrypt (RSA with factorable modulus).
    let n = BigUint::from(10_403u32);
    let e = BigUint::from(7u32);
    let c = BigUint::from(42u32).modpow(&e, &n);
    let pair = CipherPair {
        n: n.clone(),
        e: e.clone(),
        c,
        e_provided: true,
        c_provided: true,
    };
    h.bench("solver single decrypt", || {
        solver_seq
            .solve(&RsaProblem::Single(pair.clone()))
            .is_some()
    });

    // Multi-problem Håstad.
    let m_h = BigUint::from(42u32);
    let e3 = 3u32;
    let mk_pair = |n: BigUint, c: BigUint| CipherPair {
        n,
        e: BigUint::from(e3),
        c,
        e_provided: true,
        c_provided: true,
    };
    let n1 = BigUint::from(10_403u32);
    let n2 = BigUint::from(11_663u32);
    let n3 = BigUint::from(16_637u32);
    let pairs = vec![
        mk_pair(n1.clone(), m_h.modpow(&BigUint::from(e3), &n1)),
        mk_pair(n2.clone(), m_h.modpow(&BigUint::from(e3), &n2)),
        mk_pair(n3.clone(), m_h.modpow(&BigUint::from(e3), &n3)),
    ];
    h.bench("solver multi hastad", || {
        solver_seq
            .solve(&RsaProblem::Multi(pairs.clone()))
            .is_some()
    });

    h.bench("solver complete failure", || {
        let mut s = Solver::new(SolverConfig {
            parallel: false,
            attacks: Vec::new(),
            ..SolverConfig::default()
        });
        s.factor(&n55).is_some()
    });

    let mut trial = Solver::new(SolverConfig {
        parallel: false,
        attacks: vec![Attack::TrialDivision],
        ..SolverConfig::default()
    });
    h.bench("solver trial-division only 40-bit", || {
        trial.factor(&n40).is_some()
    });
    let mut square_check = Solver::new(SolverConfig {
        parallel: false,
        attacks: vec![Attack::PerfectSquare],
        ..SolverConfig::default()
    });
    h.bench("solver perfect-square only 40-bit", || {
        square_check.factor(&n40).is_some()
    });
}

fn main() {
    let filter = env::args().nth(1);
    let h = Harness { filter };

    println!(
        "PHI benchmark | version={} | target={}-{} | warmup={} | samples={}",
        env!("CARGO_PKG_VERSION"),
        env::consts::OS,
        env::consts::ARCH,
        WARMUP,
        SAMPLES
    );
    println!("Record `rustc -Vv` separately with each benchmark run.");

    bench_arithmetic(&h);
    bench_pollard_brent(&h);
    bench_pollard_pm1(&h);
    bench_fermat(&h);
    bench_ecm(&h);
    bench_complete_factorization(&h);
    bench_rsa_attacks(&h);
    bench_solver(&h);
}
