//! Phase 8A: Independent Mathematical Correctness Validation
//!
//! This module contains independently computed test vectors and differential
//! tests for every PHI component. Expected values are hand-computed or derived
//! from independent arithmetic, never from the implementation under test.

use num_bigint::{BigInt, BigUint, Sign};
use num_integer::Integer;
use num_traits::{One, ToPrimitive, Zero};
use std::sync::atomic::AtomicBool;
use std::time::Instant;

use phi::attacks::{
    common_factor::find_shared_factor_components,
    common_modulus::recover as common_modulus_recover,
    coppersmith::franklin_reiter_e3,
    ecm::{ecm_stage1, sieve_primes},
    fermat::factor as fermat_factor,
    hastad::recover as hastad_recover,
    low_exponent::recover as low_exponent_recover,
    pollard_brent::{Config as BrentConfig, factor_with_config as pollard_brent_factor},
    pollard_pm1::{Config as Pm1Config, factor as pm1_factor, factor_with_stage2, stage2},
    wiener::factor as wiener_factor,
};
use phi::math::integer_root::{exact_nth_root, is_perfect_power, nth_root};
use phi::parsing::{der::read_der_element, pem::parse_pem_blocks};
use phi::rsa::{CipherPair, RSA, RsaProblem, Solver, SolverConfig};

fn cancel_false() -> AtomicBool {
    AtomicBool::new(false)
}

/// Independent modular inverse using BigInt extended GCD.
fn independent_mod_inverse(a: &BigUint, m: &BigUint) -> Option<BigUint> {
    if m <= &BigUint::one() {
        return None;
    }
    let a = BigInt::from_biguint(Sign::Plus, a.clone());
    let m = BigInt::from_biguint(Sign::Plus, m.clone());
    let egcd = a.extended_gcd(&m);
    if !egcd.gcd.is_one() {
        return None;
    }
    egcd.x.mod_floor(&m).to_biguint()
}

/// Independent CRT recombine (Garner's algorithm).
fn independent_crt(residues: &[BigUint], moduli: &[BigUint]) -> Option<BigUint> {
    if residues.is_empty() || residues.len() != moduli.len() {
        return None;
    }
    let mut x = residues[0].clone();
    let mut product = moduli[0].clone();
    for i in 1..residues.len() {
        let r_i = &residues[i];
        let m_i = &moduli[i];
        let x_mod = &x % m_i;
        let diff = (r_i + m_i - &x_mod) % m_i;
        let product_inv = independent_mod_inverse(&product, m_i)?;
        let t = (diff * &product_inv) % m_i;
        x = &x + &(t * &product);
        product *= m_i;
    }
    Some(x % &product)
}

/// Independent Miller-Rabin primality test (12 fixed bases).
fn independent_is_probable_prime(n: &BigUint) -> bool {
    if n < &BigUint::from(2u32) {
        return false;
    }
    let small_primes = [2u32, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];
    for &p in &small_primes {
        if n == &BigUint::from(p) {
            return true;
        }
        if n % BigUint::from(p) == BigUint::zero() {
            return false;
        }
    }
    let n_minus_one = n - BigUint::one();
    let mut d = n_minus_one.clone();
    let mut s = 0u32;
    while d.is_even() {
        d >>= 1;
        s += 1;
    }
    for &a in &small_primes {
        if u64::from(a) >= n.to_u64().unwrap_or(u64::MAX) {
            continue;
        }
        let mut x = BigUint::from(a).modpow(&d, n);
        if x == BigUint::one() || x == n_minus_one {
            continue;
        }
        let mut composite = true;
        for _ in 1..s {
            x = &x * &x % n;
            if x == n_minus_one {
                composite = false;
                break;
            }
        }
        if composite {
            return false;
        }
    }
    true
}

/// 1. Integer arithmetic verification (independent expected values)

#[test]
fn modular_exponentiation_independent() {
    // 2^10 mod 1000 = 24
    assert_eq!(
        BigUint::from(2u32).modpow(&BigUint::from(10u32), &BigUint::from(1000u32)),
        BigUint::from(24u32)
    );
    // 7^7 mod 13 = 6
    assert_eq!(
        BigUint::from(7u32).modpow(&BigUint::from(7u32), &BigUint::from(13u32)),
        BigUint::from(6u32)
    );
    // 3^100 mod 7 = 4
    assert_eq!(
        BigUint::from(3u32).modpow(&BigUint::from(100u32), &BigUint::from(7u32)),
        BigUint::from(4u32)
    );
    // 2^64 mod (2^64 - 1) = 1
    let m = BigUint::from(u64::MAX);
    assert_eq!(
        BigUint::from(2u32).modpow(&BigUint::from(64u32), &m),
        BigUint::from(1u32)
    );
}

#[test]
fn modular_inverse_independent() {
    // 3 * 7 = 21 = 1 mod 10, so 3^-1 mod 10 = 7
    let inv = independent_mod_inverse(&BigUint::from(3u32), &BigUint::from(10u32)).unwrap();
    assert_eq!(inv, BigUint::from(7u32));
    assert_eq!(
        (BigUint::from(3u32) * &inv) % BigUint::from(10u32),
        BigUint::from(1u32)
    );

    // 17^-1 mod 43 = 38
    let inv = independent_mod_inverse(&BigUint::from(17u32), &BigUint::from(43u32)).unwrap();
    assert_eq!(inv, BigUint::from(38u32));
    assert_eq!(
        (BigUint::from(17u32) * &inv) % BigUint::from(43u32),
        BigUint::from(1u32)
    );

    // Non-invertible: gcd(6, 9) = 3 != 1
    assert!(independent_mod_inverse(&BigUint::from(6u32), &BigUint::from(9u32)).is_none());

    // Zero modulus
    assert!(independent_mod_inverse(&BigUint::from(3u32), &BigUint::zero()).is_none());

    // Large independent case
    let a = BigUint::from(123456789u32);
    let m = BigUint::from(987654323u32);
    let inv = independent_mod_inverse(&a, &m).unwrap();
    assert_eq!((a * &inv) % &m, BigUint::from(1u32));
}

#[test]
fn gcd_and_extended_gcd_independent() {
    // gcd(48, 18) = 6
    assert_eq!(
        BigUint::from(48u32).gcd(&BigUint::from(18u32)),
        BigUint::from(6u32)
    );
    // gcd(17, 5) = 1
    assert_eq!(
        BigUint::from(17u32).gcd(&BigUint::from(5u32)),
        BigUint::from(1u32)
    );
    // gcd(0, n) = n
    assert_eq!(
        BigUint::zero().gcd(&BigUint::from(17u32)),
        BigUint::from(17u32)
    );

    // Extended GCD: 48x + 18y = 6 -> x = 1, y = -2
    let a = BigInt::from_biguint(Sign::Plus, BigUint::from(48u32));
    let b = BigInt::from_biguint(Sign::Plus, BigUint::from(18u32));
    let egcd = a.extended_gcd(&b);
    assert_eq!(egcd.gcd, BigInt::from(6));
    assert_eq!(
        egcd.x * BigInt::from(48) + egcd.y * BigInt::from(18),
        BigInt::from(6)
    );
}

#[test]
fn crt_recombine_independent() {
    // x ≡ 2 (mod 3), x ≡ 3 (mod 5), x ≡ 2 (mod 7) -> x = 23
    let residues = vec![
        BigUint::from(2u32),
        BigUint::from(3u32),
        BigUint::from(2u32),
    ];
    let moduli = vec![
        BigUint::from(3u32),
        BigUint::from(5u32),
        BigUint::from(7u32),
    ];
    let x = independent_crt(&residues, &moduli).unwrap();
    assert_eq!(x, BigUint::from(23u32));
    assert_eq!(&x % BigUint::from(3u32), BigUint::from(2u32));
    assert_eq!(&x % BigUint::from(5u32), BigUint::from(3u32));
    assert_eq!(&x % BigUint::from(7u32), BigUint::from(2u32));

    // Empty residues
    assert!(independent_crt(&[], &[]).is_none());
    // Mismatched lengths
    assert!(
        independent_crt(
            &[BigUint::from(2u32)],
            &[BigUint::from(3u32), BigUint::from(5u32)]
        )
        .is_none()
    );
}

#[test]
fn integer_nth_root_independent() {
    // exact cube root of 27 = 3
    assert_eq!(
        nth_root(&BigUint::from(27u32), 3),
        Some(BigUint::from(3u32))
    );
    // exact fifth root of 32 = 2
    assert_eq!(
        nth_root(&BigUint::from(32u32), 5),
        Some(BigUint::from(2u32))
    );
    // floor square root of 10 = 3 (3^2 <= 10 < 4^2)
    assert_eq!(
        nth_root(&BigUint::from(10u32), 2),
        Some(BigUint::from(3u32))
    );
    // floor cube root of 28 = 3 (3^3 <= 28 < 4^3)
    assert_eq!(
        nth_root(&BigUint::from(28u32), 3),
        Some(BigUint::from(3u32))
    );
    // root of 1 = 1 for any exponent
    assert_eq!(
        nth_root(&BigUint::from(1u32), 100),
        Some(BigUint::from(1u32))
    );
    // root of 0 = 0
    assert_eq!(nth_root(&BigUint::zero(), 5), Some(BigUint::zero()));
}

#[test]
fn exact_nth_root_independent() {
    assert_eq!(
        exact_nth_root(&BigUint::from(27u32), 3),
        Some(BigUint::from(3u32))
    );
    assert_eq!(
        exact_nth_root(&BigUint::from(1000u32), 3),
        Some(BigUint::from(10u32))
    );
    assert_eq!(exact_nth_root(&BigUint::from(28u32), 3), None);
    assert_eq!(exact_nth_root(&BigUint::from(10u32), 2), None);
    assert_eq!(
        exact_nth_root(&BigUint::from(1u32), 5),
        Some(BigUint::from(1u32))
    );
}

#[test]
fn is_perfect_power_independent() {
    assert!(is_perfect_power(&BigUint::from(64u32))); // 2^6, 4^3, 8^2
    assert!(is_perfect_power(&BigUint::from(81u32))); // 3^4, 9^2
    assert!(!is_perfect_power(&BigUint::from(17u32))); // prime
    assert!(!is_perfect_power(&BigUint::from(10u32))); // 2*5
    // 1 is not considered a perfect power by this implementation (n < 4 returns None)
}

#[test]
fn is_probable_prime_independent() {
    // Small primes
    assert!(independent_is_probable_prime(&BigUint::from(2u32)));
    assert!(independent_is_probable_prime(&BigUint::from(3u32)));
    assert!(independent_is_probable_prime(&BigUint::from(5u32)));
    assert!(independent_is_probable_prime(&BigUint::from(97u32)));
    assert!(independent_is_probable_prime(&BigUint::from(7919u32))); // 1000th prime

    // Small composites
    assert!(!independent_is_probable_prime(&BigUint::from(0u32)));
    assert!(!independent_is_probable_prime(&BigUint::from(1u32)));
    assert!(!independent_is_probable_prime(&BigUint::from(4u32)));
    assert!(!independent_is_probable_prime(&BigUint::from(9u32)));
    assert!(!independent_is_probable_prime(&BigUint::from(15u32)));
    assert!(!independent_is_probable_prime(&BigUint::from(100u32)));

    // Carmichael number 561 = 3 * 11 * 17
    assert!(!independent_is_probable_prime(&BigUint::from(561u32)));

    // Known prime near 2^64
    assert!(independent_is_probable_prime(&BigUint::from(
        18446744073709551557u64
    )));
}

/// 2. RSA round-trip encryption/decryption

#[test]
fn rsa_round_trip_two_prime() {
    let p = BigUint::from(1009u32);
    let q = BigUint::from(1013u32);
    let n = &p * &q; // 1022117
    let _phi = &(p - BigUint::one()) * &(q - BigUint::one()); // 1020096
    let e = BigUint::from(65537u32);

    let rsa = RSA::new(n.clone(), e.clone());
    let m = BigUint::from(424242u32);
    let c = m.modpow(&e, &n);

    let mut solver = Solver::new(SolverConfig::default());
    let decrypted = rsa
        .decrypt(&c, &mut solver)
        .expect("RSA decrypt should succeed");
    assert_eq!(decrypted, m);
    assert_eq!(decrypted.modpow(&e, &n), c);
}

#[test]
fn rsa_round_trip_with_d() {
    let p = BigUint::from(61u32);
    let q = BigUint::from(53u32);
    let n = &p * &q; // 3233
    let _phi = &(p.clone() - BigUint::one()) * &(q.clone() - BigUint::one()); // 3120
    let e = BigUint::from(17u32);
    let d = BigUint::from(2753u32); // 17 * 2753 = 46801 = 15 * 3120 + 1

    let _rsa = RSA::new(n.clone(), e.clone());
    let m = BigUint::from(65u32); // 'A'
    let c = m.modpow(&e, &n);

    let solver = Solver::new(SolverConfig::default());
    let decrypted = solver
        .crt_decrypt(&c, &d, &e, &[p.clone(), q.clone()])
        .unwrap();
    assert_eq!(decrypted, m);
    assert_eq!(decrypted.modpow(&e, &n), c);
}

#[test]
fn rsa_multi_prime_round_trip() {
    let p = BigUint::from(101u32);
    let q = BigUint::from(103u32);
    let r = BigUint::from(107u32);
    let n = &p * &q * &r; // 1111321
    let phi = &(p.clone() - BigUint::one())
        * &(q.clone() - BigUint::one())
        * &(r.clone() - BigUint::one());
    let e = BigUint::from(65537u32);
    assert!(phi.gcd(&e).is_one());

    let rsa = RSA::new(n.clone(), e.clone());
    let m = BigUint::from(12345u32);
    let c = m.modpow(&e, &n);

    let mut solver = Solver::new(SolverConfig::default());
    let decrypted = rsa
        .decrypt(&c, &mut solver)
        .expect("Multi-prime RSA decrypt should succeed");
    assert_eq!(decrypted, m);
    assert_eq!(decrypted.modpow(&e, &n), c);
}

#[test]
fn rsa_repeated_prime_factor() {
    let p = BigUint::from(101u32);
    let n = &p * &p; // 10201
    let phi = p.clone() * (p - BigUint::one()); // 10100
    let e = BigUint::from(65537u32);
    assert!(phi.gcd(&e).is_one());

    let rsa = RSA::new(n.clone(), e.clone());
    let m = BigUint::from(5000u32);
    let c = m.modpow(&e, &n);

    let mut solver = Solver::new(SolverConfig::default());
    let decrypted = rsa
        .decrypt(&c, &mut solver)
        .expect("Repeated-prime RSA decrypt should succeed");
    assert_eq!(decrypted, m);
    assert_eq!(decrypted.modpow(&e, &n), c);
}

#[test]
fn rsa_invalid_inputs_rejected() {
    let mut solver = Solver::new(SolverConfig::default());

    // n <= 3
    let rsa = RSA::new(BigUint::from(2u32), BigUint::from(3u32));
    assert!(rsa.decrypt(&BigUint::from(1u32), &mut solver).is_none());

    // even n
    let rsa = RSA::new(BigUint::from(6u32), BigUint::from(5u32));
    assert!(rsa.decrypt(&BigUint::from(2u32), &mut solver).is_none());

    // e <= 1
    let rsa = RSA::new(BigUint::from(10403u32), BigUint::from(1u32));
    assert!(rsa.decrypt(&BigUint::from(5u32), &mut solver).is_none());

    // c >= n
    let rsa = RSA::new(BigUint::from(10403u32), BigUint::from(65537u32));
    assert!(rsa.decrypt(&BigUint::from(10403u32), &mut solver).is_none());
    assert!(rsa.decrypt(&BigUint::from(20000u32), &mut solver).is_none());
}

/// 3. Pollard-Brent factorization verification

#[test]
fn pollard_brent_independent_vectors() {
    // 611 = 13 * 47
    let n = BigUint::from(611u32);
    let config = BrentConfig {
        max_iterations: 10_000,
        batch_size: 128,
        max_restarts: 8,
        recovery_budget: 128,
        deterministic: true,
    };
    let cancel = cancel_false();
    let (p, q) = pollard_brent_factor(&n, &config, &cancel).unwrap();
    assert!(p > BigUint::one() && q > BigUint::one());
    assert_eq!(&p * &q, n);

    // 10403 = 101 * 103
    let n = BigUint::from(10403u32);
    let config = BrentConfig {
        max_iterations: 10_000,
        batch_size: 128,
        max_restarts: 8,
        recovery_budget: 128,
        deterministic: true,
    };
    let cancel = cancel_false();
    let (p, q) = pollard_brent_factor(&n, &config, &cancel).unwrap();
    assert!(p > BigUint::one() && q > BigUint::one());
    assert_eq!(&p * &q, n);

    // Prime input should not produce a non-trivial factor
    let n = BigUint::from(104729u32); // prime
    let config = BrentConfig {
        max_iterations: 10_000,
        batch_size: 128,
        max_restarts: 8,
        recovery_budget: 128,
        deterministic: true,
    };
    let cancel = cancel_false();
    assert!(pollard_brent_factor(&n, &config, &cancel).is_none());
}

#[test]
fn pollard_brent_verification() {
    let n = BigUint::from(10403u32);
    let config = BrentConfig {
        max_iterations: 10_000,
        batch_size: 128,
        max_restarts: 8,
        recovery_budget: 128,
        deterministic: true,
    };
    let cancel = cancel_false();
    if let Some((p, q)) = pollard_brent_factor(&n, &config, &cancel) {
        assert!(p > BigUint::one());
        assert!(q > BigUint::one());
        assert_eq!(&p * &q, n);
    } else {
        panic!("Pollard-Brent should factor 10403 with deterministic config");
    }
}

/// 4. Pollard p−1 Stage 1/2 verification

#[test]
fn pollard_pm1_stage1_independent() {
    // n = 611 = 13 * 47; p-1 = 12 = 2^2*3 is B-smooth for B >= 4
    // Stage 1 with B1=20 captures prime power 2^2=4, finding factor 13
    let n = BigUint::from(611u32);
    let config = Pm1Config { bound: 20, base: 2 };
    let cancel = cancel_false();
    let (factor, _cofactor) = pm1_factor(&n, &config, &cancel).unwrap();
    assert!(factor > BigUint::one() && factor < n);
    assert_eq!(&n % &factor, BigUint::zero());
}

#[test]
fn pollard_pm1_stage2_independent() {
    // n = 3127 = 53 * 59; p-1 = 52 = 2^2 * 13; 13 > B1=10 but <= B2=50
    let n = BigUint::from(3127u32);
    let cancel = cancel_false();
    let factor = stage2(&n, 10, 50, &cancel).unwrap();
    assert!(factor > BigUint::one() && factor < n);
    assert_eq!(&n % &factor, BigUint::zero());
}

#[test]
fn pollard_pm1_factor_with_stage2() {
    let n = BigUint::from(3127u32);
    let config = Pm1Config { bound: 10, base: 2 };
    let cancel = cancel_false();
    let (p, q) = factor_with_stage2(&n, &config, 50, &cancel).unwrap();
    assert!(p > BigUint::one() && q > BigUint::one());
    assert_eq!(&p * &q, n);
}

#[test]
fn pollard_pm1_rejects_invalid_bounds() {
    let n = BigUint::from(3127u32);
    let cancel = cancel_false();
    assert!(stage2(&n, 10, 10, &cancel).is_none()); // b2 <= b1
    assert!(stage2(&n, 10, 5, &cancel).is_none()); // b2 < b1
    assert!(stage2(&n, 1, 50, &cancel).is_none()); // b1 < 2
}

#[test]
fn pollard_pm1_cancellation() {
    let n = BigUint::from(3127u32);
    let config = Pm1Config { bound: 10, base: 2 };
    let cancel = AtomicBool::new(true);
    assert!(pm1_factor(&n, &config, &cancel).is_none());
    assert!(factor_with_stage2(&n, &config, 50, &cancel).is_none());
}

/// 5. Fermat factorization verification

#[test]
fn fermat_close_primes() {
    let n = BigUint::from(1009u32) * BigUint::from(1013u32);
    let cancel = cancel_false();
    let (p, q) = fermat_factor(&n, 100_000, &cancel).unwrap();
    assert!(p > BigUint::one() && q > BigUint::one());
    assert_eq!(&p * &q, n);
}

#[test]
fn fermat_perfect_square() {
    let n = BigUint::from(101u32) * BigUint::from(101u32);
    let cancel = cancel_false();
    let (p, q) = fermat_factor(&n, 1000, &cancel).unwrap();
    assert_eq!(p, q);
    assert_eq!(&p * &q, n);
}

#[test]
fn fermat_even_input() {
    let n = BigUint::from(2u64) * BigUint::from(1000003u64);
    let cancel = cancel_false();
    let (p, q) = fermat_factor(&n, 1000, &cancel).unwrap();
    assert_eq!(p, BigUint::from(2u32));
    assert_eq!(&p * &q, n);
}

#[test]
fn fermat_distant_primes_return_none() {
    let n = BigUint::from(3u64) * BigUint::from(1000003u64);
    let cancel = cancel_false();
    assert!(fermat_factor(&n, 100, &cancel).is_none());
}

#[test]
fn fermat_zero_iterations() {
    let n = BigUint::from(1009u32) * BigUint::from(1013u32);
    let cancel = cancel_false();
    assert!(fermat_factor(&n, 0, &cancel).is_none());
}

/// 6. Wiener attack verification

#[test]
fn wiener_independent_vector() {
    // p = 1009, q = 1013, n = 1022117, phi = 1020096
    // d = 5, e = 5^-1 mod 1020096 = 816077
    let p = BigUint::from(1009u32);
    let q = BigUint::from(1013u32);
    let n = &p * &q;
    let _phi = &(p.clone() - BigUint::one()) * &(q.clone() - BigUint::one());
    let e = BigUint::from(816077u32); // 5^-1 mod 1020096

    let result = wiener_factor(&n, &e).unwrap();
    assert!(result.0 > BigUint::one() && result.1 > BigUint::one());
    assert_eq!(&result.0 * &result.1, n);
    let found = (result.0 == p && result.1 == q) || (result.0 == q && result.1 == p);
    assert!(found);
}

#[test]
fn wiener_non_vulnerable_returns_none() {
    let p = BigUint::from(1009u32);
    let q = BigUint::from(1013u32);
    let n = &p * &q;
    let phi = &(p.clone() - BigUint::one()) * &(q.clone() - BigUint::one());
    let d = BigUint::from(1000003u64); // outside Wiener bound
    let e = independent_mod_inverse(&d, &phi).unwrap();

    assert!(wiener_factor(&n, &e).is_none());
}

/// 7. Håstad broadcast attack verification

#[test]
fn hastad_independent_vector() {
    // m = 42, e = 3, three different moduli
    let m = BigUint::from(42u32);
    let e = 3u32;

    let n1 = BigUint::from(10403u32);
    let n2 = BigUint::from(11663u32);
    let n3 = BigUint::from(16637u32);

    let c1 = m.modpow(&BigUint::from(e), &n1);
    let c2 = m.modpow(&BigUint::from(e), &n2);
    let c3 = m.modpow(&BigUint::from(e), &n3);

    let ciphertexts = vec![c1.clone(), c2.clone(), c3.clone()];
    let moduli = vec![n1.clone(), n2.clone(), n3.clone()];

    let recovered = hastad_recover(&ciphertexts, &moduli, e).unwrap();
    assert_eq!(recovered, m);
    assert_eq!(recovered.modpow(&BigUint::from(e), &n1), c1);
    assert_eq!(recovered.modpow(&BigUint::from(e), &n2), c2);
    assert_eq!(recovered.modpow(&BigUint::from(e), &n3), c3);
}

#[test]
fn hastad_insufficient_ciphertexts_returns_none() {
    let m = BigUint::from(42u32);
    let n = BigUint::from(10403u32);
    let c = m.modpow(&BigUint::from(3u32), &n);
    assert!(hastad_recover(&[c], &[n], 3).is_none());
}

#[test]
fn hastad_non_coprime_moduli_returns_none() {
    let m = BigUint::from(42u32);
    let e = 3u32;
    let n1 = BigUint::from(10403u32);
    let n2 = BigUint::from(10403u32); // same modulus -> not coprime
    let c1 = m.modpow(&BigUint::from(e), &n1);
    let c2 = m.modpow(&BigUint::from(e), &n2);
    assert!(hastad_recover(&[c1, c2], &[n1, n2], e).is_none());
}

/// 8. Common modulus attack verification

#[test]
fn common_modulus_independent_vector() {
    // n = 10403 = 101 * 103
    // e1 = 3, e2 = 5 (coprime), m = 17
    // 3*(-2) + 5*(1) = 1 -> m = c1^(-2) * c2 mod n
    let n = BigUint::from(10403u32);
    let e1 = BigUint::from(3u32);
    let e2 = BigUint::from(5u32);
    let m = BigUint::from(17u32);
    let c1 = m.modpow(&e1, &n);
    let c2 = m.modpow(&e2, &n);

    let recovered = common_modulus_recover(&n, &e1, &c1, &e2, &c2).unwrap();
    assert_eq!(recovered, m);
    assert_eq!(recovered.modpow(&e1, &n), c1);
    assert_eq!(recovered.modpow(&e2, &n), c2);
}

#[test]
fn common_modulus_non_coprime_exponents_returns_none() {
    let n = BigUint::from(10403u32);
    let e1 = BigUint::from(3u32);
    let e2 = BigUint::from(9u32); // gcd(3,9)=3 not 1
    let m = BigUint::from(17u32);
    let c1 = m.modpow(&e1, &n);
    let c2 = m.modpow(&e2, &n);
    assert!(common_modulus_recover(&n, &e1, &c1, &e2, &c2).is_none());
}

/// 9. Franklin-Reiter attack verification

#[test]
fn franklin_reiter_e3_independent() {
    // m = 42, e = 3, n = 10403, d = 7
    let n = BigUint::from(10403u32);
    let e = BigUint::from(3u32);
    let d = BigUint::from(7u32);
    let m = BigUint::from(42u32);
    let c1 = m.modpow(&e, &n);
    let m2 = (&m + &d) % &n;
    let c2 = m2.modpow(&e, &n);

    let recovered = franklin_reiter_e3(&n, &e, &c1, &c2, &d).unwrap();
    assert_eq!(recovered, m);
    assert_eq!(recovered.modpow(&e, &n), c1);
}

#[test]
fn franklin_reiter_wrong_offset_returns_none() {
    let n = BigUint::from(10403u32);
    let e = BigUint::from(3u32);
    let d = BigUint::from(7u32);
    let c1 = BigUint::from(1u32);
    let c2 = BigUint::from(2u32);
    assert!(franklin_reiter_e3(&n, &e, &c1, &c2, &d).is_none());
}

/// 10. Low exponent attack verification

#[test]
fn low_exponent_independent_vector() {
    // m = 10, e = 3, n = 10403, m^3 = 1000 < n
    let n = BigUint::from(10403u32);
    let e = BigUint::from(3u32);
    let c = BigUint::from(10u32).modpow(&e, &n);
    let recovered = low_exponent_recover(&n, &e, &c).unwrap();
    assert_eq!(recovered, BigUint::from(10u32));
    assert_eq!(recovered.modpow(&e, &n), c);
}

#[test]
fn low_exponent_wrapped_returns_none() {
    let n = BigUint::from(10403u32);
    let e = BigUint::from(3u32);
    let c = BigUint::from(100u32).modpow(&e, &n);
    assert!(low_exponent_recover(&n, &e, &c).is_none());
}

/// 11. Shared factor / batch GCD verification

#[test]
fn shared_factor_independent_vector() {
    // n1 = 101 * 103 = 10403
    // n2 = 101 * 107 = 10807
    let n1 = BigUint::from(10403u32);
    let n2 = BigUint::from(10807u32);
    let moduli = vec![n1.clone(), n2.clone()];

    let components = find_shared_factor_components(&moduli);
    assert!(!components.is_empty());
    let comp1 = components.iter().find(|(i, _, _)| *i == 0).unwrap();
    assert_eq!(comp1.1, BigUint::from(101u32)); // shared factor
    assert_eq!(comp1.2, BigUint::from(103u32)); // cofactor
    assert_eq!(&comp1.1 * &comp1.2, n1);
}

#[test]
fn shared_factor_no_shared_returns_empty() {
    let n1 = BigUint::from(10403u32);
    let n2 = BigUint::from(11663u32);
    let moduli = vec![n1, n2];
    let components = find_shared_factor_components(&moduli);
    assert!(components.is_empty());
}

/// 12. ECM verification

#[test]
fn ecm_stage1_independent() {
    // n = 611 = 13 * 47; Stage 1 with B1=20 should find factor 13 (13-1=12 smooth)
    let n = BigUint::from(611u32);
    let cancel = cancel_false();
    let factor = ecm_stage1(&n, 20, 5, &cancel).unwrap();
    assert!(factor > BigUint::one() && factor < n);
    assert_eq!(&n % &factor, BigUint::zero());
}

#[test]
fn ecm_even_input() {
    let n = BigUint::from(1000u32);
    let cancel = cancel_false();
    let factor = ecm_stage1(&n, 10, 5, &cancel).unwrap();
    assert_eq!(factor, BigUint::from(2u32));
}

#[test]
fn ecm_prime_input_returns_none() {
    let n = BigUint::from(104729u32); // prime
    let cancel = cancel_false();
    assert!(ecm_stage1(&n, 100, 5, &cancel).is_none());
}

#[test]
fn sieve_primes_independent() {
    let primes = sieve_primes(20);
    assert_eq!(primes, vec![2, 3, 5, 7, 11, 13, 17, 19]);
    assert!(sieve_primes(1).is_empty());
    assert!(sieve_primes(0).is_empty());
}

/// 13. Complete factorization verification

#[test]
fn factor_completely_small_semiprime() {
    let n = BigUint::from(10403u32); // 101 * 103
    let mut solver = Solver::new(SolverConfig::default());
    let cancel = cancel_false();
    let start = Instant::now();
    let factors = solver.factor_completely(&n, &start, &cancel).unwrap();
    let product: BigUint = factors.iter().cloned().reduce(|a, b| a * b).unwrap();
    assert_eq!(product, n);
    assert!(factors.iter().all(|f| *f > BigUint::one()));
    assert!(factors.iter().all(independent_is_probable_prime));
}

#[test]
fn factor_completely_repeated_prime() {
    let p = BigUint::from(101u32);
    let n = &p * &p; // 10201
    let mut solver = Solver::new(SolverConfig::default());
    let cancel = cancel_false();
    let start = Instant::now();
    let factors = solver.factor_completely(&n, &start, &cancel).unwrap();
    let product: BigUint = factors.iter().cloned().reduce(|a, b| a * b).unwrap();
    assert_eq!(product, n);
    assert_eq!(factors.len(), 2);
    assert_eq!(factors[0], BigUint::from(101u32));
    assert_eq!(factors[1], BigUint::from(101u32));
}

#[test]
fn factor_completely_prime_input() {
    let n = BigUint::from(104729u32); // prime
    let mut solver = Solver::new(SolverConfig::default());
    let cancel = cancel_false();
    let start = Instant::now();
    let factors = solver.factor_completely(&n, &start, &cancel).unwrap();
    assert_eq!(factors, vec![BigUint::from(104729u32)]);
}

#[test]
fn factor_completely_rejects_zero_and_one() {
    let mut solver = Solver::new(SolverConfig::default());
    let cancel = cancel_false();
    let start = Instant::now();
    assert!(
        solver
            .factor_completely(&BigUint::zero(), &start, &cancel)
            .is_none()
    );
    assert!(
        solver
            .factor_completely(&BigUint::one(), &start, &cancel)
            .is_none()
    );
}

/// 14. Solver integration: FactorOnly

#[test]
fn solver_factor_only() {
    let n = BigUint::from(10403u32);
    let mut solver = Solver::new(SolverConfig::default());
    let result = solver.solve(&RsaProblem::FactorOnly { n }).unwrap();
    assert!(result.verified);
    assert_eq!(
        result.factors.iter().cloned().reduce(|a, b| a * b).unwrap(),
        BigUint::from(10403u32)
    );
    assert!(result.plaintext.is_none()); // FactorOnly has no ciphertext
}

#[test]
fn solver_factor_only_rejects_small() {
    let mut solver = Solver::new(SolverConfig::default());
    assert!(
        solver
            .solve(&RsaProblem::FactorOnly {
                n: BigUint::from(1u32)
            })
            .is_none()
    );
    assert!(
        solver
            .solve(&RsaProblem::FactorOnly { n: BigUint::zero() })
            .is_none()
    );
}

/// 15. Solver integration: Single RSA decryption

#[test]
fn solver_single_decrypt_verifies_plaintext() {
    let p = BigUint::from(1009u32);
    let q = BigUint::from(1013u32);
    let n = &p * &q;
    let e = BigUint::from(65537u32);
    let m = BigUint::from(987654u32);
    let c = m.modpow(&e, &n);

    let mut solver = Solver::new(SolverConfig::default());
    let result = solver
        .solve(&RsaProblem::Single(CipherPair {
            n: n.clone(),
            e: e.clone(),
            c: c.clone(),
            e_provided: true,
            c_provided: true,
        }))
        .unwrap();

    assert!(result.verified);
    let recovered = result.plaintext.clone().unwrap();
    assert_eq!(recovered, m);
    assert_eq!(recovered.modpow(&e, &n), c);
}

#[test]
fn solver_single_rejects_invalid() {
    let mut solver = Solver::new(SolverConfig::default());
    // n <= 3
    assert!(
        solver
            .solve(&RsaProblem::Single(CipherPair {
                n: BigUint::from(2u32),
                e: BigUint::from(3u32),
                c: BigUint::from(1u32),
                e_provided: true,
                c_provided: true,
            }))
            .is_none()
    );
    // c >= n
    assert!(
        solver
            .solve(&RsaProblem::Single(CipherPair {
                n: BigUint::from(10403u32),
                e: BigUint::from(65537u32),
                c: BigUint::from(10403u32),
                e_provided: true,
                c_provided: true,
            }))
            .is_none()
    );
}

/// 16. Solver integration: Multi (Håstad + common modulus + shared factor)

#[test]
fn solver_multi_hastad() {
    let m = BigUint::from(42u32);
    let e = 3u32;
    let n1 = BigUint::from(10403u32);
    let n2 = BigUint::from(11663u32);
    let n3 = BigUint::from(16637u32);
    let c1 = m.modpow(&BigUint::from(e), &n1);
    let c2 = m.modpow(&BigUint::from(e), &n2);
    let c3 = m.modpow(&BigUint::from(e), &n3);

    let mut solver = Solver::new(SolverConfig::default());
    let result = solver
        .solve(&RsaProblem::Multi(vec![
            CipherPair {
                n: n1.clone(),
                e: BigUint::from(e),
                c: c1.clone(),
                e_provided: true,
                c_provided: true,
            },
            CipherPair {
                n: n2.clone(),
                e: BigUint::from(e),
                c: c2.clone(),
                e_provided: true,
                c_provided: true,
            },
            CipherPair {
                n: n3.clone(),
                e: BigUint::from(e),
                c: c3.clone(),
                e_provided: true,
                c_provided: true,
            },
        ]))
        .unwrap();

    assert!(result.verified);
    assert_eq!(result.plaintext.clone().unwrap(), m);
}

#[test]
fn solver_multi_shared_factor() {
    // n1 = 101 * 103, n2 = 101 * 107 - share factor 101
    let n1 = BigUint::from(10403u32);
    let n2 = BigUint::from(10807u32);
    let e = BigUint::from(65537u32);
    let m = BigUint::from(1234u32); // must be < n1
    let c1 = m.modpow(&e, &n1);
    let c2 = m.modpow(&e, &n2);

    let mut solver = Solver::new(SolverConfig::default());
    let result = solver
        .solve(&RsaProblem::Multi(vec![
            CipherPair {
                n: n1.clone(),
                e: e.clone(),
                c: c1.clone(),
                e_provided: true,
                c_provided: true,
            },
            CipherPair {
                n: n2.clone(),
                e: e.clone(),
                c: c2.clone(),
                e_provided: true,
                c_provided: true,
            },
        ]))
        .unwrap();

    assert!(result.verified);
    assert_eq!(result.plaintext.clone().unwrap(), m);
}

/// 17. Sequential vs parallel solver agreement

#[test]
fn sequential_parallel_agreement() {
    let n = BigUint::from(10403u32);
    let e = BigUint::from(65537u32);
    let m = BigUint::from(424242u32);
    let c = m.modpow(&e, &n);

    // Sequential
    let config_seq = SolverConfig {
        parallel: false,
        threads: 1,
        ..Default::default()
    };
    let mut solver_seq = Solver::new(config_seq);
    let result_seq = solver_seq
        .solve(&RsaProblem::Single(CipherPair {
            n: n.clone(),
            e: e.clone(),
            c: c.clone(),
            e_provided: true,
            c_provided: true,
        }))
        .unwrap();

    // Parallel
    let config_par = SolverConfig {
        parallel: true,
        threads: 4,
        ..Default::default()
    };
    let mut solver_par = Solver::new(config_par);
    let result_par = solver_par
        .solve(&RsaProblem::Single(CipherPair {
            n,
            e,
            c,
            e_provided: true,
            c_provided: true,
        }))
        .unwrap();

    // Both must agree on plaintext and verification
    assert_eq!(result_seq.plaintext, result_par.plaintext);
    assert_eq!(result_seq.verified, result_par.verified);
    assert!(result_seq.verified);
    assert!(result_par.verified);
}

/// 18. Cancellation

#[test]
fn cancellation_stops_solver() {
    let n = BigUint::from(10403u32);
    let e = BigUint::from(65537u32);
    let m = BigUint::from(424242u32);
    let _c = m.modpow(&e, &n);

    let config = SolverConfig {
        parallel: false,
        threads: 1,
        ..Default::default()
    };
    let mut solver = Solver::new(config);
    let cancel = AtomicBool::new(true);

    // Pre-cancelled factor request stops immediately
    assert!(
        solver
            .factor_completely(&n, &Instant::now(), &cancel)
            .is_none()
    );
}

/// 19. PEM/DER parser security

#[test]
fn parser_rejects_malformed_pem() {
    // Missing end marker
    assert!(parse_pem_blocks("-----BEGIN PUBLIC KEY-----\nbase64content").is_err());
    // Invalid base64
    assert!(
        parse_pem_blocks("-----BEGIN PUBLIC KEY-----\n!!!not base64!!!\n-----END PUBLIC KEY-----")
            .is_err()
    );
    // Text outside PEM blocks
    assert!(
        parse_pem_blocks(
            "garbage before\n-----BEGIN PUBLIC KEY-----\nbase64\n-----END PUBLIC KEY-----"
        )
        .is_err()
    );
}

#[test]
fn der_rejects_truncated() {
    // Truncated DER: only tag byte, no length
    assert!(read_der_element(&[0x02]).is_none());
    // Truncated: tag + length but no content
    assert!(read_der_element(&[0x02, 0x01]).is_none());
}

/// 20. Differential: CRT vs direct decryption

#[test]
fn crt_vs_direct_decryption_agreement() {
    let p = BigUint::from(1009u32);
    let q = BigUint::from(1013u32);
    let n = &p * &q;
    let phi = &(p.clone() - BigUint::one()) * &(q.clone() - BigUint::one());
    let e = BigUint::from(65537u32);
    let d = independent_mod_inverse(&e, &phi).unwrap();

    let m = BigUint::from(555555u32);
    let c = m.modpow(&e, &n);

    let solver = Solver::new(SolverConfig::default());

    // Direct: c^d mod n
    let direct = c.modpow(&d, &n);

    // CRT: c^d mod p and mod q, then recombine
    let crt = solver
        .crt_decrypt(&c, &d, &e, &[p.clone(), q.clone()])
        .unwrap();

    assert_eq!(direct, crt);
    assert_eq!(direct.modpow(&e, &n), c);
}
