use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{One, Zero};
use std::sync::atomic::{AtomicBool, Ordering};

const MAX_SIEVE_LIMIT: u64 = 50_000_000;

/// Maximum ECM bound supported by the sieve-based implementations.
/// Bounds above this value are unsupported: `ecm_stage1`/`ecm_stage2`
/// return `None` without attempting the attack (never a clamped bound).
pub const MAX_ECM_BOUND: u64 = MAX_SIEVE_LIMIT;

fn add_mod(a: &BigUint, b: &BigUint, n: &BigUint) -> BigUint {
    let sum = a + b;
    if &sum >= n { sum - n } else { sum }
}

fn sub_mod(a: &BigUint, b: &BigUint, n: &BigUint) -> BigUint {
    if a >= b { a - b } else { a + n - b }
}

fn mul_mod(a: &BigUint, b: &BigUint, n: &BigUint) -> BigUint {
    (a * b) % n
}

fn mod_inv(a: &BigUint, n: &BigUint) -> Result<BigUint, BigUint> {
    if n <= &BigUint::one() {
        return Err(n.clone());
    }

    let gcd = a.gcd(n);
    if !gcd.is_one() {
        return Err(gcd);
    }

    let a = BigInt::from(a % n);
    let modulus = BigInt::from(n.clone());
    let egcd = a.extended_gcd(&modulus);

    if !egcd.gcd.is_one() {
        return Err(egcd.gcd.to_biguint().unwrap_or_default());
    }

    egcd.x
        .mod_floor(&modulus)
        .to_biguint()
        .ok_or_else(BigUint::zero)
}

fn x_double(x: &BigUint, z: &BigUint, a24: &BigUint, n: &BigUint) -> (BigUint, BigUint) {
    let u = add_mod(x, z, n);
    let v = sub_mod(x, z, n);
    let u2 = mul_mod(&u, &u, n);
    let v2 = mul_mod(&v, &v, n);
    let diff = sub_mod(&u2, &v2, n);
    let x2 = mul_mod(&u2, &v2, n);
    let z2 = mul_mod(&diff, &add_mod(&v2, &mul_mod(a24, &diff, n), n), n);

    (x2, z2)
}

fn x_add(
    xp: &BigUint,
    zp: &BigUint,
    xq: &BigUint,
    zq: &BigUint,
    x_diff: &BigUint,
    z_diff: &BigUint,
    n: &BigUint,
) -> (BigUint, BigUint) {
    let u = mul_mod(&sub_mod(xp, zp, n), &add_mod(xq, zq, n), n);
    let v = mul_mod(&add_mod(xp, zp, n), &sub_mod(xq, zq, n), n);
    let sum = add_mod(&u, &v, n);
    let diff = sub_mod(&u, &v, n);

    let xr = mul_mod(z_diff, &mul_mod(&sum, &sum, n), n);
    let zr = mul_mod(x_diff, &mul_mod(&diff, &diff, n), n);

    (xr, zr)
}

fn x_mul(k: &BigUint, x: &BigUint, z: &BigUint, a24: &BigUint, n: &BigUint) -> (BigUint, BigUint) {
    let bits = k.bits();

    if bits == 0 {
        return (BigUint::one(), BigUint::zero());
    }

    let mut r0 = (x.clone(), z.clone());
    let mut r1 = x_double(x, z, a24, n);

    for i in (0..bits - 1).rev() {
        if k.bit(i) {
            r0 = x_add(&r0.0, &r0.1, &r1.0, &r1.1, x, z, n);
            r1 = x_double(&r1.0, &r1.1, a24, n);
        } else {
            r1 = x_add(&r0.0, &r0.1, &r1.0, &r1.1, x, z, n);
            r0 = x_double(&r0.0, &r0.1, a24, n);
        }
    }

    r0
}

pub fn sieve_primes(limit: u64) -> Vec<u64> {
    if !(2..=MAX_SIEVE_LIMIT).contains(&limit) {
        return Vec::new();
    }

    // Odd-only sieve: index i represents odd number 2*i + 3.
    let odd_count = if limit < 3 {
        0
    } else {
        usize::try_from((limit - 3) / 2 + 1).ok().unwrap_or(0)
    };
    if limit >= 3 && odd_count == 0 {
        return Vec::new();
    }

    let mut is_prime = Vec::new();
    if is_prime.try_reserve_exact(odd_count).is_err() {
        return Vec::new();
    }
    is_prime.resize(odd_count, true);

    let mut p = 3u64;
    while p <= limit / p {
        let idx = ((p - 3) / 2) as usize;
        if is_prime[idx] {
            let mut multiple = p * p;
            let step = 2 * p;
            while multiple <= limit {
                is_prime[((multiple - 3) / 2) as usize] = false;
                let Some(next) = multiple.checked_add(step) else {
                    break;
                };
                multiple = next;
            }
        }
        p += 2;
    }

    let mut primes = Vec::with_capacity(odd_count / 4 + 1);
    primes.push(2);
    for (idx, prime) in is_prime.into_iter().enumerate() {
        if prime {
            primes.push((idx as u64) * 2 + 3);
        }
    }
    primes
}

fn curve_parameters(sigma: u64, n: &BigUint) -> Result<(BigUint, BigUint, BigUint), BigUint> {
    let sigma = BigUint::from(sigma);
    let u = sub_mod(&mul_mod(&sigma, &sigma, n), &BigUint::from(5u8), n);
    let v = mul_mod(&BigUint::from(4u8), &sigma, n);

    let u3 = mul_mod(&mul_mod(&u, &u, n), &u, n);
    let v3 = mul_mod(&mul_mod(&v, &v, n), &v, n);

    let v_minus_u = sub_mod(&v, &u, n);
    let v_minus_u_cubed = mul_mod(&mul_mod(&v_minus_u, &v_minus_u, n), &v_minus_u, n);

    let three_u_plus_v = add_mod(&mul_mod(&BigUint::from(3u8), &u, n), &v, n);
    let numerator = mul_mod(&v_minus_u_cubed, &three_u_plus_v, n);
    let denominator = mul_mod(&BigUint::from(16u8), &mul_mod(&u3, &v, n), n);

    let inverse = mod_inv(&denominator, n)?;

    let a24 = mul_mod(&numerator, &inverse, n);
    Ok((u3, v3, a24))
}

fn proper_factor(n: &BigUint, candidate: BigUint) -> Option<BigUint> {
    if candidate > BigUint::one() && candidate < *n && n % &candidate == BigUint::zero() {
        Some(candidate)
    } else {
        None
    }
}

/// ECM Stage 1. Returns `None` when no factor is found, when cancelled,
/// or when `b1 > MAX_ECM_BOUND` (unsupported bound; see the constant).
pub fn ecm_stage1(n: &BigUint, b1: u64, max_curves: u64, cancel: &AtomicBool) -> Option<BigUint> {
    if n <= &BigUint::from(3u8) || b1 < 2 || max_curves == 0 {
        return None;
    }

    if n.is_even() {
        return Some(BigUint::from(2u8));
    }

    let primes = sieve_primes(b1);
    if primes.is_empty() {
        return None;
    }

    for curve_index in 0..max_curves {
        if cancel.load(Ordering::Relaxed) {
            return None;
        }

        let sigma = 6u64.checked_add(curve_index)?;
        let (mut x, mut z, a24) = match curve_parameters(sigma, n) {
            Ok(parameters) => parameters,
            Err(gcd) => {
                if let Some(factor) = proper_factor(n, gcd) {
                    return Some(factor);
                }
                continue;
            }
        };

        let mut failed_curve = false;

        for (index, prime) in primes.iter().copied().enumerate() {
            if index % 16 == 0 && cancel.load(Ordering::Relaxed) {
                return None;
            }

            let mut prime_power = prime;
            while prime_power <= b1 / prime {
                prime_power *= prime;
            }

            let (next_x, next_z) = x_mul(&BigUint::from(prime_power), &x, &z, &a24, n);

            x = next_x;
            z = next_z;

            let gcd = z.gcd(n);
            if let Some(factor) = proper_factor(n, gcd.clone()) {
                return Some(factor);
            }

            if gcd == *n {
                failed_curve = true;
                break;
            }
        }

        if !failed_curve {
            let gcd = z.gcd(n);
            if let Some(factor) = proper_factor(n, gcd) {
                return Some(factor);
            }
        }
    }

    None
}

/// ECM Stage 2 (single large prime per curve). Returns `None` when no
/// factor is found, when cancelled, or when `b1`/`b2` exceeds
/// `MAX_ECM_BOUND` (unsupported bound; see the constant).
pub fn ecm_stage2(
    n: &BigUint,
    b1: u64,
    b2: u64,
    max_curves: u64,
    cancel: &AtomicBool,
) -> Option<BigUint> {
    if n <= &BigUint::from(3u8) || b1 < 2 || b2 <= b1 || max_curves == 0 {
        return None;
    }

    if n.is_even() {
        return Some(BigUint::from(2u8));
    }

    let primes = sieve_primes(b2);
    if primes.is_empty() {
        return None;
    }

    for curve_index in 0..max_curves {
        if cancel.load(Ordering::Relaxed) {
            return None;
        }

        let sigma = 6u64.checked_add(curve_index)?;
        let (mut x, mut z, a24) = match curve_parameters(sigma, n) {
            Ok(parameters) => parameters,
            Err(gcd) => {
                if let Some(factor) = proper_factor(n, gcd) {
                    return Some(factor);
                }
                continue;
            }
        };

        let mut failed_curve = false;

        for (index, prime) in primes.iter().copied().enumerate() {
            if prime > b1 {
                break;
            }

            if index % 16 == 0 && cancel.load(Ordering::Relaxed) {
                return None;
            }

            let mut prime_power = prime;
            while prime_power <= b1 / prime {
                prime_power *= prime;
            }

            let (next_x, next_z) = x_mul(&BigUint::from(prime_power), &x, &z, &a24, n);

            x = next_x;
            z = next_z;

            let gcd = z.gcd(n);
            if let Some(factor) = proper_factor(n, gcd.clone()) {
                return Some(factor);
            }

            if gcd == *n {
                failed_curve = true;
                break;
            }
        }

        if failed_curve {
            continue;
        }

        let stage1_gcd = z.gcd(n);
        if let Some(factor) = proper_factor(n, stage1_gcd.clone()) {
            return Some(factor);
        }
        if stage1_gcd == *n {
            continue;
        }

        let stage2_primes: Vec<u64> = primes.iter().copied().filter(|&p| p > b1).collect();
        if stage2_primes.is_empty() {
            continue;
        }

        const STAGE2_BATCH: usize = 64;

        let first = stage2_primes[0];
        let (mut prev_x, mut prev_z) = x_mul(&BigUint::from(first - 2), &x, &z, &a24, n);
        let (mut cur_x, mut cur_z) = x_mul(&BigUint::from(first), &x, &z, &a24, n);
        let (two_x, two_z) = x_double(&x, &z, &a24, n);

        let mut multiplier = first;
        let mut prime_index = 0usize;

        while prime_index < stage2_primes.len() {
            if cancel.load(Ordering::Relaxed) {
                return None;
            }

            let mut product = BigUint::one();
            let mut batch_count = 0usize;
            let batch_start_index = prime_index;

            let bs_multiplier = multiplier;
            let bs_prev_x = prev_x.clone();
            let bs_prev_z = prev_z.clone();
            let bs_cur_x = cur_x.clone();
            let bs_cur_z = cur_z.clone();

            while batch_count < STAGE2_BATCH && prime_index < stage2_primes.len() {
                if cancel.load(Ordering::Relaxed) {
                    return None;
                }

                if stage2_primes[prime_index] == multiplier {
                    product = (&product * cur_z.clone()) % n;
                    batch_count += 1;
                    prime_index += 1;
                    if prime_index == stage2_primes.len() {
                        break;
                    }
                }

                let (next_x, next_z) = x_add(&cur_x, &cur_z, &two_x, &two_z, &prev_x, &prev_z, n);
                prev_x = cur_x;
                prev_z = cur_z;
                cur_x = next_x;
                cur_z = next_z;
                multiplier += 2;
            }

            let gcd = product.gcd(n);
            if gcd > BigUint::one() {
                multiplier = bs_multiplier;
                prev_x = bs_prev_x.clone();
                prev_z = bs_prev_z.clone();
                cur_x = bs_cur_x.clone();
                cur_z = bs_cur_z.clone();

                let mut singular = false;
                for j in 0..batch_count {
                    let target = stage2_primes[batch_start_index + j];
                    while multiplier < target {
                        let (next_x, next_z) =
                            x_add(&cur_x, &cur_z, &two_x, &two_z, &prev_x, &prev_z, n);
                        prev_x = cur_x;
                        prev_z = cur_z;
                        cur_x = next_x;
                        cur_z = next_z;
                        multiplier += 2;
                    }
                    let gcd = cur_z.gcd(n);
                    if let Some(factor) = proper_factor(n, gcd.clone()) {
                        return Some(factor);
                    }
                    if gcd == *n {
                        singular = true;
                        break;
                    }
                    let (next_x, next_z) =
                        x_add(&cur_x, &cur_z, &two_x, &two_z, &prev_x, &prev_z, n);
                    prev_x = cur_x;
                    prev_z = cur_z;
                    cur_x = next_x;
                    cur_z = next_z;
                    multiplier += 2;
                }
                if singular {
                    break;
                }
            }
        }
    }

    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sieve_returns_primes_in_order() {
        assert_eq!(sieve_primes(20), vec![2, 3, 5, 7, 11, 13, 17, 19]);
    }

    #[test]
    fn sieve_rejects_unsupported_limits() {
        assert!(sieve_primes(0).is_empty());
        assert!(sieve_primes(1).is_empty());
        assert!(sieve_primes(MAX_SIEVE_LIMIT + 1).is_empty());
    }

    #[test]
    fn scalar_multiplication_handles_zero_and_one() {
        let n = BigUint::from(101u32);
        let x = BigUint::from(7u32);
        let z = BigUint::one();
        let a24 = BigUint::from(5u32);

        let zero = x_mul(&BigUint::zero(), &x, &z, &a24, &n);
        assert_eq!(zero, (BigUint::one(), BigUint::zero()));

        let one = x_mul(&BigUint::one(), &x, &z, &a24, &n);
        assert_eq!(one, (x.clone(), z.clone()));

        let two = x_mul(&BigUint::from(2u8), &x, &z, &a24, &n);
        assert_eq!(two, x_double(&x, &z, &a24, &n));
    }

    #[test]
    fn stage1_returns_two_for_even_modulus() {
        let n = BigUint::from(100u32);
        let cancel = AtomicBool::new(false);

        assert_eq!(ecm_stage1(&n, 100, 10, &cancel), Some(BigUint::from(2u8)));
    }

    #[test]
    fn stage1_finds_a_nontrivial_factor() {
        let n = BigUint::from(91u8);
        let cancel = AtomicBool::new(false);
        let factor = ecm_stage1(&n, 20, 10, &cancel).unwrap();

        assert!(factor > BigUint::one());
        assert!(factor < n);
        assert_eq!(&n % &factor, BigUint::zero());
    }

    #[test]
    fn stage2_finds_a_factor_outside_the_stage1_bound() {
        let n = BigUint::from(2533u32);
        let cancel = AtomicBool::new(false);

        assert!(ecm_stage1(&n, 2, 10, &cancel).is_none());
        let factor = ecm_stage2(&n, 2, 50, 10, &cancel).unwrap();

        assert!(factor > BigUint::one());
        assert!(factor < n);
        assert_eq!(&n % &factor, BigUint::zero());
    }

    #[test]
    fn stage2_rejects_invalid_bounds() {
        let n = BigUint::from(101u32);
        let cancel = AtomicBool::new(false);

        assert!(ecm_stage2(&n, 100, 100, 10, &cancel).is_none());
        assert!(ecm_stage2(&n, 100, 50, 10, &cancel).is_none());
    }

    #[test]
    fn cancelled_ecm_stops_immediately() {
        let n = BigUint::from(101u32);
        let cancel = AtomicBool::new(true);

        assert!(ecm_stage1(&n, 100, 10, &cancel).is_none());
        assert!(ecm_stage2(&n, 100, 200, 10, &cancel).is_none());
    }

    fn reference_ecm_stage2(
        n: &BigUint,
        b1: u64,
        b2: u64,
        max_curves: u64,
        cancel: &AtomicBool,
    ) -> Option<BigUint> {
        if n <= &BigUint::from(3u8) || b1 < 2 || b2 <= b1 || max_curves == 0 {
            return None;
        }
        if n.is_even() {
            return Some(BigUint::from(2u8));
        }

        let primes = sieve_primes(b2);
        if primes.is_empty() {
            return None;
        }

        for curve_index in 0..max_curves {
            if cancel.load(Ordering::Relaxed) {
                return None;
            }

            let sigma = 6u64.checked_add(curve_index)?;
            let (mut x, mut z, a24) = match curve_parameters(sigma, n) {
                Ok(parameters) => parameters,
                Err(gcd) => {
                    if let Some(factor) = proper_factor(n, gcd) {
                        return Some(factor);
                    }
                    continue;
                }
            };

            for prime in primes.iter().copied().filter(|&p| p <= b1) {
                if cancel.load(Ordering::Relaxed) {
                    return None;
                }

                let mut prime_power = prime;
                while prime_power <= b1 / prime {
                    prime_power *= prime;
                }

                let (next_x, next_z) = x_mul(&BigUint::from(prime_power), &x, &z, &a24, n);
                x = next_x;
                z = next_z;

                let gcd = z.gcd(n);
                if let Some(factor) = proper_factor(n, gcd.clone()) {
                    return Some(factor);
                }
                if gcd == *n {
                    break;
                }
            }

            for prime in primes.iter().filter(|p| *p > &b1) {
                if cancel.load(Ordering::Relaxed) {
                    return None;
                }

                let (_qx, qz) = x_mul(&BigUint::from(*prime), &x, &z, &a24, n);
                let gcd = qz.gcd(n);
                if let Some(factor) = proper_factor(n, gcd.clone()) {
                    return Some(factor);
                }
                if gcd == *n {
                    break;
                }
            }
        }

        None
    }

    #[test]
    fn ecm_stage2_batched_matches_reference() {
        let n = BigUint::from(2533u32);
        let cancel = AtomicBool::new(false);

        assert!(ecm_stage1(&n, 2, 10, &cancel).is_none());
        let batched = ecm_stage2(&n, 2, 50, 10, &cancel);
        let reference = reference_ecm_stage2(&n, 2, 50, 10, &cancel);
        assert_eq!(
            batched.is_some(),
            reference.is_some(),
            "ECM Stage 2 batched vs reference mismatch for n=2533"
        );
        if let (Some(f), Some(r)) = (batched, reference) {
            assert_eq!(f, r, "different factors for n=2533");
            assert!(f > BigUint::one() && f < n);
            assert_eq!(&n % &f, BigUint::zero());
        }
    }

    #[test]
    fn ecm_stage2_rejects_prime_input() {
        let n = BigUint::from(1_000_003u64);
        let cancel = AtomicBool::new(false);
        assert!(
            ecm_stage2(&n, 100, 1_000, 10, &cancel).is_none(),
            "prime input must not yield a factor"
        );
    }

    #[test]
    fn ecm_stage2_batch_boundaries() {
        let cancel = AtomicBool::new(false);
        let n = BigUint::from(1_000_003u64);

        assert!(ecm_stage2(&n, 100, 110, 10, &cancel).is_none());

        assert!(ecm_stage2(&n, 100, 510, 10, &cancel).is_none());

        assert!(ecm_stage2(&n, 100, 101, 10, &cancel).is_none());
    }

    #[test]
    fn ecm_stage2_correct_condition_finds_factor() {
        let n = BigUint::from(2533u32);
        let cancel = AtomicBool::new(false);

        assert!(ecm_stage1(&n, 2, 10, &cancel).is_none());
        let factor = ecm_stage2(&n, 2, 50, 10, &cancel)
            .expect("ECM Stage 2 must find a factor of 2533 via cur_z ≡ 0 (mod p)");

        assert!(factor > BigUint::one() && factor < n);
        assert_eq!(&n % &factor, BigUint::zero());
        assert_eq!(factor.clone() * (n.clone() / &factor), n);
    }

    #[test]
    fn ecm_stage2_partial_batch_finds_factor() {
        let n = BigUint::from(2533u32);
        let cancel = AtomicBool::new(false);

        assert!(ecm_stage1(&n, 2, 10, &cancel).is_none());
        let factor = ecm_stage2(&n, 2, 10, 10, &cancel)
            .expect("ECM Stage 2 must find a factor with a partial batch");

        assert!(factor > BigUint::one() && factor < n);
        assert_eq!(&n % &factor, BigUint::zero());
    }

    #[test]
    fn ecm_stage2_multiple_prime_factors() {
        let n = BigUint::from(499_001u32);
        let cancel = AtomicBool::new(false);

        let factor =
            ecm_stage2(&n, 2, 50, 10, &cancel).expect("ECM Stage 2 must find a factor of 499001");

        assert!(factor > BigUint::one() && factor < n);
        assert_eq!(&n % &factor, BigUint::zero());
        assert_eq!(factor.clone() * (n.clone() / &factor), n);
    }

    #[test]
    fn ecm_stage2_crosses_batch_boundary() {
        let n = BigUint::from(2533u32);
        let cancel = AtomicBool::new(false);

        assert!(ecm_stage1(&n, 2, 10, &cancel).is_none());
        let factor = ecm_stage2(&n, 2, 500, 10, &cancel)
            .expect("ECM Stage 2 must find a factor when crossing the batch boundary");

        assert!(factor > BigUint::one() && factor < n);
        assert_eq!(&n % &factor, BigUint::zero());
    }

    #[test]
    fn ecm_stage2_empty_interval_returns_none() {
        let n = BigUint::from(1_000_003u64);
        let cancel = AtomicBool::new(false);

        assert!(ecm_stage2(&n, 100, 101, 10, &cancel).is_none());
    }

    #[test]
    fn ecm_stage2_batch_gcd_equals_modulus_is_none() {
        let n = BigUint::from(1_000_003u64);
        let cancel = AtomicBool::new(false);

        assert!(ecm_stage2(&n, 100, 510, 10, &cancel).is_none());
    }

    #[test]
    fn ecm_stage2_batch_gcd_equals_modulus_recovers_factor() {
        let n = BigUint::from(377u32);
        let cancel = AtomicBool::new(false);

        let factor = ecm_stage2(&n, 2, 5, 10, &cancel)
            .expect("ECM Stage 2 must find a factor of 377 via batch GCD recovery");

        assert!(factor > BigUint::one() && factor < n);
        assert_eq!(&n % &factor, BigUint::zero());
        assert_eq!(factor.clone() * (n.clone() / &factor), n);

        assert!(factor == BigUint::from(13u32) || factor == BigUint::from(29u32));
    }

    #[test]
    fn ecm_stage2_old_condition_misses_new_condition_finds() {
        let n = BigUint::from(377u32);
        let cancel = AtomicBool::new(false);

        let factor = ecm_stage2(&n, 2, 5, 10, &cancel)
            .expect("Corrected condition must find a factor of 377");
        assert!(factor > BigUint::one() && factor < n);
        assert_eq!(&n % &factor, BigUint::zero());

        let sigma = 6u64;
        let (x, z, a24) = curve_parameters(sigma, &n).expect("curve parameters");
        let mut m = BigUint::from(1u32);
        for i in 2u64..=2u64 {
            let gi = m.gcd(&BigUint::from(i));
            m = m * BigUint::from(i) / gi;
        }
        let (x1, z1) = x_mul(&m, &x, &z, &a24, &n);
        let z1_gcd = z1.gcd(&n);
        assert_eq!(z1_gcd, BigUint::one(), "Stage 1 must not find a factor");

        let mut old_product = BigUint::one();
        for q in [3u64, 5] {
            let (_xq, zq) = x_mul(&BigUint::from(q), &x1, &z1, &a24, &n);
            let old_term = if zq.is_zero() {
                n.clone() - BigUint::one()
            } else {
                &zq - BigUint::one()
            };
            old_product = (&old_product * &old_term) % &n;
        }
        let old_gcd = old_product.gcd(&n);
        assert_eq!(
            old_gcd,
            BigUint::one(),
            "Old condition (cur_z - 1) must NOT reveal a factor of 65"
        );

        let mut new_product = BigUint::one();
        for q in [3u64, 5] {
            let (_xq, zq) = x_mul(&BigUint::from(q), &x1, &z1, &a24, &n);
            new_product = (&new_product * &zq) % &n;
        }
        let new_gcd = new_product.gcd(&n);
        assert_eq!(
            new_gcd, n,
            "Corrected condition (cur_z) must have batch GCD == n for 65"
        );
    }

    #[test]
    fn ecm_stage2_batch_gcd_equals_modulus_recovers_factor_377() {
        let n = BigUint::from(377u32);
        let cancel = AtomicBool::new(false);

        let factor = ecm_stage2(&n, 2, 5, 10, &cancel)
            .expect("ECM Stage 2 must find a factor of 377 via batch GCD recovery");

        assert!(factor > BigUint::one() && factor < n);
        assert_eq!(&n % &factor, BigUint::zero());
        assert_eq!(factor.clone() * (n.clone() / &factor), n);
        assert!(factor == BigUint::from(13u32) || factor == BigUint::from(29u32));
    }

    #[test]
    fn ecm_stage2_377_old_vs_corrected_condition() {
        let n = BigUint::from(377u32);
        let cancel = AtomicBool::new(false);

        let factor = ecm_stage2(&n, 2, 5, 10, &cancel)
            .expect("Corrected condition must find a factor of 377");
        assert!(factor > BigUint::one() && factor < n);
        assert_eq!(&n % &factor, BigUint::zero());
        assert_eq!(factor.clone() * (n.clone() / &factor), n);

        let sigma = 6u64;
        let (x, z, a24) = curve_parameters(sigma, &n).expect("curve parameters");
        let mut m = BigUint::from(1u32);
        for i in 2u64..=2u64 {
            let gi = m.gcd(&BigUint::from(i));
            m = m * BigUint::from(i) / gi;
        }
        let (x1, z1) = x_mul(&m, &x, &z, &a24, &n);
        let z1_gcd = z1.gcd(&n);
        assert_eq!(
            z1_gcd,
            BigUint::one(),
            "Stage 1 must not find a factor of 377"
        );

        let mut old_product = BigUint::one();
        for q in [3u64, 5] {
            let (_xq, zq) = x_mul(&BigUint::from(q), &x1, &z1, &a24, &n);
            let old_term = if zq.is_zero() {
                n.clone() - BigUint::one()
            } else {
                &zq - BigUint::one()
            };
            old_product = (&old_product * &old_term) % &n;
        }
        let old_gcd = old_product.gcd(&n);
        assert_eq!(
            old_gcd,
            BigUint::one(),
            "Old condition (cur_z - 1) must NOT reveal a factor of 377"
        );

        let mut new_product = BigUint::one();
        for q in [3u64, 5] {
            let (_xq, zq) = x_mul(&BigUint::from(q), &x1, &z1, &a24, &n);
            new_product = (&new_product * &zq) % &n;
        }
        let new_gcd = new_product.gcd(&n);
        assert_eq!(
            new_gcd, n,
            "Corrected condition (cur_z) must have batch GCD == n for 377"
        );
    }
}
