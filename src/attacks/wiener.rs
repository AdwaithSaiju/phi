use std::sync::atomic::{AtomicBool, Ordering};

use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{One, Zero};

pub const DEFAULT_MAX_ITERATIONS: u64 = 100_000;

pub fn factor(n: &BigUint, e: &BigUint) -> Option<(BigUint, BigUint)> {
    factor_with_limit(n, e, DEFAULT_MAX_ITERATIONS, &AtomicBool::new(false))
}

pub fn factor_with_limit(
    n: &BigUint,
    e: &BigUint,
    max_iterations: u64,
    cancel: &AtomicBool,
) -> Option<(BigUint, BigUint)> {
    if n <= &BigUint::from(3u8) || e <= &BigUint::one() || max_iterations == 0 {
        return None;
    }

    let mut numerator = e.clone();
    let mut denominator = n.clone();

    let mut p_prev = BigUint::zero();
    let mut p = BigUint::one();

    let mut q_prev = BigUint::one();
    let mut q = BigUint::zero();

    for _ in 0..max_iterations {
        if denominator.is_zero() || cancel.load(Ordering::Relaxed) {
            return None;
        }
        let a = &numerator / &denominator;

        let p_next = &a * &p + &p_prev;
        let q_next = &a * &q + &q_prev;

        if !p_next.is_zero() && !q_next.is_zero() {
            let k = &p_next;
            let d = &q_next;

            let ed = e * d;
            let ed_minus_one = &ed - BigUint::one();

            if ed_minus_one.is_multiple_of(k) {
                let phi = &ed_minus_one / k;

                if let Some((factor1, factor2)) = recover_factors(n, &phi) {
                    return Some((factor1, factor2));
                }
            }
        }

        p_prev = p;
        p = p_next;

        q_prev = q;
        q = q_next;

        let remainder = &numerator % &denominator;
        numerator = denominator;
        denominator = remainder;
    }

    None
}

fn recover_factors(n: &BigUint, phi: &BigUint) -> Option<(BigUint, BigUint)> {
    if phi >= n {
        return None;
    }

    let sum = n - phi + BigUint::one();
    let four_n = n << 2usize;
    let sum_squared = &sum * &sum;

    if sum_squared < four_n {
        return None;
    }

    let discriminant = sum_squared - four_n;
    let root = discriminant.sqrt();

    if &root * &root != discriminant {
        return None;
    }

    if (&sum + &root).is_odd() {
        return None;
    }

    let p = (&sum + &root) >> 1usize;
    let q = (&sum - &root) >> 1usize;

    if p > BigUint::one() && q > BigUint::one() && &p * &q == *n {
        Some((p, q))
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigInt;
    use num_integer::Integer;
    use num_traits::{One, Zero};

    fn mod_inverse(d: &BigUint, m: &BigUint) -> BigUint {
        let egcd = BigInt::from_biguint(num_bigint::Sign::Plus, d.clone())
            .extended_gcd(&BigInt::from_biguint(num_bigint::Sign::Plus, m.clone()));
        assert!(egcd.gcd.is_one());
        egcd.x
            .mod_floor(&BigInt::from_biguint(num_bigint::Sign::Plus, m.clone()))
            .to_biguint()
            .expect("inverse fits in BigUint")
    }

    #[test]
    fn rejects_zero_inputs() {
        assert!(factor(&BigUint::zero(), &BigUint::one()).is_none());
        assert!(factor(&BigUint::one(), &BigUint::zero()).is_none());
        assert!(factor(&BigUint::zero(), &BigUint::zero()).is_none());
        assert!(factor(&BigUint::from(15u8), &BigUint::one()).is_none());
    }

    #[test]
    fn recovers_factors_from_wiener_vulnerable_key() {
        let p = BigUint::from(1009u64);
        let q = BigUint::from(1013u64);
        let n = &p * &q;
        let phi = &(p.clone() - BigUint::one()) * &(q.clone() - BigUint::one());
        let d = BigUint::from(5u64);
        let e = mod_inverse(&d, &phi);

        let result = factor(&n, &e).expect("Wiener should break this key");
        assert!(!result.0.is_zero() && !result.1.is_zero());
        assert_eq!(&result.0 * &result.1, n);
        let found = (result.0 == p && result.1 == q) || (result.0 == q && result.1 == p);
        assert!(
            found,
            "recovered factors {:?} do not match ({}, {})",
            result, p, q
        );
    }

    #[test]
    fn non_wiener_key_returns_none() {
        let p = BigUint::from(1009u64);
        let q = BigUint::from(1013u64);
        let n = &p * &q;
        let phi = &(p.clone() - BigUint::one()) * &(q.clone() - BigUint::one());
        let d = BigUint::from(1_000_003u64);
        let e = mod_inverse(&d, &phi);

        assert!(factor(&n, &e).is_none());
    }

    fn vulnerable_key() -> (BigUint, BigUint, BigUint, BigUint) {
        let p = BigUint::from(1009u64);
        let q = BigUint::from(1013u64);
        let n = &p * &q;
        let phi = &(p.clone() - BigUint::one()) * &(q.clone() - BigUint::one());
        let e = mod_inverse(&BigUint::from(5u64), &phi);
        (p, q, n, e)
    }

    #[test]
    fn iteration_limit_zero_never_recovers() {
        let (_, _, n, e) = vulnerable_key();
        let cancel = AtomicBool::new(false);
        assert!(factor_with_limit(&n, &e, 0, &cancel).is_none());
    }

    #[test]
    fn exhausted_iteration_limit_returns_none() {
        let (_, _, n, e) = vulnerable_key();
        let cancel = AtomicBool::new(false);

        assert!(factor_with_limit(&n, &e, 1, &cancel).is_none());
    }

    #[test]
    fn sufficient_iteration_limit_recovers_and_verifies() {
        let (p, q, n, e) = vulnerable_key();
        let cancel = AtomicBool::new(false);
        let (f1, f2) = factor_with_limit(&n, &e, DEFAULT_MAX_ITERATIONS, &cancel)
            .expect("Wiener should recover within the default limit");
        assert_eq!(&f1 * &f2, n);
        assert!(
            (f1 == p && f2 == q) || (f1 == q && f2 == p),
            "recovered factors do not match ({p}, {q}): ({f1}, {f2})"
        );
    }

    #[test]
    fn cancellation_stops_wiener_search() {
        let (_, _, n, e) = vulnerable_key();
        let cancel = AtomicBool::new(true);
        assert!(factor_with_limit(&n, &e, DEFAULT_MAX_ITERATIONS, &cancel).is_none());
    }
}
