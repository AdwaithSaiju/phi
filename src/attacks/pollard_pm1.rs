use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{One, Zero};
use std::sync::atomic::{AtomicBool, Ordering};

use crate::attacks::ecm::sieve_primes;

const MAX_BOUND: u64 = 50_000_000;

#[derive(Clone, Debug)]
pub struct Config {
    pub bound: u64,
    pub base: u64,
}

impl Default for Config {
    fn default() -> Self {
        Self {
            bound: 100_000,
            base: 2,
        }
    }
}

fn valid_config(n: &BigUint, config: &Config) -> bool {
    n > &BigUint::from(3u8) && (2..=MAX_BOUND).contains(&config.bound) && config.base >= 2
}

fn proper_factor(n: &BigUint, candidate: BigUint) -> Option<BigUint> {
    if candidate > BigUint::one() && candidate < *n && n % &candidate == BigUint::zero() {
        Some(candidate)
    } else {
        None
    }
}

fn stage1_state(
    n: &BigUint,
    bound: u64,
    base: u64,
    cancel: &AtomicBool,
) -> Option<(BigUint, Option<BigUint>)> {
    if n <= &BigUint::from(3u8)
        || !(2..=MAX_BOUND).contains(&bound)
        || base < 2
        || cancel.load(Ordering::Relaxed)
    {
        return None;
    }

    let base = BigUint::from(base);
    let mut x = &base % n;

    let initial_gcd = x.gcd(n);

    if let Some(factor) = proper_factor(n, initial_gcd.clone()) {
        return Some((x, Some(factor)));
    }

    if initial_gcd == *n {
        return None;
    }

    let primes = sieve_primes(bound);

    if cancel.load(Ordering::Relaxed) || primes.is_empty() {
        return None;
    }

    for prime in primes {
        if cancel.load(Ordering::Relaxed) {
            return None;
        }

        let mut prime_power = prime;

        while prime_power <= bound / prime {
            prime_power *= prime;
        }

        x = x.modpow(&BigUint::from(prime_power), n);

        let value = if x.is_zero() {
            n - BigUint::one()
        } else {
            &x - BigUint::one()
        };

        let gcd = value.gcd(n);

        if let Some(factor) = proper_factor(n, gcd.clone()) {
            return Some((x, Some(factor)));
        }

        if gcd == *n {
            return Some((x, None));
        }
    }

    Some((x, None))
}

fn stage1(n: &BigUint, config: &Config, cancel: &AtomicBool) -> Option<BigUint> {
    if !valid_config(n, config) {
        return None;
    }

    let (_, factor) = stage1_state(n, config.bound, config.base, cancel)?;

    factor
}

pub fn stage2(n: &BigUint, b1: u64, b2: u64, cancel: &AtomicBool) -> Option<BigUint> {
    stage2_with_base(n, b1, b2, 2, cancel)
}

fn stage2_with_base(
    n: &BigUint,
    b1: u64,
    b2: u64,
    base: u64,
    cancel: &AtomicBool,
) -> Option<BigUint> {
    if n <= &BigUint::from(3u8)
        || b1 < 2
        || b2 <= b1
        || b2 > MAX_BOUND
        || base < 2
        || cancel.load(Ordering::Relaxed)
    {
        return None;
    }

    let (x, factor) = stage1_state(n, b1, base, cancel)?;

    if let Some(factor) = factor {
        return Some(factor);
    }

    if x.is_one() || cancel.load(Ordering::Relaxed) {
        return None;
    }

    let candidates: Vec<u64> = sieve_primes(b2)
        .into_iter()
        .filter(|&prime| prime > b1)
        .collect();

    if cancel.load(Ordering::Relaxed) || candidates.is_empty() {
        return None;
    }

    let max_gap = candidates
        .windows(2)
        .map(|pair| (pair[1] - pair[0]) as usize)
        .max()
        .unwrap_or(0);
    let n_minus_one = n - BigUint::one();
    let mut powers = Vec::with_capacity(max_gap + 1);
    let mut power = BigUint::one();
    powers.push(power.clone());
    for _ in 0..max_gap {
        power = (&power * &x) % n;
        powers.push(power.clone());
    }

    let mut qx = x.modpow(&BigUint::from(candidates[0]), n);
    let mut previous = candidates[0];

    for &prime in &candidates {
        if cancel.load(Ordering::Relaxed) {
            return None;
        }

        if prime != previous {
            qx = (&qx * &powers[(prime - previous) as usize]) % n;
            previous = prime;
        }

        let value = if qx.is_zero() {
            n_minus_one.clone()
        } else {
            &qx - BigUint::one()
        };

        let gcd = value.gcd(n);

        if let Some(factor) = proper_factor(n, gcd.clone()) {
            return Some(factor);
        }
    }

    None
}

pub fn factor(n: &BigUint, config: &Config, cancel: &AtomicBool) -> Option<(BigUint, BigUint)> {
    if !valid_config(n, config) {
        return None;
    }

    let factor = stage1(n, config, cancel)?;

    verify_factor(n, &factor)
}

pub fn factor_with_stage2(
    n: &BigUint,
    config: &Config,
    b2: u64,
    cancel: &AtomicBool,
) -> Option<(BigUint, BigUint)> {
    if !valid_config(n, config) || b2 <= config.bound || b2 > MAX_BOUND {
        return None;
    }

    let factor = stage2_with_base(n, config.bound, b2, config.base, cancel)?;

    verify_factor(n, &factor)
}

fn verify_factor(n: &BigUint, factor: &BigUint) -> Option<(BigUint, BigUint)> {
    if factor <= &BigUint::one() || factor >= n {
        return None;
    }

    let cofactor = n / factor;

    if factor * &cofactor != *n {
        return None;
    }

    Some((factor.clone(), cofactor))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stage1_finds_factor() {
        let n = BigUint::from(611u32);
        let cancel = AtomicBool::new(false);
        let config = Config { bound: 20, base: 2 };

        let (p, q) = factor(&n, &config, &cancel).unwrap();

        assert_eq!(&p * &q, n);
        assert!(p > BigUint::one());
        assert!(q > BigUint::one());
    }

    #[test]
    fn configured_base_changes_stage1_state() {
        let n = BigUint::from(10403u32);
        let cancel = AtomicBool::new(false);

        let state_two = stage1_state(&n, 20, 2, &cancel).unwrap();
        let state_three = stage1_state(&n, 20, 3, &cancel).unwrap();

        assert_ne!(state_two.0, state_three.0);
    }

    #[test]
    fn stage2_finds_factor() {
        let n = BigUint::from(3127u32);
        let cancel = AtomicBool::new(false);

        let factor = stage2(&n, 10, 50, &cancel).unwrap();

        assert!(factor > BigUint::one());
        assert!(factor < n);
        assert_eq!(&n % &factor, BigUint::zero());
    }

    #[test]
    fn combined_stage_finds_factor_pair() {
        let n = BigUint::from(3127u32);
        let cancel = AtomicBool::new(false);
        let config = Config { bound: 10, base: 2 };

        let (p, q) = factor_with_stage2(&n, &config, 50, &cancel).unwrap();

        assert_eq!(&p * &q, n);
        assert!(p > BigUint::one());
        assert!(q > BigUint::one());
    }

    #[test]
    fn rejects_invalid_configuration() {
        let n = BigUint::from(3127u32);
        let cancel = AtomicBool::new(false);

        assert!(factor(&n, &Config { bound: 1, base: 2 }, &cancel).is_none());

        assert!(factor(&n, &Config { bound: 10, base: 1 }, &cancel).is_none());
    }

    #[test]
    fn rejects_invalid_stage2_bounds() {
        let n = BigUint::from(3127u32);
        let cancel = AtomicBool::new(false);

        assert!(stage2(&n, 10, 10, &cancel).is_none());
        assert!(stage2(&n, 10, 5, &cancel).is_none());
    }

    #[test]
    fn cancellation_is_respected() {
        let n = BigUint::from(3127u32);
        let cancel = AtomicBool::new(true);
        let config = Config { bound: 10, base: 2 };

        assert!(factor(&n, &config, &cancel).is_none());

        assert!(factor_with_stage2(&n, &config, 50, &cancel).is_none());
    }

    #[test]
    fn rejects_composite_factor_candidates() {
        let n = BigUint::from(3127u32);

        assert!(verify_factor(&n, &BigUint::one()).is_none());
        assert!(verify_factor(&n, &n).is_none());
        assert!(verify_factor(&n, &BigUint::from(10u8)).is_none());
    }

    fn reference_stage2(n: &BigUint, b1: u64, b2: u64, cancel: &AtomicBool) -> Option<BigUint> {
        let (x, factor) = stage1_state(n, b1, 2, cancel)?;
        if let Some(factor) = factor {
            return Some(factor);
        }
        if x.is_one() || cancel.load(Ordering::Relaxed) {
            return None;
        }

        let primes: Vec<u64> = sieve_primes(b2).into_iter().filter(|&p| p > b1).collect();

        if cancel.load(Ordering::Relaxed) || primes.is_empty() {
            return None;
        }

        for &prime in &primes {
            if cancel.load(Ordering::Relaxed) {
                return None;
            }

            let qx = x.modpow(&BigUint::from(prime), n);
            let value = if qx.is_zero() {
                n - BigUint::one()
            } else {
                &qx - BigUint::one()
            };
            let gcd = value.gcd(n);

            if let Some(factor) = proper_factor(n, gcd.clone()) {
                return Some(factor);
            }
        }

        None
    }

    fn p1_factor_pair(
        n: &BigUint,
        b1: u64,
        b2: u64,
        cancel: &AtomicBool,
    ) -> Option<(BigUint, BigUint)> {
        let f = stage2_with_base(n, b1, b2, 2, cancel)?;
        verify_factor(n, &f)
    }

    #[test]
    fn p1_stage2_gap_walk_matches_reference() {
        let cases: Vec<(u64, u64, u64)> =
            vec![(3127, 10, 50), (1_050_589, 100, 1_000), (611, 3, 20)];
        let cancel = AtomicBool::new(false);

        for (n_val, b1, b2) in cases {
            let n = BigUint::from(n_val);
            let gap_walk = stage2_with_base(&n, b1, b2, 2, &cancel);
            let reference = reference_stage2(&n, b1, b2, &cancel);
            assert_eq!(
                gap_walk.is_some(),
                reference.is_some(),
                "mismatch for n={n_val}, b1={b1}, b2={b2}"
            );
            if let (Some(f), Some(r)) = (gap_walk, reference) {
                assert_eq!(f, r, "different factors for n={n_val}");
                assert!(f > BigUint::one() && f < n);
                assert_eq!(&n % &f, BigUint::zero());
            }
        }
    }

    #[test]
    fn p1_stage2_rejects_prime_input() {
        let n = BigUint::from(1_000_003u64);
        let cancel = AtomicBool::new(false);
        assert!(
            p1_factor_pair(&n, 100, 1_000, &cancel).is_none(),
            "prime input must not yield a factor"
        );
    }

    #[test]
    fn p1_stage2_batch_boundaries() {
        let cancel = AtomicBool::new(false);

        let n = BigUint::from(1_050_589u64);
        assert!(stage2_with_base(&n, 100, 102, 2, &cancel).is_none());

        let f = stage2_with_base(&n, 100, 110, 2, &cancel).unwrap();
        assert!(f > BigUint::one() && f < n);
        assert_eq!(&n % &f, BigUint::zero());

        let f = stage2_with_base(&n, 100, 510, 2, &cancel).unwrap();
        assert!(f > BigUint::one() && f < n);
        assert_eq!(&n % &f, BigUint::zero());

        let prime_n = BigUint::from(1_000_003u64);
        assert!(stage2_with_base(&prime_n, 100, 461, 2, &cancel).is_none());
        assert!(stage2_with_base(&prime_n, 100, 463, 2, &cancel).is_none());
    }
}
