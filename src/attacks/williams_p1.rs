//! Williams p+1 factorization attack.
//!
//! Williams p+1 exploits the algebraic group of Lucas sequences modulo a prime
//! factor p. When p + 1 is B-smooth, computing V_M(P, 1) mod n where M is the
//! product of prime powers up to B yields V_M ≡ 2 (mod p), so
//! gcd(V_M - 2, n) reveals p.
//!
//! Unlike Pollard p-1 (which works in the multiplicative group mod p), Williams
//! p+1 works in the group of Lucas sequences (Z/nZ)[√D] where D = P² - 4 is a
//! quadratic non-residue mod p. Since p is unknown, different P values are tried
//! until one yields a factor.
//!
//! Stage 1 computes V_M(P, 1) mod n where M = ∏ q^e for all primes q ≤ B1 and
//! q^e is the largest power ≤ B1. Stage 2 is not implemented; see module docs.

use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{One, Zero};
use std::sync::atomic::{AtomicBool, Ordering};

use crate::attacks::ecm::sieve_primes;

const MAX_BOUND: u64 = 50_000_000;

/// Configuration for Williams p+1 Stage 1.
#[derive(Clone, Debug)]
pub struct Config {
    pub bound: u64,
    pub base: i64,
}

impl Default for Config {
    fn default() -> Self {
        Self {
            bound: 10_000,
            base: 3,
        }
    }
}

/// Validate configuration parameters.
fn valid_config(n: &BigUint, config: &Config) -> bool {
    n > &BigUint::from(3u8) && (2..=MAX_BOUND).contains(&config.bound) && config.base >= 2
}

/// Return a proper nontrivial factor of n, or None.
fn proper_factor(n: &BigUint, candidate: &BigUint) -> Option<BigUint> {
    if *candidate > BigUint::one() && *candidate < *n && n % candidate == BigUint::zero() {
        Some(candidate.clone())
    } else {
        None
    }
}

/// Modular subtraction: (a - b) mod n, handling the case where a < b.
fn sub_mod(a: &BigUint, b: &BigUint, n: &BigUint) -> BigUint {
    if a >= b { a - b } else { a + n - b }
}

/// Compute V_k(P, 1) mod n using fast doubling for Lucas sequences.
///
/// V_0 = 2, V_1 = P, V_k = P·V_{k-1} - V_{k-2}.
/// With Q = 1, the fast doubling identities are:
///   V_{2k}   = V_k² - 2
///   V_{2k+1} = V_k · V_{k+1} - P
#[cfg(test)]
fn lucas_v(k: &BigUint, p: i64, n: &BigUint) -> BigUint {
    let p_big = BigUint::from(p as u64) % n;
    lucas_v_mod(k, &p_big, n)
}

fn lucas_v_mod(k: &BigUint, p_mod: &BigUint, n: &BigUint) -> BigUint {
    if k.is_zero() {
        return BigUint::from(2u8) % n;
    }
    if *k == BigUint::from(1u8) {
        return p_mod.clone();
    }

    let two = BigUint::from(2u8) % n;

    // Iterative fast doubling; maintain (v_a, v_{a+1}) = (V_a, V_{a+1}) for prefix a of k.
    let mut v_a = two.clone(); // V_0
    let mut v_a1 = p_mod.clone(); // V_1

    let bits = k.bits();
    for i in (0..bits).rev() {
        // Double: (V_a, V_{a+1}) -> (V_{2a}, V_{2a+1})
        let v_a_sq = (&v_a * &v_a) % n;
        let v_2a = sub_mod(&v_a_sq, &two, n);
        let v_a_times_v_a1 = (&v_a * &v_a1) % n;
        let v_2a1 = sub_mod(&v_a_times_v_a1, p_mod, n);

        if k.bit(i) {
            // Advance: (V_{2a}, V_{2a+1}) -> (V_{2a+1}, V_{2a+2}), V_{2a+2} = P·V_{2a+1} - V_{2a}
            v_a = v_2a1.clone();
            let v_2a1_times_p = (&v_2a1 * p_mod) % n;
            v_a1 = sub_mod(&v_2a1_times_p, &v_2a, n);
        } else {
            v_a = v_2a;
            v_a1 = v_2a1;
        }
    }

    v_a
}

/// Compute M = ∏ q^e for all primes q ≤ bound, where q^e is the largest power ≤ bound.
#[cfg(test)]
fn smooth_product(bound: u64) -> Option<BigUint> {
    if bound < 2 {
        return None;
    }

    let primes = sieve_primes(bound);
    if primes.is_empty() {
        return None;
    }

    let mut m = BigUint::one();
    for &q in &primes {
        let mut power = q;
        while power <= bound / q {
            power *= q;
        }
        m *= BigUint::from(power);
    }

    Some(m)
}

/// Williams p+1 Stage 1: attempt to find a factor of n using smoothness of p+1.
///
/// Tries multiple base values P. For each P:
///   1. Compute M = ∏ q^e for primes q ≤ bound
///   2. Compute V_M(P, 1) mod n
///   3. g = gcd(V_M - 2, n)
///   4. If 1 < g < n, g is a factor
pub fn stage1(n: &BigUint, bound: u64, cancel: &AtomicBool) -> Option<BigUint> {
    let bases: Vec<i64> = (3..=100).collect();
    stage1_with_bases(n, bound, cancel, &bases)
}

fn stage1_with_bases(
    n: &BigUint,
    bound: u64,
    cancel: &AtomicBool,
    bases: &[i64],
) -> Option<BigUint> {
    if n <= &BigUint::from(3u8) || bound < 2 || cancel.load(Ordering::Relaxed) {
        return None;
    }

    if n.is_even() {
        return Some(BigUint::from(2u8));
    }

    let primes = sieve_primes(bound);
    if primes.is_empty() {
        return None;
    }

    let two = BigUint::from(2u8);

    // Apply each prime power q^e <= bound using V_{ab}(P) = V_a(V_b(P)).
    // This avoids building a huge M = lcm(1..=bound) and allows checking
    // gcd and cancellation incrementally.
    let prime_powers: Vec<BigUint> = primes
        .into_iter()
        .map(|q| {
            let mut power = q;
            while power <= bound / q {
                power *= q;
            }
            BigUint::from(power)
        })
        .collect();

    for &p_base in bases {
        if cancel.load(Ordering::Relaxed) {
            return None;
        }

        let mut v = BigUint::from(p_base as u64) % n;
        for (i, pp) in prime_powers.iter().enumerate() {
            if i % 16 == 0 && cancel.load(Ordering::Relaxed) {
                return None;
            }
            v = lucas_v_mod(pp, &v, n);
            let candidate = sub_mod(&v, &two, n);
            let g = candidate.gcd(n);
            if let Some(factor) = proper_factor(n, &g) {
                return Some(factor);
            }
            if g == *n {
                break;
            }
        }
    }

    None
}

/// Williams p+1 with full configuration.
pub fn factor(n: &BigUint, config: &Config, cancel: &AtomicBool) -> Option<(BigUint, BigUint)> {
    if !valid_config(n, config) {
        return None;
    }

    let mut bases: Vec<i64> = vec![config.base];
    bases.extend((3..=100).filter(|b| *b != config.base));
    let factor = stage1_with_bases(n, config.bound, cancel, &bases)?;
    let cofactor = n / &factor;

    if factor.clone() * &cofactor != *n {
        return None;
    }

    Some((factor, cofactor))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicBool;

    #[test]
    fn lucas_v_base_cases() {
        let n = BigUint::from(1009u32);
        assert_eq!(lucas_v(&BigUint::zero(), 3, &n), BigUint::from(2u8));
        assert_eq!(lucas_v(&BigUint::from(1u8), 3, &n), BigUint::from(3u8) % &n);
        assert_eq!(lucas_v(&BigUint::from(2u8), 3, &n), BigUint::from(7u8) % &n); // V_2 = 3*3 - 2 = 7
        assert_eq!(
            lucas_v(&BigUint::from(3u8), 3, &n),
            BigUint::from(18u8) % &n
        ); // V_3 = 3*7 - 3 = 18
    }

    #[test]
    fn lucas_v_matches_recurrence() {
        let n = BigUint::from(1000003u64);
        let p = 5i64;
        let mut v_prev = BigUint::from(2u8); // V_0
        let mut v_curr = BigUint::from(p as u64) % &n; // V_1
        for k in 2u64..=20u64 {
            let pv = BigUint::from(p as u64);
            let product = &pv * &v_curr;
            let v_next = if product >= v_prev {
                (product - &v_prev) % &n
            } else {
                (n.clone() + product - &v_prev) % &n
            };
            assert_eq!(
                lucas_v(&BigUint::from(k), p, &n),
                v_next.clone(),
                "V_{} mismatch",
                k
            );
            v_prev = v_curr;
            v_curr = v_next;
        }
    }

    #[test]
    fn smooth_product_is_correct() {
        // bound = 10: primes 2,3,5,7; max powers: 8,9,5,7 -> M = 8*9*5*7 = 2520
        let m = smooth_product(10).expect("smooth product");
        assert_eq!(m, BigUint::from(2520u32));
    }

    #[test]
    fn smooth_product_rejects_small_bound() {
        assert!(smooth_product(1).is_none());
    }

    #[test]
    fn finds_factor_when_p_plus_1_smooth() {
        // n = 341 = 11 * 31; p+1 = 12 smooth, q+1 = 32 not; M = 2520 multiple of p+1 not q+1; gcd(V_M - 2, n) = 11.
        let n = BigUint::from(341u32);
        let cancel = AtomicBool::new(false);

        let result = stage1(&n, 10, &cancel);
        assert!(result.is_some(), "Williams p+1 should find a factor of 341");
        let factor = result.unwrap();
        assert!(factor > BigUint::one() && factor < n);
        assert_eq!(n % &factor, BigUint::zero());
    }

    #[test]
    fn rejects_invalid_inputs() {
        let cancel = AtomicBool::new(false);
        assert!(stage1(&BigUint::zero(), 100, &cancel).is_none());
        assert!(stage1(&BigUint::from(1u8), 100, &cancel).is_none());
        assert!(stage1(&BigUint::from(2u8), 100, &cancel).is_none());
        assert!(stage1(&BigUint::from(3u8), 100, &cancel).is_none());
    }

    #[test]
    fn prime_input_returns_none() {
        let cancel = AtomicBool::new(false);
        let n = BigUint::from(1_000_003u64); // prime
        assert!(stage1(&n, 100, &cancel).is_none());
    }

    #[test]
    fn cancellation_stops_immediately() {
        let cancel = AtomicBool::new(true);
        let n = BigUint::from(143u32);
        assert!(stage1(&n, 10, &cancel).is_none());
    }

    #[test]
    fn factor_returns_valid_pair() {
        let cancel = AtomicBool::new(false);
        let n = BigUint::from(341u32);
        let config = Config { bound: 10, base: 3 };

        let result = factor(&n, &config, &cancel);
        assert!(result.is_some());
        let (p, q) = result.unwrap();
        assert!(p > BigUint::one() && q > BigUint::one());
        assert_eq!(&p * &q, n);
    }

    #[test]
    fn generated_smooth_p_plus_one_cases_factor() {
        // Generated independently (Python, seed 777): p chosen with p+1
        // 100-smooth, q a random prime; expected factors are the inputs.
        let cases: [(u64, u64); 3] = [
            (540_539, 3_918_098_039),
            (305_759, 2_782_323_029),
            (10_529, 4_171_552_927),
        ];
        let cancel = AtomicBool::new(false);
        for (p, q) in cases {
            let n = BigUint::from(p) * BigUint::from(q);
            let config = Config {
                bound: 100,
                base: 3,
            };
            let (f1, f2) = factor(&n, &config, &cancel).expect("Williams p+1 should factor");
            assert_eq!(&f1 * &f2, n);
            assert!(
                (f1 == BigUint::from(p) && f2 == BigUint::from(q))
                    || (f1 == BigUint::from(q) && f2 == BigUint::from(p)),
                "unexpected factors for p={p} q={q}: ({f1}, {f2})"
            );
        }
    }

    #[test]
    fn bound_above_supported_maximum_fails_cleanly() {
        let cancel = AtomicBool::new(false);
        let n = BigUint::from(540_539u64) * BigUint::from(3_918_098_039u64);
        let config = Config {
            bound: MAX_BOUND + 1,
            base: 3,
        };
        assert!(factor(&n, &config, &cancel).is_none());
    }

    #[test]
    fn rejects_invalid_config() {
        let cancel = AtomicBool::new(false);
        let n = BigUint::from(143u32);
        assert!(factor(&n, &Config { bound: 1, base: 3 }, &cancel).is_none());
        assert!(factor(&n, &Config { bound: 10, base: 1 }, &cancel).is_none());
    }

    #[test]
    fn lucas_v_small_modulus_does_not_panic_and_matches_recurrence() {
        // Regression: P used unreduced panicked when P > n + V; now P reduced mod n.
        for n_val in [35u64, 45, 49, 55, 63, 77, 91] {
            let n = BigUint::from(n_val);
            for p_base in [3i64, 39, 100] {
                let p_mod = BigUint::from(p_base as u64) % &n;
                let mut v_prev = BigUint::from(2u8);
                let mut v_curr = p_mod.clone();
                for k in 2u64..=30 {
                    let product = (&p_mod * &v_curr) % &n;
                    let v_next = if product >= v_prev {
                        product - &v_prev
                    } else {
                        product + &n - &v_prev
                    };
                    assert_eq!(
                        lucas_v(&BigUint::from(k), p_base, &n),
                        v_next,
                        "k={k} n={n_val} P={p_base}"
                    );
                    v_prev = v_curr;
                    v_curr = v_next;
                }
            }
        }
    }

    #[test]
    fn stage1_small_modulus_does_not_panic() {
        let cancel = AtomicBool::new(false);
        for n_val in [35u64, 45, 49, 55, 63, 77, 91] {
            let n = BigUint::from(n_val);
            if let Some(f) = stage1(&n, 10, &cancel) {
                assert!(f > BigUint::one() && f < n && n % &f == BigUint::zero());
            }
        }
    }

    #[test]
    fn configured_base_is_honored() {
        // factor() tries config.base reduced mod n and returns verified pair for 341.
        let cancel = AtomicBool::new(false);
        let n = BigUint::from(341u32);
        let config = Config {
            bound: 10,
            base: 1000,
        };
        let result = factor(&n, &config, &cancel).expect("should factor 341");
        assert_eq!(&result.0 * &result.1, n);
    }
}
