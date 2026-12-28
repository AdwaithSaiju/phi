use std::sync::atomic::{AtomicBool, Ordering};

use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{One, Zero};
use rand::{RngCore, thread_rng};

const DEFAULT_BATCH_SIZE: u64 = 128;
const DEFAULT_MAX_RESTARTS: u32 = 8;
const DEFAULT_RECOVERY_BUDGET: u64 = 128;

pub struct Config {
    pub max_iterations: u64,
    pub batch_size: u64,
    pub max_restarts: u32,
    pub recovery_budget: u64,

    pub deterministic: bool,
}

impl Default for Config {
    fn default() -> Self {
        Self {
            max_iterations: 1_000_000,
            batch_size: DEFAULT_BATCH_SIZE,
            max_restarts: DEFAULT_MAX_RESTARTS,
            recovery_budget: DEFAULT_RECOVERY_BUDGET,
            deterministic: false,
        }
    }
}

fn iterate(x: &BigUint, c: &BigUint, n: &BigUint) -> BigUint {
    (x * x + c) % n
}

fn random_below<R: RngCore>(rng: &mut R, limit: &BigUint) -> BigUint {
    let bytes_len = limit.to_bytes_be().len();
    let mut bytes = vec![0u8; bytes_len];
    rng.fill_bytes(&mut bytes);
    BigUint::from_bytes_be(&bytes) % limit
}

fn valid_factor(n: &BigUint, d: &BigUint) -> Option<(BigUint, BigUint)> {
    let one = BigUint::one();
    if d <= &one || d >= n {
        return None;
    }
    let other = n / d;
    if d * &other == *n {
        Some((d.clone(), other))
    } else {
        None
    }
}

fn brent(
    n: &BigUint,
    mut y: BigUint,
    c: &BigUint,
    batch_size: u64,
    max_iterations: u64,
    recovery_budget: u64,
    cancel: &AtomicBool,
) -> Option<BigUint> {
    let one = BigUint::one();
    let mut g = one.clone();
    let mut x = BigUint::default();
    let mut ys = BigUint::default();
    let mut r = 1u64;
    let mut iterations = 0u64;

    while g == one && iterations < max_iterations {
        if cancel.load(Ordering::Relaxed) {
            return None;
        }

        x = y.clone();

        for _ in 0..r.min(max_iterations - iterations) {
            y = iterate(&y, c, n);
            iterations += 1;
        }

        let mut k = 0u64;
        while k < r && g == one && iterations < max_iterations {
            ys = y.clone();
            let count = batch_size.min(r - k).min(max_iterations - iterations);

            let mut q = one.clone();
            for _ in 0..count {
                y = iterate(&y, c, n);
                let diff = if x >= y { &x - &y } else { &y - &x };
                q = (q * diff) % n;
                iterations += 1;
            }

            g = q.gcd(n);
            k += count;

            if cancel.load(Ordering::Relaxed) {
                return None;
            }
        }

        r = r.saturating_mul(2);
        if r == u64::MAX {
            break;
        }
    }

    if g == *n {
        for _ in 0..recovery_budget {
            if iterations >= max_iterations || cancel.load(Ordering::Relaxed) {
                return None;
            }
            ys = iterate(&ys, c, n);
            iterations += 1;
            let diff = if x >= ys { &x - &ys } else { &ys - &x };
            g = diff.gcd(n);
            if g > one {
                break;
            }
        }
    }

    if g > one && g < *n { Some(g) } else { None }
}

pub fn factor_with_config(
    n: &BigUint,
    config: &Config,
    cancel: &AtomicBool,
) -> Option<(BigUint, BigUint)> {
    if n <= &BigUint::from(3u8) {
        return None;
    }

    if n.is_even() {
        return valid_factor(n, &BigUint::from(2u8));
    }

    if config.max_iterations == 0 {
        return None;
    }

    let one = BigUint::one();
    let two = BigUint::from(2u8);
    let n_minus_two = n - &two;
    let n_minus_one = n - &one;

    let mut rng = thread_rng();
    let mut remaining = config.max_iterations;

    for attempt in 0..config.max_restarts {
        if remaining == 0 || cancel.load(Ordering::Relaxed) {
            break;
        }

        let y = if config.deterministic {
            BigUint::from(2u64 + attempt as u64) % n
        } else {
            random_below(&mut rng, &n_minus_two) + BigUint::from(2u64)
        };

        let c = if config.deterministic {
            BigUint::from(1u64 + 2 * attempt as u64) % n
        } else {
            random_below(&mut rng, &n_minus_one) + BigUint::from(1u64)
        };

        if y.is_zero() || y.is_one() || c.is_zero() {
            continue;
        }

        let attempts_left = (config.max_restarts - attempt) as u64;
        let budget = remaining.div_ceil(attempts_left).max(1);
        remaining -= budget;

        // Backtracking must search the whole batch where product collapsed to 0 mod n.
        let recovery_budget = config.recovery_budget.max(config.batch_size.max(1));
        if let Some(p) = brent(
            n,
            y,
            &c,
            config.batch_size.max(1),
            budget,
            recovery_budget,
            cancel,
        ) && let Some(factors) = valid_factor(n, &p)
        {
            return Some(factors);
        }
    }

    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_traits::One;
    use std::sync::atomic::AtomicBool;

    fn semiprime(p: u64, q: u64) -> BigUint {
        BigUint::from(p) * BigUint::from(q)
    }

    fn factor(n: &BigUint, max_iterations: u64) -> Option<(BigUint, BigUint)> {
        let cancel = AtomicBool::new(false);
        factor_with_config(
            n,
            &Config {
                max_iterations,
                deterministic: true,
                ..Config::default()
            },
            &cancel,
        )
    }

    #[test]
    fn rejects_trivial_inputs() {
        assert!(factor(&BigUint::from(0u8), 1000).is_none());
        assert!(factor(&BigUint::from(1u8), 1000).is_none());
        assert!(factor(&BigUint::from(2u8), 1000).is_none());
        assert!(factor(&BigUint::from(3u8), 1000).is_none());

        assert!(factor(&BigUint::from(9u8), 0).is_none());

        let c = AtomicBool::new(true);
        assert!(factor_with_config(&BigUint::from(9u8), &Config::default(), &c).is_none());
    }

    #[test]
    fn factors_even_number() {
        assert_eq!(
            factor(&BigUint::from(2u8 * 3u8), 1000),
            Some((2u8.into(), 3u8.into()))
        );
        assert_eq!(
            factor(&BigUint::from(2u64 * 1_000_003u64), 1000),
            Some((2u8.into(), BigUint::from(1_000_003u64)))
        );
    }

    #[test]
    fn factors_small_semiprime() {
        let n = semiprime(101, 103);
        let result = factor(&n, 100_000).expect("should factor 101*103");
        assert!(result.0 > BigUint::one());
        assert_eq!(result.0 * &result.1, n);
    }

    #[test]
    fn deterministic_mode_is_reproducible() {
        let n = semiprime(7919, 104729);
        let cancel = AtomicBool::new(false);
        let cfg = Config {
            deterministic: true,
            ..Config::default()
        };
        let r1 = factor_with_config(&n, &cfg, &cancel).expect("deterministic factor");
        let r2 = factor_with_config(&n, &cfg, &cancel).expect("deterministic factor");
        assert_eq!(r1, r2);
        assert_eq!(r1.0 * &r1.1, n);
    }

    #[test]
    fn prime_input_returns_none() {
        let n = BigUint::from(1_000_003u64);
        assert!(factor(&n, 1_000_000).is_none());
    }

    #[test]
    fn small_recovery_budget_still_searches_full_batch() {
        // Regression: small recovery budget could miss colliding step; clamped to at least batch size.
        let cancel = AtomicBool::new(false);
        for (p, q) in [(101u64, 103u64), (1009, 1013), (7919, 104729)] {
            let n = semiprime(p, q);
            let result = factor_with_config(
                &n,
                &Config {
                    max_iterations: 1_000_000,
                    batch_size: 256,
                    recovery_budget: 1,
                    deterministic: true,
                    ..Config::default()
                },
                &cancel,
            )
            .unwrap_or_else(|| panic!("should factor {p}*{q}"));
            assert_eq!(&result.0 * &result.1, n);
        }
    }

    #[test]
    fn cancellation_stops_brent() {
        let cancel = AtomicBool::new(true);
        let n = semiprime(101, 103);
        assert!(
            factor_with_config(
                &n,
                &Config {
                    deterministic: true,
                    ..Config::default()
                },
                &cancel
            )
            .is_none()
        );
    }
}
