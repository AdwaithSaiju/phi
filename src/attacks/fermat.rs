use std::sync::atomic::{AtomicBool, Ordering};

use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::One;

pub fn factor(n: &BigUint, max_iterations: u64, cancel: &AtomicBool) -> Option<(BigUint, BigUint)> {
    if n <= &BigUint::from(3u8) {
        return None;
    }

    if n.is_even() {
        return Some((2u8.into(), n >> 1));
    }

    let mut a = n.sqrt();
    let mut a2 = &a * &a;

    if a2 == *n {
        return Some((a.clone(), a));
    }

    a += 1u8;
    a2 = &a * &a;

    let mut b2 = a2 - n;
    let mut step = (&a << 1) + 1u8;

    for _i in 0..max_iterations {
        if cancel.load(Ordering::Relaxed) {
            return None;
        }

        let b = b2.sqrt();

        if &b * &b == b2 {
            let p = &a - &b;

            if p > BigUint::one() {
                let q = &a + &b;

                if &p * &q == *n {
                    return Some((p, q));
                }
            }
        }

        b2 += &step;
        step += 2u8;
        a += 1u8;
    }

    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicBool;

    #[test]
    fn rejects_trivial_inputs() {
        let cancel = AtomicBool::new(false);
        assert!(factor(&BigUint::from(0u8), 1000, &cancel).is_none());
        assert!(factor(&BigUint::from(1u8), 1000, &cancel).is_none());
        assert!(factor(&BigUint::from(2u8), 1000, &cancel).is_none());
        assert!(factor(&BigUint::from(3u8), 1000, &cancel).is_none());
    }

    #[test]
    fn factors_even_number() {
        let cancel = AtomicBool::new(false);
        assert_eq!(
            factor(&BigUint::from(2u64 * 3u64), 1000, &cancel),
            Some((2u8.into(), 3u8.into()))
        );
        assert_eq!(
            factor(&BigUint::from(2u64 * 1_000_003u64), 1000, &cancel),
            Some((2u8.into(), BigUint::from(1_000_003u64)))
        );
    }

    #[test]
    fn factors_perfect_square() {
        let cancel = AtomicBool::new(false);
        let n = BigUint::from(101u64) * BigUint::from(101u64);
        assert_eq!(
            factor(&n, 1000, &cancel),
            Some((BigUint::from(101u64), BigUint::from(101u64)))
        );
    }

    #[test]
    fn factors_close_primes() {
        let cancel = AtomicBool::new(false);
        let n = BigUint::from(1009u64) * BigUint::from(1013u64);
        let result = factor(&n, 100_000, &cancel).expect("should factor close primes");
        assert!(result.0 > BigUint::one() && result.1 > BigUint::one());
        assert_eq!(&result.0 * &result.1, n);
    }

    #[test]
    fn zero_iterations_returns_none() {
        let cancel = AtomicBool::new(false);
        let n = BigUint::from(1009u64) * BigUint::from(1013u64);
        assert!(factor(&n, 0, &cancel).is_none());
    }

    #[test]
    fn distant_primes_return_none_within_budget() {
        let cancel = AtomicBool::new(false);
        let n = BigUint::from(3u64) * BigUint::from(1_000_003u64);
        assert!(factor(&n, 100, &cancel).is_none());
    }

    #[test]
    fn cancellation_stops_immediately() {
        let cancel = AtomicBool::new(true);
        let n = BigUint::from(1009u64) * BigUint::from(1013u64);
        assert!(factor(&n, 100_000, &cancel).is_none());
    }
}
