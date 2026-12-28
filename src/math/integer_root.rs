use num_bigint::BigUint;
use num_traits::{One, Zero};
use std::sync::atomic::{AtomicBool, Ordering};

pub fn nth_root(n: &BigUint, exponent: u32) -> Option<BigUint> {
    if exponent == 0 {
        return None;
    }

    if exponent == 1 || n.is_zero() || n.is_one() {
        return Some(n.clone());
    }

    let bits = n.bits();
    if u64::from(exponent) > bits {
        return Some(BigUint::one());
    }
    let shift = bits.div_ceil(exponent as u64) as usize;

    let mut x = BigUint::one() << shift;

    loop {
        let divisor = x.pow(exponent - 1);
        let next = ((&x * (exponent - 1u32)) + n / &divisor) / exponent;

        if next >= x {
            return Some(x);
        }

        x = next;
    }
}

pub fn exact_nth_root(n: &BigUint, exponent: u32) -> Option<BigUint> {
    let root = nth_root(n, exponent)?;

    if root.pow(exponent) == *n {
        Some(root)
    } else {
        None
    }
}

pub fn perfect_power(n: &BigUint) -> Option<(BigUint, u32)> {
    perfect_power_with_cancel(n, None)
}

fn is_small_prime(n: u32) -> bool {
    if n < 2 {
        return false;
    }
    if n == 2 || n == 3 {
        return true;
    }
    if n.is_multiple_of(2) || n.is_multiple_of(3) {
        return false;
    }
    let mut i = 5u32;
    while i <= n / i {
        if n.is_multiple_of(i) || n.is_multiple_of(i + 2) {
            return false;
        }
        i += 6;
    }
    true
}

/// Like [`perfect_power`], but returns `None` immediately when `cancel`
/// becomes set between exponent trials.
///
/// Only prime exponents need to be checked; when a root is found, it is
/// recursively reduced so the largest possible exponent is returned.
pub fn perfect_power_with_cancel(
    n: &BigUint,
    cancel: Option<&AtomicBool>,
) -> Option<(BigUint, u32)> {
    if n < &BigUint::from(4u8) {
        return None;
    }

    let max_exp = n.bits() as u32;
    let mut base = n.clone();
    let mut total_exp = 1u32;

    let mut exp = 2u32;
    while exp <= max_exp {
        if cancel.is_some_and(|c| c.load(Ordering::Relaxed)) {
            return None;
        }
        if !is_small_prime(exp) {
            exp += 1;
            continue;
        }
        if exp > base.bits() as u32 {
            break;
        }
        while let Some(root) = exact_nth_root(&base, exp) {
            base = root;
            total_exp *= exp;
            if cancel.is_some_and(|c| c.load(Ordering::Relaxed)) {
                return None;
            }
        }
        exp += 1;
    }

    if total_exp > 1 {
        Some((base, total_exp))
    } else {
        None
    }
}

pub fn is_perfect_power(n: &BigUint) -> bool {
    perfect_power(n).is_some()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_zero_exponent() {
        assert!(nth_root(&BigUint::from(8u8), 0).is_none());
    }

    #[test]
    fn huge_exponent_returns_floor_root_without_large_intermediates() {
        assert_eq!(
            nth_root(&BigUint::from(2u8), u32::MAX),
            Some(BigUint::one())
        );
        assert!(exact_nth_root(&BigUint::from(2u8), u32::MAX).is_none());
    }

    #[test]
    fn nth_root_matches_floor() {
        assert_eq!(
            nth_root(&BigUint::from(100u64), 3),
            Some(BigUint::from(4u64))
        );
        assert_eq!(
            nth_root(&BigUint::from(1000u64), 3),
            Some(BigUint::from(10u64))
        );
        assert_eq!(
            nth_root(&BigUint::from(1000u64), 2),
            Some(BigUint::from(31u64))
        );
    }

    #[test]
    fn exact_nth_root_detects_perfect_powers() {
        assert_eq!(
            exact_nth_root(&BigUint::from(1000u64), 3),
            Some(BigUint::from(10u64))
        );
        assert_eq!(
            exact_nth_root(&BigUint::from(1024u64), 10),
            Some(BigUint::from(2u64))
        );
        assert_eq!(exact_nth_root(&BigUint::from(100u64), 3), None);
    }

    #[test]
    fn edge_cases() {
        assert_eq!(nth_root(&BigUint::zero(), 5), Some(BigUint::zero()));
        assert_eq!(nth_root(&BigUint::one(), 5), Some(BigUint::one()));
        assert_eq!(nth_root(&BigUint::from(8u8), 1), Some(BigUint::from(8u8)));
        assert_eq!(exact_nth_root(&BigUint::zero(), 5), Some(BigUint::zero()));
        assert_eq!(exact_nth_root(&BigUint::one(), 5), Some(BigUint::one()));
    }

    #[test]
    fn perfect_power_detects_squares() {
        assert_eq!(
            perfect_power(&BigUint::from(36u64)),
            Some((BigUint::from(6u64), 2u32))
        );
        assert_eq!(
            perfect_power(&BigUint::from(100u64)),
            Some((BigUint::from(10u64), 2u32))
        );
    }

    #[test]
    fn perfect_power_detects_cubes() {
        assert_eq!(
            perfect_power(&BigUint::from(27u64)),
            Some((BigUint::from(3u64), 3u32))
        );
        assert_eq!(
            perfect_power(&BigUint::from(1000u64)),
            Some((BigUint::from(10u64), 3u32))
        );
    }

    #[test]
    fn perfect_power_detects_higher_powers() {
        assert_eq!(
            perfect_power(&BigUint::from(64u64)),
            Some((BigUint::from(2u64), 6u32))
        );

        assert_eq!(
            perfect_power(&BigUint::from(729u64)),
            Some((BigUint::from(3u64), 6u32))
        );

        assert_eq!(
            perfect_power(&BigUint::from(1024u64)),
            Some((BigUint::from(2u64), 10u32))
        );
    }

    #[test]
    fn perfect_power_verifies_base_power_equals_n() {
        for n in [
            4u64, 8, 9, 16, 25, 27, 32, 36, 49, 64, 81, 100, 121, 125, 128, 144, 169, 196, 216, 225,
        ] {
            let n = BigUint::from(n);
            let (base, exp) = perfect_power(&n).expect("should be a perfect power");
            assert_eq!(base.pow(exp), n, "base^{} should equal {}", exp, n);
        }
    }

    #[test]
    fn perfect_power_rejects_non_powers() {
        assert!(perfect_power(&BigUint::from(2u64)).is_none());
        assert!(perfect_power(&BigUint::from(3u64)).is_none());
        assert!(perfect_power(&BigUint::from(5u64)).is_none());
        assert!(perfect_power(&BigUint::from(6u64)).is_none());
        assert!(perfect_power(&BigUint::from(10u64)).is_none());
        assert!(perfect_power(&BigUint::from(15u64)).is_none());
        assert!(perfect_power(&BigUint::from(1000003u64)).is_none());
    }

    #[test]
    fn perfect_power_rejects_small_values() {
        assert!(perfect_power(&BigUint::zero()).is_none());
        assert!(perfect_power(&BigUint::one()).is_none());
        assert!(perfect_power(&BigUint::from(2u8)).is_none());
        assert!(perfect_power(&BigUint::from(3u8)).is_none());
    }

    #[test]
    fn is_perfect_power_matches() {
        assert!(is_perfect_power(&BigUint::from(16u64)));
        assert!(is_perfect_power(&BigUint::from(64u64)));
        assert!(!is_perfect_power(&BigUint::from(17u64)));
        assert!(!is_perfect_power(&BigUint::from(0u8)));
        assert!(!is_perfect_power(&BigUint::from(1u8)));
    }
}
