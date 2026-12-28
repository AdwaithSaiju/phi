use num_bigint::BigUint;
use num_traits::{One, ToPrimitive};

use crate::math::integer_root::exact_nth_root;

/// Recover an unpadded plaintext when `m^e < n` so the ciphertext is an
/// exact e-th power. Exponents are restricted to 2..=17: practical
/// low-exponent challenges use small e, and the cap keeps the exact-root
/// computation in a predictable range. Larger exponents are rejected.
pub fn recover(n: &BigUint, e: &BigUint, c: &BigUint) -> Option<BigUint> {
    if n <= &BigUint::one() || c >= n {
        return None;
    }

    let e_u32: u32 = match e.to_u32() {
        Some(value) if (2..=17).contains(&value) => value,
        _ => return None,
    };

    let m = exact_nth_root(c, e_u32)?;

    if m.modpow(e, n) == *c { Some(m) } else { None }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recovers_unpadded_small_message() {
        let n = BigUint::from(101u64) * BigUint::from(103u64);
        let e = BigUint::from(3u64);
        let c = BigUint::from(10u64).modpow(&e, &n);

        let recovered = recover(&n, &e, &c).expect("low exponent should recover");
        assert_eq!(recovered, BigUint::from(10u64));
    }

    #[test]
    fn wrapped_message_returns_none() {
        let n = BigUint::from(101u64) * BigUint::from(103u64);
        let e = BigUint::from(3u64);
        let c = BigUint::from(100u64).modpow(&e, &n);

        assert!(recover(&n, &e, &c).is_none());
    }

    #[test]
    fn rejects_invalid_inputs() {
        let n = BigUint::from(101u64) * BigUint::from(103u64);
        let c = BigUint::from(50u64);

        assert!(recover(&BigUint::one(), &BigUint::from(3u64), &c).is_none());

        assert!(recover(&n, &BigUint::from(3u64), &n).is_none());

        assert!(recover(&n, &BigUint::one(), &c).is_none());

        assert!(recover(&n, &BigUint::from(19u64), &c).is_none());

        assert!(recover(&n, &BigUint::from(u64::MAX), &c).is_none());
    }
}
