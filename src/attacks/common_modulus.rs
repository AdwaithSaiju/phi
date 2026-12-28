use num_bigint::{BigInt, BigUint, Sign};
use num_integer::Integer;
use num_traits::One;

pub fn recover(
    n: &BigUint,
    e1: &BigUint,
    c1: &BigUint,
    e2: &BigUint,
    c2: &BigUint,
) -> Option<BigUint> {
    if n <= &BigUint::one() || e1 <= &BigUint::one() || e2 <= &BigUint::one() {
        return None;
    }

    if c1 >= n || c2 >= n {
        return None;
    }

    let egcd = BigInt::from_biguint(Sign::Plus, e1.clone())
        .extended_gcd(&BigInt::from_biguint(Sign::Plus, e2.clone()));

    if !egcd.gcd.is_one() {
        return None;
    }

    let a = egcd.x;
    let b = egcd.y;

    let part1 = signed_modpow(c1, &a, n)?;
    let part2 = signed_modpow(c2, &b, n)?;

    let m = (part1 * part2) % n;

    if m.modpow(e1, n) == *c1 && m.modpow(e2, n) == *c2 {
        Some(m)
    } else {
        None
    }
}

fn signed_modpow(base: &BigUint, exponent: &BigInt, modulus: &BigUint) -> Option<BigUint> {
    if exponent.sign() != Sign::Minus {
        let exp = exponent.to_biguint()?;
        return Some(base.modpow(&exp, modulus));
    }

    let inverse = mod_inverse(base, modulus)?;
    let exp = (-exponent).to_biguint()?;

    Some(inverse.modpow(&exp, modulus))
}

fn mod_inverse(a: &BigUint, modulus: &BigUint) -> Option<BigUint> {
    let a = BigInt::from_biguint(Sign::Plus, a.clone());
    let m = BigInt::from_biguint(Sign::Plus, modulus.clone());

    let egcd = a.extended_gcd(&m);

    if !egcd.gcd.is_one() {
        return None;
    }

    egcd.x.mod_floor(&m).to_biguint()
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_traits::Zero;

    #[test]
    fn rejects_invalid_inputs() {
        assert!(
            recover(
                &BigUint::one(),
                &BigUint::one(),
                &BigUint::zero(),
                &BigUint::one(),
                &BigUint::zero()
            )
            .is_none()
        );
        assert!(
            recover(
                &BigUint::from(15u8),
                &BigUint::one(),
                &BigUint::from(2u8),
                &BigUint::from(3u8),
                &BigUint::from(8u8),
            )
            .is_none()
        );

        assert!(
            recover(
                &BigUint::from(10u64),
                &BigUint::from(3u64),
                &BigUint::from(100u64),
                &BigUint::from(5u64),
                &BigUint::from(50u64)
            )
            .is_none()
        );
    }

    #[test]
    fn recovers_message_from_common_modulus() {
        let n = BigUint::from(101u64) * BigUint::from(103u64);
        let m = BigUint::from(50u64);
        let c1 = m.modpow(&BigUint::from(3u32), &n);
        let c2 = m.modpow(&BigUint::from(5u32), &n);

        let recovered = recover(&n, &BigUint::from(3u64), &c1, &BigUint::from(5u64), &c2)
            .expect("common modulus should recover");
        assert_eq!(recovered, m);
    }

    #[test]
    fn non_coprime_exponents_return_none() {
        let n = BigUint::from(101u64) * BigUint::from(103u64);
        let m = BigUint::from(50u64);
        let c1 = m.modpow(&BigUint::from(3u32), &n);
        let c2 = m.modpow(&BigUint::from(6u32), &n);
        assert!(recover(&n, &BigUint::from(3u64), &c1, &BigUint::from(6u64), &c2).is_none());
    }

    #[test]
    fn mismatched_ciphertexts_return_none() {
        let n = BigUint::from(101u64) * BigUint::from(103u64);
        let c1 = BigUint::from(50u64).modpow(&BigUint::from(3u32), &n);
        let c2 = BigUint::from(51u64).modpow(&BigUint::from(5u32), &n);
        assert!(recover(&n, &BigUint::from(3u64), &c1, &BigUint::from(5u64), &c2).is_none());
    }
}
