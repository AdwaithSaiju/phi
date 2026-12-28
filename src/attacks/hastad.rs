use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{One, Zero};

use crate::math::integer_root::exact_nth_root;

/// Recover the broadcast message by CRT and exact e-th root.
///
/// Fewer than `e` moduli can suffice when m^e is below the product of the
/// moduli (the combined CRT value then equals m^e exactly). The final
/// re-encryption check against every modulus guards all other cases, so
/// no minimum-count gate is applied.
pub fn recover(ciphertexts: &[BigUint], moduli: &[BigUint], e: u32) -> Option<BigUint> {
    if e < 2 || ciphertexts.len() != moduli.len() || ciphertexts.is_empty() {
        return None;
    }

    if moduli.iter().any(|n| n <= &BigUint::one()) {
        return None;
    }

    for i in 0..moduli.len() {
        for j in (i + 1)..moduli.len() {
            if !moduli[i].gcd(&moduli[j]).is_one() {
                return None;
            }
        }
    }

    let mut result = BigUint::zero();
    let mut product = BigUint::one();

    for (c, n) in ciphertexts.iter().zip(moduli) {
        if c >= n {
            return None;
        }

        let inverse = mod_inverse(&(&product % n), n)?;

        let adjustment = ((c + n - (&result % n)) % n * inverse) % n;

        result += &product * adjustment;
        product *= n;
        result %= &product;
    }

    let message = exact_nth_root(&result, e)?;

    for (c, n) in ciphertexts.iter().zip(moduli) {
        if message.modpow(&BigUint::from(e), n) != *c {
            return None;
        }
    }

    Some(message)
}

fn mod_inverse(a: &BigUint, modulus: &BigUint) -> Option<BigUint> {
    if modulus.is_zero() {
        return None;
    }

    let a = BigInt::from(a.clone());
    let m = BigInt::from(modulus.clone());

    let egcd = a.extended_gcd(&m);

    if !egcd.gcd.is_one() {
        return None;
    }

    egcd.x.mod_floor(&m).to_biguint()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_invalid_inputs() {
        assert!(recover(&[], &[], 3).is_none());
        assert!(recover(&[BigUint::from(1u8)], &[BigUint::from(1u8)], 3).is_none());

        assert!(
            recover(
                &[BigUint::from(1u8), BigUint::from(2u8)],
                &[BigUint::from(3u8), BigUint::from(4u8)],
                3
            )
            .is_none()
        );

        assert!(recover(&[BigUint::from(100u8)], &[BigUint::from(10u8)], 2).is_none());
    }

    #[test]
    fn recovers_message_from_broadcast() {
        let n1 = BigUint::from(101u64) * BigUint::from(103u64);
        let n2 = BigUint::from(107u64) * BigUint::from(109u64);
        let n3 = BigUint::from(113u64) * BigUint::from(127u64);
        let m = BigUint::from(50u64);
        let c1 = m.modpow(&BigUint::from(3u32), &n1);
        let c2 = m.modpow(&BigUint::from(3u32), &n2);
        let c3 = m.modpow(&BigUint::from(3u32), &n3);

        let recovered = recover(
            &[c1.clone(), c2.clone(), c3.clone()],
            &[n1.clone(), n2.clone(), n3.clone()],
            3,
        )
        .expect("Hastad should recover");
        assert_eq!(recovered, m);
        assert_eq!(recovered.modpow(&BigUint::from(3u32), &n1), c1);
        assert_eq!(recovered.modpow(&BigUint::from(3u32), &n2), c2);
        assert_eq!(recovered.modpow(&BigUint::from(3u32), &n3), c3);
    }

    #[test]
    fn fewer_than_e_moduli_suffice_when_message_small() {
        // Regression: 2 moduli with e=3 suffice when m^3 < n1*n2; CRT + exact root recovers m.
        let n1 = BigUint::from(101u64) * BigUint::from(103u64);
        let n2 = BigUint::from(107u64) * BigUint::from(109u64);
        let m = BigUint::from(50u64);
        let c1 = m.modpow(&BigUint::from(3u32), &n1);
        let c2 = m.modpow(&BigUint::from(3u32), &n2);
        let recovered = recover(&[c1, c2], &[n1, n2], 3).expect("should recover with 2 moduli");
        assert_eq!(recovered, m);
    }

    #[test]
    fn non_coprime_moduli_return_none() {
        let n = BigUint::from(101u64) * BigUint::from(103u64);
        let c = BigUint::from(50u64).modpow(&BigUint::from(3u32), &n);

        assert!(recover(&[c.clone(), c.clone()], &[n.clone(), n.clone()], 3).is_none());
    }

    #[test]
    fn wrong_root_returns_none() {
        let n1 = BigUint::from(101u64) * BigUint::from(103u64);
        let n2 = BigUint::from(107u64) * BigUint::from(109u64);
        let c1 = BigUint::from(7u64);
        let c2 = BigUint::from(11u64);
        assert!(recover(&[c1.clone(), c2.clone()], &[n1.clone(), n2.clone()], 3).is_none());
    }
}
