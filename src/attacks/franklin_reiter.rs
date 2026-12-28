//! Franklin-Reiter related-message attack for exponent e = 3.
//!
//! The polynomial GCD is computed over Z/nZ, which is not a field when n
//! is composite: when a leading coefficient has no inverse modulo n the
//! GCD step can fail (returning `None`) even for genuine related-message
//! pairs. A returned message is always fully re-verified by
//! re-encryption, so failures are misses, never false plaintexts.
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{One, Zero};

fn mod_add(a: &BigUint, b: &BigUint, n: &BigUint) -> BigUint {
    (a + b) % n
}

fn mod_sub(a: &BigUint, b: &BigUint, n: &BigUint) -> BigUint {
    if a >= b { (a - b) % n } else { (a + n - b) % n }
}

fn mod_mul(a: &BigUint, b: &BigUint, n: &BigUint) -> BigUint {
    (a * b) % n
}

fn mod_inv(a: &BigUint, n: &BigUint) -> Option<BigUint> {
    if n <= &BigUint::one() {
        return None;
    }

    let value = BigInt::from(a % n);
    let modulus = BigInt::from(n.clone());
    let egcd = value.extended_gcd(&modulus);

    if !egcd.gcd.is_one() {
        return None;
    }

    egcd.x.mod_floor(&modulus).to_biguint()
}

fn trim(poly: &mut Vec<BigUint>) {
    while poly.len() > 1 && poly.last().is_some_and(Zero::is_zero) {
        poly.pop();
    }
    if poly.is_empty() {
        poly.push(BigUint::zero());
    }
}

#[derive(Clone, Debug)]
struct Poly {
    modulus: BigUint,
    coeffs: Vec<BigUint>,
}

impl Poly {
    fn new(modulus: &BigUint, mut coeffs: Vec<BigUint>) -> Self {
        for coefficient in &mut coeffs {
            *coefficient %= modulus;
        }

        trim(&mut coeffs);

        Self {
            modulus: modulus.clone(),
            coeffs,
        }
    }

    fn degree(&self) -> Option<usize> {
        if self.coeffs.len() == 1 && self.coeffs[0].is_zero() {
            None
        } else {
            Some(self.coeffs.len() - 1)
        }
    }

    fn is_zero(&self) -> bool {
        self.coeffs.len() == 1 && self.coeffs[0].is_zero()
    }
}

fn poly_rem(dividend: &Poly, divisor: &Poly) -> Option<Poly> {
    if divisor.is_zero() {
        return None;
    }

    let modulus = &dividend.modulus;
    if modulus != &divisor.modulus {
        return None;
    }

    let divisor_degree = divisor.degree()?;
    let inverse = mod_inv(divisor.coeffs.last()?, modulus)?;

    let mut remainder = dividend.coeffs.clone();
    trim(&mut remainder);

    while !(remainder.len() == 1 && remainder[0].is_zero()) && remainder.len() > divisor_degree {
        let remainder_degree = remainder.len() - 1;
        let degree_difference = remainder_degree - divisor_degree;
        let leading = remainder[remainder_degree].clone();
        let factor = mod_mul(&leading, &inverse, modulus);

        for (index, coefficient) in divisor.coeffs.iter().enumerate() {
            let product = mod_mul(&factor, coefficient, modulus);
            let target = degree_difference + index;
            remainder[target] = mod_sub(&remainder[target], &product, modulus);
        }

        trim(&mut remainder);
    }

    Some(Poly::new(modulus, remainder))
}

fn poly_gcd(mut a: Poly, mut b: Poly) -> Option<Poly> {
    if a.modulus != b.modulus {
        return None;
    }

    while !b.is_zero() {
        let remainder = poly_rem(&a, &b)?;
        a = b;
        b = remainder;
    }

    if a.is_zero() {
        return None;
    }

    let leading = a.coeffs.last()?;
    let inverse = mod_inv(leading, &a.modulus)?;

    let normalized = a
        .coeffs
        .iter()
        .map(|coefficient| mod_mul(coefficient, &inverse, &a.modulus))
        .collect();

    Some(Poly::new(&a.modulus, normalized))
}

pub fn franklin_reiter_e3(
    n: &BigUint,
    e: &BigUint,
    c1: &BigUint,
    c2: &BigUint,
    d: &BigUint,
) -> Option<BigUint> {
    if n <= &BigUint::from(3u8) || e != &BigUint::from(3u8) {
        return None;
    }

    if c1 >= n || c2 >= n {
        return None;
    }

    let d = d % n;
    let d2 = mod_mul(&d, &d, n);
    let d3 = mod_mul(&d2, &d, n);

    let three_d = mod_mul(&BigUint::from(3u8), &d, n);
    let three_d2 = mod_mul(&BigUint::from(3u8), &d2, n);

    let f = Poly::new(
        n,
        vec![
            mod_sub(&BigUint::zero(), c1, n),
            BigUint::zero(),
            BigUint::zero(),
            BigUint::one(),
        ],
    );

    let g = Poly::new(
        n,
        vec![mod_sub(&d3, c2, n), three_d2, three_d, BigUint::one()],
    );

    let gcd = poly_gcd(f, g)?;

    if gcd.degree() != Some(1) {
        return None;
    }

    let constant = &gcd.coeffs[0];
    let leading = &gcd.coeffs[1];
    let leading_inverse = mod_inv(leading, n)?;

    let message = mod_sub(&BigUint::zero(), &mod_mul(constant, &leading_inverse, n), n);

    let related_message = mod_add(&message, &d, n);

    if message.modpow(e, n) != *c1 {
        return None;
    }

    if related_message.modpow(e, n) != *c2 {
        return None;
    }

    Some(message)
}

pub fn franklin_reiter(
    n: &BigUint,
    e: u64,
    c1: &BigUint,
    c2: &BigUint,
    offset: &BigUint,
) -> Option<BigUint> {
    if e != 3 {
        return None;
    }

    franklin_reiter_e3(n, &BigUint::from(3u8), c1, c2, offset)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recovers_related_message() {
        let n = BigUint::from(10_403u32);
        let e = BigUint::from(3u8);
        let d = BigUint::from(7u8);
        let message = BigUint::from(42u8);

        let related = &message + &d;
        let c1 = message.modpow(&e, &n);
        let c2 = related.modpow(&e, &n);

        let recovered = franklin_reiter_e3(&n, &e, &c1, &c2, &d).unwrap();

        assert_eq!(recovered, message);
    }

    #[test]
    fn public_wrapper_recovers_exponent_three_message() {
        let n = BigUint::from(10_403u32);
        let offset = BigUint::from(7u8);
        let message = BigUint::from(42u8);
        let exponent = BigUint::from(3u8);
        let c1 = message.modpow(&exponent, &n);
        let c2 = (&message + &offset).modpow(&exponent, &n);

        assert_eq!(franklin_reiter(&n, 3, &c1, &c2, &offset), Some(message));
    }

    #[test]
    fn rejects_out_of_range_ciphertexts() {
        let n = BigUint::from(10_403u32);
        assert!(
            franklin_reiter_e3(
                &n,
                &BigUint::from(3u8),
                &n,
                &BigUint::one(),
                &BigUint::one(),
            )
            .is_none()
        );
    }

    #[test]
    fn rejects_unsupported_exponent() {
        let n = BigUint::from(10_403u32);
        let e = BigUint::from(5u8);

        assert!(
            franklin_reiter_e3(
                &n,
                &e,
                &BigUint::one(),
                &BigUint::from(2u8),
                &BigUint::from(7u8),
            )
            .is_none()
        );
    }

    #[test]
    fn rejects_inconsistent_second_ciphertext() {
        let n = BigUint::from(10_403u32);
        let e = BigUint::from(3u8);
        let d = BigUint::from(7u8);
        let message = BigUint::from(42u8);
        let c1 = message.modpow(&e, &n);

        assert!(franklin_reiter_e3(&n, &e, &c1, &BigUint::from(2u8), &d,).is_none());
    }

    #[test]
    fn zero_polynomial_has_a_valid_zero_representation() {
        let polynomial = Poly::new(
            &BigUint::from(101u8),
            vec![BigUint::zero(), BigUint::zero()],
        );
        assert!(polynomial.is_zero());
        assert_eq!(polynomial.degree(), None);
    }

    #[test]
    fn rejects_invalid_modulus() {
        assert!(
            franklin_reiter_e3(
                &BigUint::from(3u8),
                &BigUint::from(3u8),
                &BigUint::one(),
                &BigUint::one(),
                &BigUint::one(),
            )
            .is_none()
        );
    }
}
