//! General univariate Coppersmith small-root attack.
//!
//! Given a monic integer polynomial f(x) of degree d, modulus N, and root
//! bound X, searches for integers x₀ with |x₀| ≤ X such that
//! f(x₀) ≡ 0 (mod N). Success is heuristic: the implementation returns
//! verified roots it finds, but completeness is not guaranteed — in
//! particular, root extraction from higher-degree reduced rows only
//! considers divisors of the constant term up to a fixed cap, so valid
//! roots can be missed without an error distinct from "no roots found".
//!
//! The construction builds a lattice from polynomials g_{i,j}(x) = x^j · f(x)^i · N^{m-1-i}
//! for i = 0..m-1, j = 0..d-1, scales columns by powers of X, LLL-reduces,
//! and extracts candidate roots from short vectors. Every candidate is verified
//! against the original polynomial modulo N, so returned roots are always
//! genuine; missed roots are the only failure mode.
//!
//! The root bound is heuristic: with shift parameter m, the practical bound is
//! approximately X < N^(1/d), approached as m increases. Larger m gives a
//! tighter bound but larger lattice dimension and higher cost.
//!
//! This is NOT a general bivariate Coppersmith implementation and does not
//! implement Boneh-Durfee or partial key exposure variants.

//! Compatibility re-export: Franklin-Reiter e=3 related-message attack.
pub use crate::attacks::franklin_reiter::franklin_reiter_e3;

use crate::lll::lll_reduce;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::fmt;

/// Maximum Coppersmith lattice dimension (`m * degree`). LLL cost grows
/// rapidly with dimension; this bound keeps a single call tractable and
/// prevents an extreme shift parameter from causing unbounded allocation.
const MAX_COPPERSMITH_DIMENSION: usize = 64;

/// Upper bound on estimated exact Gram-Schmidt work, measured as
/// `dimension^3 * (largest lattice entry, in bits)`. Exact rational
/// Gram-Schmidt cost grows roughly cubically in the dimension and linearly
/// in the entry size; lattices above this bound are rejected up front
/// instead of running for minutes. Calibrated against measured cases: the
/// largest admitted instance (dimension 9, ~4210-bit entries, work ~3.1M)
/// takes ~10s in a release build; the next size up (dimension 12) exceeds
/// 560s and is rejected.
const MAX_LATTICE_WORK: u128 = 4_000_000;

/// Error type for Coppersmith operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoppersmithError {
    InvalidPolynomial(String),
    InvalidModulus(String),
    InvalidBound(String),
    NonMonicPolynomial,
    LatticeError(String),
    NoRootsFound,
}

impl fmt::Display for CoppersmithError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CoppersmithError::InvalidPolynomial(msg) => write!(f, "invalid polynomial: {msg}"),
            CoppersmithError::InvalidModulus(msg) => write!(f, "invalid modulus: {msg}"),
            CoppersmithError::InvalidBound(msg) => write!(f, "invalid bound: {msg}"),
            CoppersmithError::NonMonicPolynomial => {
                write!(f, "polynomial must be monic (leading coefficient = 1)")
            }
            CoppersmithError::LatticeError(msg) => write!(f, "lattice error: {msg}"),
            CoppersmithError::NoRootsFound => write!(f, "no roots found within the bound"),
        }
    }
}

impl std::error::Error for CoppersmithError {}

/// Result of a Coppersmith small-root search.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoppersmithResult {
    /// All verified roots x₀ with |x₀| ≤ bound and f(x₀) ≡ 0 (mod N).
    pub roots: Vec<BigInt>,
    /// Lattice dimension used.
    pub dimension: usize,
    /// Shift parameter m used.
    pub shift: u32,
}

/// Evaluate a polynomial at x modulo n using Horner's method.
/// Coefficients are in ascending order: coeffs[0] + coeffs[1]*x + ... + coeffs[d]*x^d.
fn eval_poly_mod(coeffs: &[BigInt], x: &BigInt, n: &BigInt) -> BigInt {
    if coeffs.is_empty() {
        return BigInt::zero();
    }
    let mut result = BigInt::zero();
    for c in coeffs.iter().rev() {
        result = (result * x + c) % n;
    }
    result
}

/// Shift a polynomial by multiplying by x^j.
fn poly_shift(coeffs: &[BigInt], j: usize) -> Vec<BigInt> {
    if coeffs.is_empty() {
        return Vec::new();
    }
    let mut result = vec![BigInt::zero(); j];
    result.extend_from_slice(coeffs);
    result
}

/// Trim leading zeros from a polynomial (keep at least one coefficient).
fn poly_trim(coeffs: &mut Vec<BigInt>) {
    while coeffs.len() > 1 && coeffs.last().unwrap().is_zero() {
        coeffs.pop();
    }
}

/// Build the Coppersmith lattice basis rows.
///
/// Each row corresponds to a polynomial g_{i,j}(x) = x^j · f(x)^i · N^{m-1-i}
/// for i = 0..m-1, j = 0..d-1, with coefficients scaled by X^degree.
fn build_lattice_rows(f: &[BigInt], n: &BigInt, bound: &BigInt, m: u32) -> Vec<Vec<BigInt>> {
    let d = f.len() - 1; // polynomial degree
    let max_degree = m as usize * d; // maximum degree across all polynomials

    let mut rows: Vec<Vec<BigInt>> = Vec::with_capacity(m as usize * d);

    for i in 0..m as usize {
        // f(x)^i as integer polynomial (not mod n)
        let f_pow_i = poly_pow_int(f, i as u32);
        // N^{m-1-i} as integer
        let n_pow = n.pow(m - 1 - i as u32);

        for j in 0..d {
            // g(x) = x^j · f(x)^i · N^{m-1-i}
            let mut g = poly_shift(&f_pow_i, j);
            for c in g.iter_mut() {
                *c = c.clone() * &n_pow;
            }
            poly_trim(&mut g);

            // Scale coefficients by X^degree: row[k] = g[k] * X^k (integer scaling)
            let mut row = vec![BigInt::zero(); max_degree];
            for (k, c) in g.iter().enumerate() {
                if !c.is_zero() {
                    let x_pow = bound.pow(k as u32);
                    row[k] = c.clone() * &x_pow;
                }
            }
            rows.push(row);
        }
    }

    rows
}

/// Compute f(x)^i as an integer polynomial (coefficients not reduced mod n).
fn poly_pow_int(coeffs: &[BigInt], exp: u32) -> Vec<BigInt> {
    if exp == 0 {
        return vec![BigInt::one()];
    }
    let mut result = vec![BigInt::one()];
    let mut base = coeffs.to_vec();
    let mut e = exp;
    while e > 0 {
        if e % 2 == 1 {
            result = poly_mul_int(&result, &base);
        }
        base = poly_mul_int(&base, &base);
        e /= 2;
    }
    result
}

/// Multiply two integer polynomials (coefficient convolution, no mod n).
fn poly_mul_int(a: &[BigInt], b: &[BigInt]) -> Vec<BigInt> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut result = vec![BigInt::zero(); a.len() + b.len() - 1];
    for (i, ai) in a.iter().enumerate() {
        if ai.is_zero() {
            continue;
        }
        for (j, bj) in b.iter().enumerate() {
            result[i + j] = result[i + j].clone() + ai * bj;
        }
    }
    // Trim trailing zeros
    while result.len() > 1 && result.last().unwrap().is_zero() {
        result.pop();
    }
    result
}

/// Extract candidate roots from a reduced polynomial.
/// For linear polynomials h(x) = c₀ + c₁·x, the root is x = -c₀/c₁.
/// For constant polynomials, no root.
/// For higher-degree polynomials, we check small integer candidates.
fn extract_candidates(poly: &[BigInt], bound: &BigInt) -> Vec<BigInt> {
    let mut candidates: Vec<BigInt> = Vec::new();

    let mut poly = poly.to_vec();
    poly_trim(&mut poly);

    if poly.len() <= 1 {
        return candidates; // constant polynomial, no root
    }

    if poly.len() == 2 {
        // Linear: c₀ + c₁·x = 0 => x = -c₀/c₁
        let c0 = &poly[0];
        let c1 = &poly[1];
        if !c1.is_zero() {
            // x = -c0 / c1 (integer division, check divisibility)
            if c0 % c1 == BigInt::zero() {
                let root = -c0 / c1;
                candidates.push(root);
            }
        }
        return candidates;
    }

    // Higher degree: check integer candidates within bound via rational root theorem.
    let c0 = &poly[0];
    if c0.is_zero() {
        // x = 0 is a root
        candidates.push(BigInt::zero());
    }

    // Try divisors of |c₀| up to the bound (iterate for small bounds).
    let abs_c0 = c0.abs();
    let mut divisor = BigInt::one();
    while divisor <= abs_c0 && divisor <= *bound {
        if abs_c0.clone() % &divisor == BigInt::zero() {
            for candidate in [divisor.clone(), -divisor.clone()] {
                if candidate.abs() <= *bound {
                    candidates.push(candidate);
                }
            }
        }
        divisor += 1u32;
        // Cap the number of divisors to try for performance
        if divisor > BigInt::from(10_000u32) {
            break;
        }
    }

    candidates
}

/// Divide a polynomial by the gcd of its nonzero coefficients (primitive part)
/// to avoid coefficient swell in pseudo-remainder sequences.
fn poly_primitive_part(coeffs: &mut [BigInt]) {
    let mut g = BigInt::zero();
    for c in coeffs.iter() {
        if !c.is_zero() {
            g = if g.is_zero() {
                c.abs()
            } else {
                g.gcd(&c.abs())
            };
            if g.is_one() {
                return;
            }
        }
    }
    if g > BigInt::one() {
        for c in coeffs.iter_mut() {
            *c = &*c / &g;
        }
    }
}

/// Integer pseudo-remainder of `a` modulo `b`: a nonzero integer multiple
/// of the rational remainder, computed without fractions.
fn poly_pseudo_remainder(a: &[BigInt], b: &[BigInt]) -> Vec<BigInt> {
    let mut b_trim = b.to_vec();
    poly_trim(&mut b_trim);
    if b_trim.len() == 1 {
        return vec![BigInt::zero()];
    }
    let divisor_degree = b_trim.len() - 1;
    let leading = b_trim.last().unwrap().clone();
    let mut remainder = a.to_vec();
    poly_trim(&mut remainder);
    while remainder.len() > divisor_degree {
        let shift = remainder.len() - 1 - divisor_degree;
        let coeff = remainder.last().unwrap().clone();
        let mut next: Vec<BigInt> = remainder.iter().map(|c| &leading * c).collect();
        for (i, bc) in b_trim.iter().enumerate() {
            let term = &coeff * bc;
            next[shift + i] = &next[shift + i] - term;
        }
        poly_trim(&mut next);
        poly_primitive_part(&mut next);
        remainder = next;
    }
    remainder
}

fn poly_is_zero(p: &[BigInt]) -> bool {
    p.len() == 1 && p[0].is_zero()
}

/// Greatest common divisor of two integer polynomials (up to a constant
/// factor), via the pseudo-remainder sequence.
fn poly_gcd_int(a: &[BigInt], b: &[BigInt]) -> Vec<BigInt> {
    let mut x = a.to_vec();
    poly_trim(&mut x);
    let mut y = b.to_vec();
    poly_trim(&mut y);
    while !poly_is_zero(&y) {
        let r = poly_pseudo_remainder(&x, &y);
        x = y;
        y = r;
    }
    x
}

/// Root candidates from pairwise gcds of reduced polynomials: rows whose
/// polynomials vanish at a root x0 share the factor (x - x0), so a linear
/// gcd gives the root as -constant/leading. This reaches roots far larger
/// than the divisor-enumeration cap in `extract_candidates`.
fn gcd_root_candidates(polys: &[Vec<BigInt>], bound: &BigInt) -> Vec<BigInt> {
    let mut candidates = Vec::new();
    for i in 0..polys.len() {
        for j in (i + 1)..polys.len() {
            let g = poly_gcd_int(&polys[i], &polys[j]);
            if g.len() == 2 {
                let (c0, c1) = (&g[0], &g[1]);
                if !c1.is_zero() && c0 % c1 == BigInt::zero() {
                    let root = -(c0 / c1);
                    if root.abs() <= *bound {
                        candidates.push(root);
                    }
                }
            }
        }
    }
    candidates
}

/// Run general univariate Coppersmith small-root attack.
///
/// # Arguments
/// * `f` - Polynomial coefficients in ascending order (monic, leading coefficient = 1).
/// * `n` - Positive modulus.
/// * `bound` - Root bound: search for |x₀| ≤ bound.
/// * `m` - Shift parameter (2-5 typical). Larger m gives tighter bound ~N^(1/d)
///   but larger lattice dimension. The lattice dimension `m * degree` is
///   capped (see `MAX_COPPERSMITH_DIMENSION`) to keep costs bounded.
///
/// # Returns
/// Verified roots x₀ with |x₀| ≤ bound and f(x₀) ≡ 0 (mod N) that the
/// heuristic extraction finds. Completeness is not guaranteed.
pub fn coppersmith_univariate(
    f: &[BigInt],
    n: &BigInt,
    bound: &BigInt,
    m: u32,
) -> Result<CoppersmithResult, CoppersmithError> {
    // Validate inputs
    if n <= &BigInt::one() {
        return Err(CoppersmithError::InvalidModulus(
            "modulus must be greater than 1".to_string(),
        ));
    }
    if bound <= &BigInt::zero() {
        return Err(CoppersmithError::InvalidBound(
            "bound must be positive".to_string(),
        ));
    }
    if f.is_empty() {
        return Err(CoppersmithError::InvalidPolynomial(
            "polynomial must not be empty".to_string(),
        ));
    }
    // Trim trailing zero coefficients so monic check and degree describe the actual polynomial.
    let mut f_owned: Vec<BigInt> = f.to_vec();
    poly_trim(&mut f_owned);
    let f: &[BigInt] = &f_owned;
    // Check monic: leading coefficient must be 1
    let leading = f.last().unwrap();
    if *leading != BigInt::one() {
        return Err(CoppersmithError::NonMonicPolynomial);
    }
    if m == 0 {
        return Err(CoppersmithError::InvalidPolynomial(
            "shift parameter m must be at least 1".to_string(),
        ));
    }

    let d = f.len() - 1; // polynomial degree
    if d == 0 {
        return Err(CoppersmithError::InvalidPolynomial(
            "polynomial degree must be at least 1".to_string(),
        ));
    }
    match (m as usize).checked_mul(d) {
        Some(dimension) if dimension <= MAX_COPPERSMITH_DIMENSION => {}
        _ => {
            return Err(CoppersmithError::InvalidPolynomial(format!(
                "shift parameter m={m} gives lattice dimension m*degree above the supported maximum of {MAX_COPPERSMITH_DIMENSION}"
            )));
        }
    }

    // Reject lattices whose exact reduction would run for minutes. The
    // largest entry of x^j * f^i * N^(m-1-i) * X^deg is estimated from the
    // input sizes: (sum |f coeffs|)^i * N^(m-1-i) * bound^(i*d + d-1).
    let dimension = m as usize * d;
    let coeff_sum_bits = f.iter().fold(BigInt::zero(), |acc, c| acc + c.abs()).bits() as u128;
    let n_bits = n.bits() as u128;
    let x_bits = bound.bits() as u128;
    let mut est_entry_bits: u128 = 0;
    for i in 0..m as u128 {
        let est = i * coeff_sum_bits
            + (m as u128 - 1 - i) * n_bits
            + (i * d as u128 + d as u128 - 1) * x_bits;
        est_entry_bits = est_entry_bits.max(est);
    }
    let work = (dimension as u128)
        .checked_pow(3)
        .and_then(|dim3| dim3.checked_mul(est_entry_bits))
        .unwrap_or(u128::MAX);
    if work > MAX_LATTICE_WORK {
        return Err(CoppersmithError::LatticeError(format!(
            "lattice too large: dimension {dimension}, estimated largest entry {est_entry_bits} bits exceeds the supported limit"
        )));
    }

    // Build lattice rows
    let rows = build_lattice_rows(f, n, bound, m);
    let dimension = rows[0].len();

    // LLL reduce
    let reduced = lll_reduce(&rows)
        .map_err(|e| CoppersmithError::LatticeError(format!("LLL reduction failed: {e}")))?;

    // Convert reduced rows back to polynomials (undo X^k scaling).
    let mut x_pows: Vec<BigInt> = Vec::with_capacity(dimension);
    let mut cur_pow = BigInt::one();
    for _ in 0..dimension {
        x_pows.push(cur_pow.clone());
        cur_pow *= bound;
    }

    let mut reduced_polys: Vec<Vec<BigInt>> = Vec::new();
    for row in &reduced {
        let mut poly: Vec<BigInt> = Vec::with_capacity(row.len());
        for (k, val) in row.iter().enumerate() {
            if val.is_zero() {
                poly.push(BigInt::zero());
            } else {
                let x_pow = &x_pows[k];
                if (val % x_pow).is_zero() {
                    poly.push(val / x_pow);
                } else {
                    poly.push(BigInt::zero());
                }
            }
        }
        poly_trim(&mut poly);
        if poly.len() > 1 {
            reduced_polys.push(poly);
        }
    }

    // Extract and verify candidates from the reduced polynomials, both
    // row-wise and via pairwise gcds (which reach roots larger than the
    // divisor-enumeration cap in extract_candidates).
    let mut candidates: Vec<BigInt> = Vec::new();
    for poly in &reduced_polys {
        candidates.extend(extract_candidates(poly, bound));
    }
    candidates.extend(gcd_root_candidates(&reduced_polys, bound));

    let mut roots: Vec<BigInt> = Vec::new();
    for cand in candidates {
        if cand.abs() > *bound {
            continue;
        }
        // Verify: f(cand) ≡ 0 (mod n)
        let eval = eval_poly_mod(f, &cand, n);
        if eval.is_zero() && !roots.contains(&cand) {
            roots.push(cand);
        }
    }

    if roots.is_empty() {
        return Err(CoppersmithError::NoRootsFound);
    }

    roots.sort();
    roots.dedup();

    Ok(CoppersmithResult {
        roots,
        dimension,
        shift: m,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_small_known_root() {
        // f(x) = x - 7, root x = 7, n = 101, bound = 100
        let f = vec![BigInt::from(-7), BigInt::one()];
        let n = BigInt::from(101);
        let bound = BigInt::from(100);

        let result = coppersmith_univariate(&f, &n, &bound, 2).expect("should find root");
        assert_eq!(result.roots, vec![BigInt::from(7)]);
    }

    #[test]
    fn finds_multiple_roots() {
        // f(x) = x² - 1 = (x-1)(x+1), roots x = 1, -1, n = 101, bound = 100
        let f = vec![BigInt::from(-1), BigInt::zero(), BigInt::one()];
        let n = BigInt::from(101);
        let bound = BigInt::from(100);

        let result = coppersmith_univariate(&f, &n, &bound, 2).expect("should find roots");
        assert!(result.roots.contains(&BigInt::from(1)));
        assert!(result.roots.contains(&BigInt::from(-1)));
    }

    #[test]
    fn rejects_root_outside_bound() {
        // f(x) = x - 100, n = 1000003, bound = 10 (root 100 > bound 10)
        let f = vec![BigInt::from(-100), BigInt::one()];
        let n = BigInt::from(1_000_003);
        let bound = BigInt::from(10);

        let result = coppersmith_univariate(&f, &n, &bound, 2);
        assert!(matches!(result, Err(CoppersmithError::NoRootsFound)));
    }

    #[test]
    fn rejects_invalid_modulus() {
        let f = vec![BigInt::from(-7), BigInt::one()];
        let n = BigInt::from(1);
        let bound = BigInt::from(100);

        let result = coppersmith_univariate(&f, &n, &bound, 2);
        assert!(matches!(result, Err(CoppersmithError::InvalidModulus(_))));
    }

    #[test]
    fn rejects_non_monic_polynomial() {
        // f(x) = 2x - 7, leading coefficient 2, not monic
        let f = vec![BigInt::from(-7), BigInt::from(2)];
        let n = BigInt::from(101);
        let bound = BigInt::from(100);

        let result = coppersmith_univariate(&f, &n, &bound, 2);
        assert!(matches!(result, Err(CoppersmithError::NonMonicPolynomial)));
    }

    #[test]
    fn rejects_excessive_shift_without_hanging() {
        // Regression: unbounded m caused huge allocations / overflow.
        let f = vec![BigInt::from(-7), BigInt::one()];
        let n = BigInt::from(101);
        let bound = BigInt::from(100);
        let result = coppersmith_univariate(&f, &n, &bound, u32::MAX);
        assert!(matches!(
            result,
            Err(CoppersmithError::InvalidPolynomial(_))
        ));
    }

    #[test]
    fn accepts_trailing_zero_coefficients() {
        // f(x) = x - 7 with a trailing zero coefficient is the same monic polynomial.
        let f = vec![BigInt::from(-7), BigInt::one(), BigInt::zero()];
        let n = BigInt::from(101);
        let bound = BigInt::from(100);
        let result = coppersmith_univariate(&f, &n, &bound, 2).expect("should find root");
        assert!(result.roots.contains(&BigInt::from(7)));
    }

    #[test]
    fn rejects_invalid_bound() {
        let f = vec![BigInt::from(-7), BigInt::one()];
        let n = BigInt::from(101);
        let bound = BigInt::from(0);

        let result = coppersmith_univariate(&f, &n, &bound, 2);
        assert!(matches!(result, Err(CoppersmithError::InvalidBound(_))));
    }

    #[test]
    fn finds_negative_root() {
        // f(x) = x + 5, root x = -5, n = 101, bound = 100
        let f = vec![BigInt::from(5), BigInt::one()];
        let n = BigInt::from(101);
        let bound = BigInt::from(100);

        let result = coppersmith_univariate(&f, &n, &bound, 2).expect("should find root");
        assert_eq!(result.roots, vec![BigInt::from(-5)]);
    }

    #[test]
    fn larger_modulus_quadratic() {
        // f(x) = x² - 100, n = 1_000_003, root x = 10, bound = 1000
        let f = vec![BigInt::from(-100), BigInt::zero(), BigInt::one()];
        let n = BigInt::from(1_000_003);
        let bound = BigInt::from(1000);

        let result = coppersmith_univariate(&f, &n, &bound, 3).expect("should find roots");
        assert!(result.roots.contains(&BigInt::from(10)));
        assert!(result.roots.contains(&BigInt::from(-10)));
    }

    #[test]
    fn no_roots_for_irreducible() {
        // f(x) = x² + 1, no integer roots, n = 101, bound = 100
        let f = vec![BigInt::from(1), BigInt::zero(), BigInt::one()];
        let n = BigInt::from(101);
        let bound = BigInt::from(100);

        let result = coppersmith_univariate(&f, &n, &bound, 2);
        assert!(matches!(result, Err(CoppersmithError::NoRootsFound)));
    }

    #[test]
    fn result_structure_is_correct() {
        let f = vec![BigInt::from(-7), BigInt::one()];
        let n = BigInt::from(101);
        let bound = BigInt::from(100);

        let result = coppersmith_univariate(&f, &n, &bound, 2).expect("should succeed");
        assert!(result.dimension > 0);
        assert_eq!(result.shift, 2);
        assert!(!result.roots.is_empty());
    }

    #[test]
    fn generated_small_root_cases_are_found_and_verified() {
        // Roots/moduli chosen independently; each expected root satisfies
        // f(root) == 0 (mod n) by construction.
        struct Case {
            coeffs: &'static [i64],
            bound: i64,
            shift: u32,
            expected: &'static [i64],
        }
        let cases = [
            Case {
                coeffs: &[-12345, 1],
                bound: 20000,
                shift: 2,
                expected: &[12345],
            },
            Case {
                coeffs: &[6789, 1],
                bound: 10000,
                shift: 2,
                expected: &[-6789],
            },
            Case {
                coeffs: &[-15129, 0, 1],
                bound: 1000,
                shift: 3,
                expected: &[-123, 123],
            },
        ];
        let n = BigInt::from(1_000_003);
        for case in cases {
            let f: Vec<BigInt> = case.coeffs.iter().map(|c| BigInt::from(*c)).collect();
            let bound_big = BigInt::from(case.bound);
            let result =
                coppersmith_univariate(&f, &n, &bound_big, case.shift).expect("should find roots");
            for want in case.expected {
                assert!(
                    result.roots.contains(&BigInt::from(*want)),
                    "missing root {want} in {:?}",
                    result.roots
                );
            }
            // Every returned root must genuinely satisfy f(root) == 0 (mod n).
            for root in &result.roots {
                assert!(root.abs() <= bound_big);
                let mut value = BigInt::zero();
                for c in f.iter().rev() {
                    value = (value * root + c) % &n;
                }
                assert_eq!(value, BigInt::zero(), "root {root} does not satisfy f");
            }
        }
    }

    #[test]
    #[ignore]
    fn stereotyped_1024bit_cases() {
        // Independently generated 1024-bit RSA modulus (Python, seed 1337),
        // e = 3, stereotyped messages b"known-prefix:" || suffix. The
        // polynomial is f(x) = (A + x)^3 - c (mod N) with bound 256^len.
        // kind: 0 = root found, 1 = no roots, 2 = lattice size cap error.
        struct Case {
            a: &'static str,
            c: &'static str,
            x: &'static str,
            suffix_len: u32,
            shift: u32,
            kind: u8,
        }
        let cases = [
            Case {
                a: "157011149965767756852688126642316491544143576694784",
                c: "3870717565075552448125744479991725562652730547107862677548510496272442975492996734847940700795818364263403760005967617337110370684215398487142277594624",
                x: "2077811798078638840",
                suffix_len: 8,
                shift: 2,
                kind: 0,
            },
            Case {
                a: "2896344500137348036805058690812145065585153461814125092195035925970944",
                c: "24296887944927457702869629747931238867702378748110808492837603569474545693881156496445980791765405192530533474971418796313459384465838693161084351138678559320668980025369281783786703723893398974159585010110464",
                x: "294454965038555026900743844310095521360",
                suffix_len: 16,
                shift: 2,
                kind: 0,
            },
            Case {
                a: "985574961925179168546565537728041942955361007557551845391902997893550603386452073741241036297147311103934464",
                c: "15801280042576505117585071553140523268795912994750622263895549967200300766401379350610875608990969871507188506562236992051196814776907287907842509732954147254893856107923401173987059361800405134756090011740311081460219798435854112128354151744805153400177952728898246929686753379463697451001095171000836185334",
                x: "567982287783521596642081324393432036124659223424170069205388598680607861609",
                suffix_len: 32,
                shift: 3,
                kind: 0,
            },
            Case {
                a: "985574961925179168546565537728041942955361007557551845391902997893550603386452073741241036297147311103934464",
                c: "15801280042576505117585071553140523268795912994750622263895549967200300766401379350610875608990969871507188506562236992051196814776907287907842509732954147254893856107923401173987059361800405134756090011740311081460219798435854112128354151744805153400177952728898246929686753379463697451001095171000836185334",
                x: "567982287783521596642081324393432036124659223424170069205388598680607861609",
                suffix_len: 32,
                shift: 8,
                kind: 2,
            },
        ];
        let n = BigInt::parse_bytes(
            b"90456952606585640862122777585825659232491957315105202141805309202950304836300112160829691131986532189881887811549600669765571428470914413411478016235889795054450246044912999774796207386041545869038639729857138449714907542735414474021477883901474422179907256548431382253076778781948061257037047428285025001989",
            10,
        )
        .expect("N parses");
        for case in cases {
            let a = BigInt::parse_bytes(case.a.as_bytes(), 10).expect("A parses");
            let c = BigInt::parse_bytes(case.c.as_bytes(), 10).expect("c parses");
            let x = BigInt::parse_bytes(case.x.as_bytes(), 10).expect("x parses");
            let f = vec![
                &a * &a * &a - &c,
                BigInt::from(3) * &a * &a,
                BigInt::from(3) * &a,
                BigInt::one(),
            ];
            // The constructed input is valid: f(x) == 0 (mod N).
            let mut value = BigInt::zero();
            for coeff in f.iter().rev() {
                value = (value * &x + coeff) % &n;
            }
            assert_eq!(value, BigInt::zero());
            assert!(x < BigInt::from(256).pow(case.suffix_len));
            let bound = BigInt::from(256).pow(case.suffix_len);
            let result = coppersmith_univariate(&f, &n, &bound, case.shift);
            match case.kind {
                0 => {
                    let res = result.expect("should find the suffix root");
                    assert!(
                        res.roots.contains(&x),
                        "root {x} missing from {:?}",
                        res.roots
                    );
                    for root in &res.roots {
                        let mut v = BigInt::zero();
                        for coeff in f.iter().rev() {
                            v = (v * root + coeff) % &n;
                        }
                        assert_eq!(v, BigInt::zero(), "root {root} does not satisfy f");
                    }
                }
                1 => assert!(
                    matches!(result, Err(CoppersmithError::NoRootsFound)),
                    "suffix {} shift {}: expected no roots, got {result:?}",
                    case.suffix_len,
                    case.shift
                ),
                _ => assert!(
                    matches!(result, Err(CoppersmithError::LatticeError(_))),
                    "suffix {} shift {}: expected lattice size cap, got {result:?}",
                    case.suffix_len,
                    case.shift
                ),
            }
        }
    }

    #[test]
    fn dimension_above_limit_fails_cleanly() {
        // Degree 2 with shift 33 gives dimension 66 > MAX_COPPERSMITH_DIMENSION (64).
        let f = vec![BigInt::from(-15129), BigInt::zero(), BigInt::one()];
        let n = BigInt::from(1_000_003);
        let bound = BigInt::from(1000);
        let result = coppersmith_univariate(&f, &n, &bound, 33);
        assert!(matches!(
            result,
            Err(CoppersmithError::InvalidPolynomial(_))
        ));
    }
}
