//! Exact-integer LLL lattice basis reduction.
//!
//! Gram-Schmidt orthogonalization is carried out over the rationals
//! (arbitrary-precision `num-bigint` fractions), so bases with entries of
//! any size can be reduced. The reduced basis is verified against the
//! LLL size-reduction and Lovasz conditions (delta = 3/4) exactly.

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::fmt;

/// Error type for LLL operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LllError {
    EmptyBasis,
    InconsistentDimensions,
    RankDeficient,
    ReductionFailed(String),
    VerificationFailed,
    InvalidParameter(String),
}

impl fmt::Display for LllError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LllError::EmptyBasis => write!(f, "basis must not be empty"),
            LllError::InconsistentDimensions => {
                write!(f, "all basis vectors must have the same dimension")
            }
            LllError::RankDeficient => write!(f, "basis vectors are linearly dependent"),
            LllError::ReductionFailed(msg) => write!(f, "LLL reduction failed: {msg}"),
            LllError::VerificationFailed => write!(f, "LLL verification failed"),
            LllError::InvalidParameter(msg) => write!(f, "invalid parameter: {msg}"),
        }
    }
}

impl std::error::Error for LllError {}

/// LLL-reduce a basis of integer vectors.
///
/// # Arguments
/// * `basis` - A non-empty set of basis vectors, each a `Vec<BigInt>`. All vectors
///   must have the same dimension.
///
/// # Returns
/// The LLL-reduced basis as `Vec<Vec<BigInt>>`, or an error if the input is
/// invalid or the reduction/verification fails.
///
/// The reduced basis generates the same lattice as the input (only integer
/// row operations and swaps are applied) and satisfies the LLL conditions
/// for delta = 3/4, verified exactly via rational Gram-Schmidt.
pub fn lll_reduce(basis: &[Vec<BigInt>]) -> Result<Vec<Vec<BigInt>>, LllError> {
    if basis.is_empty() {
        return Err(LllError::EmptyBasis);
    }

    let dim = basis[0].len();
    if dim == 0 {
        return Err(LllError::InconsistentDimensions);
    }

    for v in basis.iter() {
        if v.len() != dim {
            return Err(LllError::InconsistentDimensions);
        }
    }

    let mut b = basis.to_vec();
    let mut gs = gram_schmidt(&b).ok_or(LllError::RankDeficient)?;

    // Incremental Gram-Schmidt: only the two swapped orthogonal rows (and
    // the mu entries that reference them) are updated after a swap.
    let mut k = 1usize;
    while k < b.len() {
        // Size-reduce row k against rows below it, tracking mu row updates.
        // Subtracting combinations of previous rows leaves every
        // orthogonal row and norm unchanged.
        let mut mu_row = gs.mu[k].clone();
        for j in (0..k).rev() {
            if mu_row[j].abs_le_half() {
                continue;
            }
            let r = mu_row[j].round();
            if r.is_zero() {
                continue;
            }
            let bj = b[j].clone();
            for t in 0..dim {
                let term = &r * &bj[t];
                b[k][t] = &b[k][t] - term;
            }
            let r_frac = Fraction::from_int(&r);
            for (t, mu_t) in mu_row.iter_mut().enumerate().take(j) {
                let sub = r_frac.mul(&gs.mu[j][t]);
                *mu_t = mu_t.sub(&sub);
            }
            mu_row[j] = mu_row[j].sub(&r_frac);
        }
        let mu_last = mu_row[k - 1].clone();
        gs.mu[k] = mu_row;
        // Lovasz condition with delta = 3/4.
        let left = gs.norms[k].add(&mu_last.mul(&mu_last).mul(&gs.norms[k - 1]));
        let right = Fraction::new(
            BigInt::from(3) * &gs.norms[k - 1].num,
            BigInt::from(4) * &gs.norms[k - 1].den,
        )
        .expect("denominators are nonzero");
        if fraction_ge(&left, &right) {
            k += 1;
        } else {
            b.swap(k, k - 1);
            // Update the two affected orthogonal rows in O(dim) from the old
            // pair (u, v) with mu = mu[k][k-1]: with B = ||u||^2, C = ||v||^2,
            // the new rows are w = v + mu*u (norm C + mu^2*B) and
            // z = u - mu'*w where mu' = mu*B/(C + mu^2*B) (norm B*C/(C+mu^2*B)).
            // Later rows keep their orthogonal vectors; only their two mu
            // coefficients change, by the inverse substitution.
            let mu_km = gs.mu[k][k - 1].clone();
            let norm_b = gs.norms[k - 1].clone();
            let norm_c = gs.norms[k].clone();
            let new_norm_b = norm_c.add(&mu_km.mul(&mu_km).mul(&norm_b));
            let mu_new = mu_km
                .mul(&norm_b)
                .div(&new_norm_b)
                .ok_or(LllError::RankDeficient)?;
            let new_norm_c = norm_b
                .mul(&norm_c)
                .div(&new_norm_b)
                .ok_or(LllError::RankDeficient)?;
            let u = gs.orth[k - 1].clone();
            let v = gs.orth[k].clone();
            let w: Vec<Fraction> = v
                .iter()
                .zip(u.iter())
                .map(|(vv, uu)| vv.add(&mu_km.mul(uu)))
                .collect();
            let z: Vec<Fraction> = u
                .iter()
                .zip(w.iter())
                .map(|(uu, ww)| uu.sub(&mu_new.mul(ww)))
                .collect();
            let one_minus = Fraction::from_int(&BigInt::one()).sub(&mu_km.mul(&mu_new));
            for mu_row in gs.mu.iter_mut().skip(k + 1) {
                let mik_1 = mu_row[k - 1].clone();
                let mik = mu_row[k].clone();
                mu_row[k - 1] = mik.mul(&one_minus).add(&mik_1.mul(&mu_new));
                mu_row[k] = mik_1.sub(&mik.mul(&mu_km));
            }
            let old_mu_k_prefix = gs.mu[k][..k - 1].to_vec();
            let old_mu_km1_prefix = gs.mu[k - 1][..k - 1].to_vec();
            for (dst, src) in gs.mu[k - 1][..k - 1].iter_mut().zip(old_mu_k_prefix.iter()) {
                *dst = src.clone();
            }
            for (dst, src) in gs.mu[k][..k - 1].iter_mut().zip(old_mu_km1_prefix.iter()) {
                *dst = src.clone();
            }
            gs.mu[k][k - 1] = mu_new;
            gs.orth[k - 1] = w;
            gs.orth[k] = z;
            gs.norms[k - 1] = new_norm_b;
            gs.norms[k] = new_norm_c;
            k = k.saturating_sub(1).max(1);
        }
    }

    if !lll_conditions_hold(&b) {
        return Err(LllError::ReductionFailed(
            "LLL verification failed".to_string(),
        ));
    }
    Ok(b)
}

/// Exact rational number used for Gram-Schmidt orthogonalization and
/// lattice-membership solving. Denominators are kept positive.
#[derive(Clone, Debug)]
struct Fraction {
    num: BigInt,
    den: BigInt,
}

impl Fraction {
    fn new(num: BigInt, den: BigInt) -> Option<Self> {
        if den.is_zero() {
            return None;
        }
        let (num, den) = if den.is_negative() {
            (-num, -den)
        } else {
            (num, den)
        };
        if num.is_zero() {
            return Some(Self {
                num: BigInt::zero(),
                den: BigInt::one(),
            });
        }
        let g = num.gcd(&den);
        Some(Self {
            num: num / &g,
            den: den / &g,
        })
    }

    fn from_int(v: &BigInt) -> Self {
        Self {
            num: v.clone(),
            den: BigInt::one(),
        }
    }

    fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    fn is_integer(&self) -> bool {
        self.den.is_one()
    }

    fn sub(&self, other: &Self) -> Self {
        Fraction::new(
            &self.num * &other.den - &other.num * &self.den,
            &self.den * &other.den,
        )
        .expect("denominators are nonzero")
    }

    fn mul(&self, other: &Self) -> Self {
        Fraction::new(&self.num * &other.num, &self.den * &other.den)
            .expect("denominators are nonzero")
    }

    fn div(&self, other: &Self) -> Option<Self> {
        if other.is_zero() {
            return None;
        }
        Fraction::new(&self.num * &other.den, &self.den * &other.num)
    }

    fn add(&self, other: &Self) -> Self {
        Fraction::new(
            &self.num * &other.den + &other.num * &self.den,
            &self.den * &other.den,
        )
        .expect("denominators are nonzero")
    }

    /// Nearest integer to `self`, rounding halves toward positive infinity
    /// (floor(x + 1/2)).
    fn round(&self) -> BigInt {
        (BigInt::from(2) * &self.num + &self.den).div_floor(&(BigInt::from(2) * &self.den))
    }

    fn abs_le_half(&self) -> bool {
        (BigInt::from(2) * &self.num).abs() <= self.den
    }
}

fn fraction_ge(a: &Fraction, b: &Fraction) -> bool {
    &a.num * &b.den >= &b.num * &a.den
}

/// Gram-Schmidt orthogonalization data for a basis: `orth[i]` is the
/// orthogonalized row `b_i^*`, `norms[i] = ||b_i^*||^2`, and `mu[i][j]`
/// (for `j < i`) is the coefficient of `b_j^*` in `b_i`.
struct GramSchmidt {
    mu: Vec<Vec<Fraction>>,
    norms: Vec<Fraction>,
    orth: Vec<Vec<Fraction>>,
}

fn dot_fraction(a: &[Fraction], b: &[Fraction]) -> Fraction {
    let mut acc = Fraction::from_int(&BigInt::zero());
    for (x, y) in a.iter().zip(b.iter()) {
        acc = acc.add(&x.mul(y));
    }
    acc
}

/// Orthogonalize one integer row against existing orthogonal rows.
/// Returns (mu coefficients, orthogonalized row, squared norm).
fn orthogonalize_row(
    row: &[BigInt],
    orth: &[Vec<Fraction>],
    norms: &[Fraction],
) -> Option<(Vec<Fraction>, Vec<Fraction>, Fraction)> {
    let mut v: Vec<Fraction> = row.iter().map(Fraction::from_int).collect();
    let mut mu_row: Vec<Fraction> = Vec::with_capacity(orth.len());
    for (j, oj) in orth.iter().enumerate() {
        let mut numerator = Fraction::from_int(&BigInt::zero());
        for (value, component) in row.iter().zip(oj.iter()) {
            numerator = numerator.add(&Fraction::from_int(value).mul(component));
        }
        let coefficient = numerator.div(&norms[j])?;
        for t in 0..v.len() {
            let sub = coefficient.mul(&oj[t]);
            v[t] = v[t].sub(&sub);
        }
        mu_row.push(coefficient);
    }
    let norm = dot_fraction(&v, &v);
    if norm.is_zero() {
        return None;
    }
    Some((mu_row, v, norm))
}

fn gram_schmidt(basis: &[Vec<BigInt>]) -> Option<GramSchmidt> {
    let mut mu: Vec<Vec<Fraction>> = Vec::with_capacity(basis.len());
    let mut norms: Vec<Fraction> = Vec::with_capacity(basis.len());
    let mut orth: Vec<Vec<Fraction>> = Vec::with_capacity(basis.len());
    for row in basis {
        let (mu_row, v, norm) = orthogonalize_row(row, &orth, &norms)?;
        mu.push(mu_row);
        norms.push(norm);
        orth.push(v);
    }
    Some(GramSchmidt { mu, norms, orth })
}

/// Exact LLL conditions (size reduction and Lovasz with delta = 3/4).
fn lll_conditions_hold(basis: &[Vec<BigInt>]) -> bool {
    let Some(gs) = gram_schmidt(basis) else {
        return false;
    };
    for i in 1..basis.len() {
        for entry in gs.mu[i].iter().take(i) {
            if !entry.abs_le_half() {
                return false;
            }
        }
        let mu = &gs.mu[i][i - 1];
        let left = gs.norms[i].add(&mu.mul(mu).mul(&gs.norms[i - 1]));
        let right = Fraction::new(
            BigInt::from(3) * &gs.norms[i - 1].num,
            BigInt::from(4) * &gs.norms[i - 1].den,
        )
        .expect("denominators are nonzero");
        if !fraction_ge(&left, &right) {
            return false;
        }
    }
    true
}

/// Solve `m * x = c` for square integer `m` (rows) and integer `c` (rows)
/// by exact rational Gauss-Jordan. Returns the rational solution rows, or
/// `None` when `m` is singular.
fn solve_square(m: &[Vec<BigInt>], c: &[Vec<BigInt>]) -> Option<Vec<Vec<Fraction>>> {
    let d = m.len();
    if d == 0 || c.len() != d {
        return None;
    }
    // Augmented matrix [m | c].
    let mut aug: Vec<Vec<Fraction>> = Vec::with_capacity(d);
    for i in 0..d {
        if m[i].len() != d || c[i].len() != d {
            return None;
        }
        let mut row: Vec<Fraction> = m[i].iter().map(Fraction::from_int).collect();
        row.extend(c[i].iter().map(Fraction::from_int));
        aug.push(row);
    }

    for col in 0..d {
        let pivot = (col..d).find(|&r| !aug[r][col].is_zero())?;
        aug.swap(col, pivot);
        let piv = aug[col][col].clone();
        for entry in aug[col].iter_mut().skip(col) {
            *entry = entry.div(&piv)?;
        }
        for r in 0..d {
            if r != col && !aug[r][col].is_zero() {
                let factor = aug[r][col].clone();
                let pivot_row: Vec<Fraction> = aug[col].clone();
                for j in col..2 * d {
                    let sub = factor.mul(&pivot_row[j].clone());
                    aug[r][j] = aug[r][j].sub(&sub);
                }
            }
        }
    }
    Some(aug.iter().map(|row| row[d..].to_vec()).collect::<Vec<_>>())
}

/// Check that every row of `a` is an integer combination of the rows of
/// `b` (both square, same dimension), i.e. `a = U * b` with integer `U`.
/// Solving row-wise `u * b = a_row` is equivalent to `b^T * u^T = a_row^T`;
/// transposing both matrices keeps the square solve above applicable.
fn rows_in_lattice(a: &[Vec<BigInt>], b: &[Vec<BigInt>]) -> bool {
    let d = b.len();
    let transpose = |m: &[Vec<BigInt>]| -> Vec<Vec<BigInt>> {
        (0..d)
            .map(|j| (0..d).map(|i| m[i][j].clone()).collect())
            .collect()
    };
    let bt = transpose(b);
    let at = transpose(a);
    match solve_square(&bt, &at) {
        Some(sol) => sol.iter().all(|row| row.iter().all(|v| v.is_integer())),
        None => false,
    }
}

/// Verify that `output` is an LLL-reduced basis of the same lattice as `input`.
///
/// Checks lattice equivalence and the LLL size-reduction and Lovász
/// conditions using exact arithmetic. Lattice equivalence is verified
/// directly: for square bases, each output row must be an integer
/// combination of the input rows and vice versa (exact rational solving).
/// Non-square bases are not verified by this helper and return `false`.
pub fn verify_lll(input: &[Vec<BigInt>], output: &[Vec<BigInt>]) -> bool {
    if input.is_empty() || output.is_empty() || input.len() != output.len() {
        return false;
    }

    let dim = input[0].len();
    if dim == 0 || input.iter().any(|v| v.len() != dim) || output.iter().any(|v| v.len() != dim) {
        return false;
    }

    // Same-lattice check (square full-rank bases only).
    if input.len() != dim || !rows_in_lattice(output, input) || !rows_in_lattice(input, output) {
        return false;
    }

    lll_conditions_hold(output)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_bigint(n: i64) -> BigInt {
        BigInt::from(n)
    }

    #[test]
    fn reduces_identity_basis() {
        let basis = vec![
            vec![make_bigint(1), make_bigint(0)],
            vec![make_bigint(0), make_bigint(1)],
        ];
        let result = lll_reduce(&basis).expect("identity basis should reduce");
        assert_eq!(result.len(), 2);
        assert_eq!(result[0].len(), 2);
        assert!(verify_lll(&basis, &result));
    }

    #[test]
    fn reduces_nontrivial_basis() {
        let basis = vec![
            vec![make_bigint(5), make_bigint(3)],
            vec![make_bigint(7), make_bigint(4)],
        ];
        let result = lll_reduce(&basis).expect("should reduce");
        assert_eq!(result.len(), 2);
        assert_eq!(result[0].len(), 2);
        assert!(verify_lll(&basis, &result));
    }

    #[test]
    fn preserves_lattice_determinant() {
        let basis = vec![
            vec![make_bigint(2), make_bigint(0)],
            vec![make_bigint(0), make_bigint(3)],
        ];
        let result = lll_reduce(&basis).expect("should reduce");
        assert!(verify_lll(&basis, &result));
    }

    #[test]
    fn known_reduced_bases_are_unchanged_and_conditions_hold() {
        // Already LLL-reduced for delta = 3/4 (mu = 0, Lovász holds), so any
        // correct LLL implementation must return them unchanged.
        for basis in [
            vec![
                vec![make_bigint(2), make_bigint(0)],
                vec![make_bigint(0), make_bigint(3)],
            ],
            vec![
                vec![make_bigint(1), make_bigint(0)],
                vec![make_bigint(0), make_bigint(1)],
            ],
        ] {
            let result = lll_reduce(&basis).expect("reduced basis should reduce");
            assert_eq!(result, basis);
            assert!(verify_lll(&basis, &result));
        }

        // Not reduced: |det| = 1 must be preserved and the result must
        // satisfy the LLL conditions for the same lattice.
        let basis = vec![
            vec![make_bigint(1), make_bigint(1)],
            vec![make_bigint(0), make_bigint(1)],
        ];
        let result = lll_reduce(&basis).expect("should reduce");
        assert!(verify_lll(&basis, &result));
        let det = &result[0][0] * &result[1][1] - &result[0][1] * &result[1][0];
        assert_eq!(det.abs(), make_bigint(1));
    }

    #[test]
    fn lll_reduce_small_known_output_satisfies_conditions() {
        // Hand-traced for delta = 3/4: swap the rows, then size-reduce the
        // second row by the first, giving [(0,1),(1,0)].
        let basis = vec![
            vec![make_bigint(1), make_bigint(1)],
            vec![make_bigint(0), make_bigint(1)],
        ];
        let expected = vec![
            vec![make_bigint(0), make_bigint(1)],
            vec![make_bigint(1), make_bigint(0)],
        ];
        let result = lll_reduce(&basis).expect("should reduce");
        assert_eq!(result, expected);
        assert!(verify_lll(&basis, &result));
        // Explicit LLL conditions on the result (delta = 3/4).
        let gs = gram_schmidt(&result).expect("result is a basis");
        for i in 1..result.len() {
            for (j, entry) in gs.mu[i].iter().enumerate().take(i) {
                assert!(entry.abs_le_half(), "mu[{i}][{j}] not size-reduced");
            }
            let mu = &gs.mu[i][i - 1];
            let left = gs.norms[i].add(&mu.mul(mu).mul(&gs.norms[i - 1]));
            let right = Fraction::new(
                BigInt::from(3) * &gs.norms[i - 1].num,
                BigInt::from(4) * &gs.norms[i - 1].den,
            )
            .expect("denominators are nonzero");
            assert!(fraction_ge(&left, &right), "Lovasz condition fails at {i}");
        }
    }

    #[test]
    fn rejects_empty_basis() {
        let result: Result<Vec<Vec<BigInt>>, LllError> = lll_reduce(&[]);
        assert!(matches!(result, Err(LllError::EmptyBasis)));
    }

    #[test]
    fn rejects_inconsistent_dimensions() {
        let basis = vec![vec![make_bigint(1), make_bigint(2)], vec![make_bigint(3)]];
        let result: Result<Vec<Vec<BigInt>>, LllError> = lll_reduce(&basis);
        assert!(matches!(result, Err(LllError::InconsistentDimensions)));
    }

    #[test]
    fn handles_large_integers() {
        let basis = vec![
            vec![
                BigInt::from(12345678901234567890i128),
                BigInt::from(9876543210987654321i128),
            ],
            vec![
                BigInt::from(1111111111111111111i128),
                BigInt::from(2222222222222222222i128),
            ],
        ];
        let result = lll_reduce(&basis).expect("large integers should reduce");
        assert!(verify_lll(&basis, &result));
    }

    #[test]
    fn handles_negative_entries() {
        let basis = vec![
            vec![make_bigint(-5), make_bigint(3)],
            vec![make_bigint(7), make_bigint(-4)],
        ];
        let result = lll_reduce(&basis).expect("negative entries should reduce");
        assert!(verify_lll(&basis, &result));
    }

    #[test]
    fn deterministic_repeated_execution() {
        let basis = vec![
            vec![make_bigint(13), make_bigint(7)],
            vec![make_bigint(17), make_bigint(11)],
        ];
        let r1 = lll_reduce(&basis).expect("first run");
        let r2 = lll_reduce(&basis).expect("second run");
        assert_eq!(r1, r2, "LLL reduction should be deterministic");
    }

    #[test]
    fn verify_lll_rejects_different_lattice() {
        let input = vec![vec![make_bigint(2)], vec![make_bigint(0)]];
        let output = vec![vec![make_bigint(3)], vec![make_bigint(0)]];
        assert!(!verify_lll(&input, &output));
    }

    #[test]
    fn verify_lll_rejects_same_conditions_different_lattice() {
        // Regression: output satisfies LLL conditions but generates different lattice (determinants 6 vs 5).
        let input = vec![
            vec![make_bigint(2), make_bigint(0)],
            vec![make_bigint(0), make_bigint(3)],
        ];
        let output = vec![
            vec![make_bigint(1), make_bigint(0)],
            vec![make_bigint(0), make_bigint(5)],
        ];
        assert!(!verify_lll(&input, &output));
        // The input itself is LLL-reduced and generates its own lattice.
        assert!(verify_lll(&input, &input));
    }

    #[test]
    fn verify_lll_accepts_permuted_same_lattice() {
        // Same lattice, different input row order; output order (shorter first) is LLL-reduced.
        let input = vec![
            vec![make_bigint(0), make_bigint(3)],
            vec![make_bigint(2), make_bigint(0)],
        ];
        let output = vec![
            vec![make_bigint(2), make_bigint(0)],
            vec![make_bigint(0), make_bigint(3)],
        ];
        assert!(verify_lll(&input, &output));
    }

    #[test]
    fn verify_lll_rejects_ragged_rows() {
        let input = vec![
            vec![make_bigint(2), make_bigint(0)],
            vec![make_bigint(0), make_bigint(3)],
        ];
        let output = vec![vec![make_bigint(2), make_bigint(0), make_bigint(0)]];
        assert!(!verify_lll(&input, &output));
    }

    #[test]
    fn verify_lll_rejects_wrong_dimension() {
        let input = vec![vec![make_bigint(1), make_bigint(0)]];
        let output = vec![vec![make_bigint(1)]];
        assert!(!verify_lll(&input, &output));
    }
}
