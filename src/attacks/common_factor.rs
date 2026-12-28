use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::One;

struct ProductNode {
    product: BigUint,
    index: Option<usize>,
    left: Option<Box<ProductNode>>,
    right: Option<Box<ProductNode>>,
}

fn build_product_tree(values: &[(usize, BigUint)]) -> ProductNode {
    if values.len() == 1 {
        return ProductNode {
            product: values[0].1.clone(),
            index: Some(values[0].0),
            left: None,
            right: None,
        };
    }

    let middle = values.len() / 2;
    let left = Box::new(build_product_tree(&values[..middle]));
    let right = Box::new(build_product_tree(&values[middle..]));

    ProductNode {
        product: &left.product * &right.product,
        index: None,
        left: Some(left),
        right: Some(right),
    }
}

fn collect_remainders(node: &ProductNode, remainder: &BigUint, output: &mut Vec<(usize, BigUint)>) {
    if let Some(index) = node.index {
        output.push((index, remainder.clone()));
        return;
    }

    for child in [node.left.as_deref(), node.right.as_deref()]
        .into_iter()
        .flatten()
    {
        let square = &child.product * &child.product;
        let child_remainder = remainder % &square;
        collect_remainders(child, &child_remainder, output);
    }
}

pub fn find_shared_factor_components(moduli: &[BigUint]) -> Vec<(usize, BigUint, BigUint)> {
    let values: Vec<(usize, BigUint)> = moduli
        .iter()
        .enumerate()
        .filter(|(_, modulus)| modulus.bits() > 1)
        .map(|(index, modulus)| (index, modulus.clone()))
        .collect();

    if values.len() < 2 {
        return Vec::new();
    }

    let tree = build_product_tree(&values);
    let mut remainders = Vec::with_capacity(values.len());
    collect_remainders(&tree, &tree.product, &mut remainders);
    remainders.sort_by_key(|(index, _)| *index);

    let mut components = Vec::new();
    for (index, remainder) in remainders {
        let modulus = &moduli[index];
        let quotient = &remainder / modulus;
        let factor = quotient.gcd(modulus);

        if factor.is_one() {
            continue;
        }

        if factor == *modulus {
            // Batch GCD collapsed to whole modulus; fall back to pairwise GCDs and emit all shared factors.
            let mut seen: Vec<BigUint> = Vec::new();
            for (other_index, other) in moduli.iter().enumerate() {
                if other_index == index || other <= &BigUint::one() || other == modulus {
                    continue;
                }

                let pair_factor = modulus.gcd(other);
                if pair_factor > BigUint::one()
                    && pair_factor < *modulus
                    && pair_factor < *other
                    && !seen.contains(&pair_factor)
                {
                    let cofactor = modulus / &pair_factor;
                    if &pair_factor * &cofactor == *modulus {
                        seen.push(pair_factor.clone());
                        components.push((index, pair_factor, cofactor));
                    }
                }
            }
            continue;
        }

        if factor > BigUint::one() && factor < *modulus {
            let cofactor = modulus / &factor;
            if &factor * &cofactor == *modulus {
                components.push((index, factor, cofactor));
            }
        }
    }

    components
}

pub fn find_shared_factor(moduli: &[BigUint]) -> Option<(usize, usize, BigUint, BigUint, BigUint)> {
    let components = find_shared_factor_components(moduli);

    for (component_index, (i, _, _)) in components.iter().enumerate() {
        for (j, _, _) in components.iter().skip(component_index + 1) {
            let n_i = &moduli[*i];
            let n_j = &moduli[*j];
            let factor = n_i.gcd(n_j);

            if factor > BigUint::one() && factor < *n_i && factor < *n_j {
                let q_i = n_i / &factor;
                let q_j = n_j / &factor;
                return Some((*i, *j, factor, q_i, q_j));
            }
        }
    }

    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_shared_prime_between_two_moduli() {
        let n1 = BigUint::from(101u64) * BigUint::from(103u64);
        let n2 = BigUint::from(101u64) * BigUint::from(107u64);
        let n3 = BigUint::from(109u64) * BigUint::from(113u64);

        let result = find_shared_factor(&[n1, n2, n3]).expect("shared factor found");
        let (i, j, g, q_i, q_j) = result;
        assert_eq!(i, 0);
        assert_eq!(j, 1);
        assert_eq!(g, BigUint::from(101u64));
        assert_eq!(q_i, BigUint::from(103u64));
        assert_eq!(q_j, BigUint::from(107u64));
    }

    #[test]
    fn batch_gcd_finds_all_compromised_moduli() {
        let moduli = vec![
            BigUint::from(101u64) * BigUint::from(103u64),
            BigUint::from(101u64) * BigUint::from(107u64),
            BigUint::from(109u64) * BigUint::from(113u64),
        ];

        let components = find_shared_factor_components(&moduli);
        assert_eq!(components.len(), 2);
        assert_eq!(
            components[0],
            (0, BigUint::from(101u64), BigUint::from(103u64))
        );
        assert_eq!(
            components[1],
            (1, BigUint::from(101u64), BigUint::from(107u64))
        );
    }

    #[test]
    fn batch_gcd_handles_multiple_shared_factors_in_one_modulus() {
        let moduli = vec![
            BigUint::from(3u8) * BigUint::from(5u8) * BigUint::from(17u8),
            BigUint::from(3u8) * BigUint::from(7u8),
            BigUint::from(5u8) * BigUint::from(11u8),
        ];

        let components = find_shared_factor_components(&moduli);
        assert_eq!(components.len(), 3);
        assert_eq!(components[0].0, 0);
        assert_eq!(components[0].1, BigUint::from(15u8));
        assert_eq!(components[0].2, BigUint::from(17u8));
    }

    #[test]
    fn fallback_reports_each_shared_prime_of_a_modulus() {
        // Regression: modulus 0 shares both primes with other moduli; fallback reports both shared primes.
        let moduli = vec![
            BigUint::from(101u64) * BigUint::from(103u64),
            BigUint::from(101u64) * BigUint::from(107u64),
            BigUint::from(103u64) * BigUint::from(109u64),
        ];
        let components = find_shared_factor_components(&moduli);
        assert!(
            components.contains(&(0, BigUint::from(101u64), BigUint::from(103u64))),
            "missing (0,101,103) in {components:?}"
        );
        assert!(
            components.contains(&(0, BigUint::from(103u64), BigUint::from(101u64))),
            "missing (0,103,101) in {components:?}"
        );
    }

    #[test]
    fn pairwise_coprime_moduli_return_none() {
        let n1 = BigUint::from(101u64) * BigUint::from(103u64);
        let n2 = BigUint::from(107u64) * BigUint::from(109u64);
        let n3 = BigUint::from(113u64) * BigUint::from(127u64);

        assert!(find_shared_factor(&[n1, n2, n3]).is_none());
    }

    #[test]
    fn identical_moduli_return_none() {
        let n = BigUint::from(101u64) * BigUint::from(103u64);
        assert!(find_shared_factor(&[n.clone(), n.clone()]).is_none());
    }

    #[test]
    fn empty_and_single_modulus_return_none() {
        assert!(find_shared_factor(&[]).is_none());
        assert!(find_shared_factor(&[BigUint::from(101u64) * BigUint::from(103u64)]).is_none());
    }

    #[test]
    fn trivial_moduli_are_skipped() {
        let n1 = BigUint::from(101u64) * BigUint::from(103u64);
        assert!(find_shared_factor(&[BigUint::from(0u8), n1.clone()]).is_none());
        assert!(find_shared_factor(&[BigUint::from(1u8), n1.clone()]).is_none());
    }
}
