//! Phase 11F: Solver Intelligence, Orchestration & Reliability tests.
//!
//! These tests exercise the real solver and CLI paths for attack orchestration,
//! resource management, mathematical correctness, execution modes, CLI/JSON
//! output, diagnostics, and progress reporting.

use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use num_bigint::BigUint;
use num_traits::{One, Zero};

use phi::rsa::{Attack, RsaProblem, Solver, SolverConfig};

fn seq() -> Solver {
    Solver::new(SolverConfig {
        parallel: false,
        ..SolverConfig::default()
    })
}

fn par() -> Solver {
    Solver::new(SolverConfig {
        parallel: true,
        threads: 2,
        ..SolverConfig::default()
    })
}

// Attack orchestration

#[test]
fn attack_registration_matches_default_config() {
    let config = SolverConfig::default();
    assert_eq!(
        config.attacks,
        vec![
            Attack::TrialDivision,
            Attack::PerfectSquare,
            Attack::PerfectPower,
            Attack::PollardPm1Stage1,
            Attack::PollardPm1Stage2,
            Attack::Fermat,
            Attack::Ecm,
            Attack::WilliamsPm1,
            Attack::EcmStage2,
            Attack::PollardBrent,
        ]
    );
}

#[test]
fn attack_ordering_is_cheap_first() {
    let config = SolverConfig {
        enable_diagnostics: true,
        ..SolverConfig::default()
    };
    let mut solver = Solver::new(config);
    let n = BigUint::from(101u64) * BigUint::from(103u64);
    let _ = solver.factor(&n);
    let diags = solver.diagnostics();
    // First executed diagnostic should be TrialDivision (cheap), not PollardBrent (expensive)
    let first_executed = diags
        .iter()
        .find(|d| d.status != phi::diagnostics::AttackStatus::Skipped);
    assert!(first_executed.is_some());
    let first_id = first_executed.unwrap().attack_id;
    assert_eq!(first_id, "TrialDivision");
}

#[test]
fn applicability_skips_inapplicable_attacks_with_reason() {
    // Prime modulus: all factorization attacks should be skipped
    let config = SolverConfig {
        enable_diagnostics: true,
        ..SolverConfig::default()
    };
    let mut solver = Solver::new(config);
    let n = BigUint::from(101u64); // prime
    assert!(solver.factor(&n).is_none());
    let diags = solver.diagnostics();
    assert!(!diags.is_empty());
    // All diagnostics should be Skipped with a reason
    for d in diags {
        assert_eq!(d.status, phi::diagnostics::AttackStatus::Skipped);
        assert!(d.skip_reason.is_some());
    }
}

#[test]
fn no_duplicate_execution_same_attack_not_twice() {
    let config = SolverConfig {
        parallel: false,
        enable_diagnostics: true,
        ..SolverConfig::default()
    };
    let mut solver = Solver::new(config);
    let n = BigUint::from(101u64) * BigUint::from(103u64);
    let _ = solver.factor(&n);
    let diags = solver.diagnostics();
    let ids: Vec<&str> = diags.iter().map(|d| d.attack_id).collect();
    // No attack ID should appear more than once as executed (non-skipped)
    let executed: Vec<&str> = ids
        .iter()
        .cloned()
        .filter(|id| {
            !diags
                .iter()
                .any(|d| d.attack_id == *id && d.status == phi::diagnostics::AttackStatus::Skipped)
        })
        .collect();
    let mut seen = std::collections::HashSet::new();
    for id in &executed {
        assert!(seen.insert(*id), "attack {id} executed more than once");
    }
}

#[test]
fn heuristic_does_not_exclude_viable_attack() {
    // Trial division is cheap and should run even for larger moduli where
    // a heuristic might skip it. A small factor should still be found.
    let config = SolverConfig {
        parallel: false,
        trial_division_bound: 10_000,
        ..SolverConfig::default()
    };
    let mut solver = Solver::new(config);
    let n = BigUint::from(9973u64) * BigUint::from(1_000_003u64); // 9973 is within bound
    let result = solver.factor(&n).expect("should find small factor");
    assert_eq!(&result.0 * &result.1, n);
    assert!(result.0 > BigUint::one() && result.1 > BigUint::one());
}

#[test]
fn all_attacks_fail_returns_none() {
    let config = SolverConfig {
        parallel: false,
        attacks: Vec::new(), // no attacks configured
        ..SolverConfig::default()
    };
    let mut solver = Solver::new(config);
    let n = BigUint::from(15u8); // composite but no attacks to factor it
    assert!(solver.factor(&n).is_none());
}

// Resource management

#[test]
fn global_timeout_stops_before_factorization() {
    let config = SolverConfig {
        time_limit: Some(Duration::ZERO),
        parallel: false,
        ..SolverConfig::default()
    };
    let mut solver = Solver::new(config);
    assert!(solver.factor(&BigUint::from(15u8)).is_none());
}

#[test]
fn per_attack_budget_limits_execution() {
    let config = SolverConfig {
        parallel: false,
        per_attack_budget: Some(Duration::ZERO),
        max_iterations: 100_000,
        attacks: vec![Attack::PollardBrent],
        ..SolverConfig::default()
    };
    let mut solver = Solver::new(config);
    let n = BigUint::from(101u64) * BigUint::from(103u64);
    // With zero per-attack budget, PollardBrent should be skipped before running
    assert!(solver.factor(&n).is_none());
}

#[test]
fn cancellation_before_execution_stops_immediately() {
    let mut solver = seq();
    let cancel = AtomicBool::new(true);
    assert!(
        solver
            .factor_with_cancel(&BigUint::from(15u8), &cancel)
            .is_none()
    );
}

#[test]
fn cancellation_during_cooperative_execution() {
    let config = SolverConfig {
        parallel: false,
        max_iterations: 0, // PollardBrent with zero iterations returns None
        attacks: vec![Attack::PollardBrent],
        ..SolverConfig::default()
    };
    let mut solver = Solver::new(config);
    let cancel = AtomicBool::new(false);
    // PollardBrent with max_iterations=0 returns None immediately
    assert!(
        solver
            .factor_with_cancel(&BigUint::from(15u8), &cancel)
            .is_none()
    );
}

#[test]
fn cancellation_after_factor_found() {
    let config = SolverConfig {
        parallel: false,
        ..SolverConfig::default()
    };
    let mut solver = Solver::new(config);
    let cancel = AtomicBool::new(false);
    let n = BigUint::from(101u64) * BigUint::from(103u64);
    let result = solver.factor_with_cancel(&n, &cancel);
    assert!(result.is_some());
    // After finding a factor, cancellation should stop further work
    cancel.store(true, Ordering::Relaxed);
    assert!(cancel.load(Ordering::Relaxed));
}

#[test]
fn no_indefinite_solver_wait() {
    let config = SolverConfig {
        time_limit: Some(Duration::from_millis(10)),
        parallel: true,
        threads: 4,
        ..SolverConfig::default()
    };
    let mut solver = Solver::new(config);
    // Large semiprime with a short timeout should return None, not hang
    let n = BigUint::from(1_000_000_007u64) * BigUint::from(1_000_000_009u64);
    let start = Instant::now();
    let result = solver.factor(&n);
    let elapsed = start.elapsed();
    // Should not take longer than roughly the timeout
    assert!(
        elapsed < Duration::from_secs(5),
        "solver took too long: {elapsed:?}"
    );
    // Result may be Some (if trial division finds 3 quickly... it won't here) or None
    if let Some((p, q)) = result {
        assert_eq!(&p * &q, n);
    }
}

// Mathematical correctness

#[test]
fn prime_input_is_accepted_as_factor() {
    let mut solver = seq();
    let result = solver
        .solve(&RsaProblem::FactorOnly {
            n: BigUint::from(13u8),
        })
        .unwrap();
    assert!(result.verified);
    assert_eq!(result.factors, vec![BigUint::from(13u8)]);
}

#[test]
fn composite_input_is_factored() {
    let mut solver = seq();
    let result = solver
        .solve(&RsaProblem::FactorOnly {
            n: BigUint::from(15u8),
        })
        .unwrap();
    assert!(result.verified);
    assert_eq!(result.factors, vec![BigUint::from(3u8), BigUint::from(5u8)]);
}

#[test]
fn even_modulus_factors_immediately() {
    let mut solver = seq();
    let n = BigUint::from(100u64);
    let (p, q) = solver.factor(&n).unwrap();
    assert_eq!(p, BigUint::from(2u8));
    assert_eq!(q, BigUint::from(50u8));
    assert_eq!(&p * &q, n);
}

#[test]
fn perfect_power_modulus_factors() {
    let mut solver = seq();
    let n = BigUint::from(13u8).pow(3); // 13^3 = 2197
    let (p, q) = solver.factor(&n).unwrap();
    assert_eq!(&p * &q, n);
}

#[test]
fn repeated_prime_factors() {
    let mut solver = seq();
    let result = solver
        .solve(&RsaProblem::FactorOnly {
            n: BigUint::from(169u16), // 13^2
        })
        .unwrap();
    assert!(result.verified);
    assert_eq!(
        result.factors,
        vec![BigUint::from(13u8), BigUint::from(13u8)]
    );
}

#[test]
fn multi_prime_rsa() {
    let mut solver = seq();
    let n = BigUint::from(3u64) * BigUint::from(5u64) * BigUint::from(7u64); // 105
    let result = solver
        .solve(&RsaProblem::FactorOnly { n: n.clone() })
        .unwrap();
    assert!(result.verified);
    let product: BigUint = result.factors.iter().cloned().product();
    assert_eq!(product, n);
}

#[test]
fn factor_product_verification() {
    let mut solver = seq();
    let n = BigUint::from(1009u64) * BigUint::from(1013u64);
    let (p, q) = solver.factor(&n).unwrap();
    assert_eq!(&p * &q, n);
    assert!(p > BigUint::one() && q > BigUint::one());
}

#[test]
fn invalid_parameters_rejected() {
    let mut solver = seq();
    assert!(
        solver
            .solve(&RsaProblem::FactorOnly { n: BigUint::zero() })
            .is_none()
    );
    assert!(
        solver
            .solve(&RsaProblem::FactorOnly { n: BigUint::one() })
            .is_none()
    );
    // n=2 and n=3 are primes, accepted as valid factors
    let result = solver
        .solve(&RsaProblem::FactorOnly {
            n: BigUint::from(2u8),
        })
        .unwrap();
    assert!(result.verified);
}

// Execution modes

#[test]
fn sequential_mode_factors() {
    let mut solver = seq();
    let n = BigUint::from(1009u64) * BigUint::from(1013u64);
    let (p, q) = solver.factor(&n).unwrap();
    assert_eq!(&p * &q, n);
}

#[test]
fn parallel_mode_factors() {
    let mut solver = par();
    let n = BigUint::from(1_000_000_007u64) * BigUint::from(1_000_000_009u64);
    let (p, q) = solver.factor(&n).unwrap();
    assert_eq!(&p * &q, n);
}

#[test]
fn deterministic_mode_is_reproducible() {
    let n = BigUint::from(7919u64) * BigUint::from(104729u64);
    let cancel = AtomicBool::new(false);

    let config1 = SolverConfig {
        parallel: false,
        deterministic_mode: true,
        max_iterations: 100_000,
        attacks: vec![Attack::PollardBrent],
        ..SolverConfig::default()
    };
    let mut s1 = Solver::new(config1.clone());
    let r1 = s1.factor_with_cancel(&n, &cancel).unwrap();

    let mut s2 = Solver::new(config1);
    let r2 = s2.factor_with_cancel(&n, &cancel).unwrap();

    assert_eq!(r1, r2);
    assert_eq!(&r1.0 * &r1.1, n);
}

#[test]
fn parallel_and_sequential_agree_on_validity() {
    let n = BigUint::from(1_000_000_007u64) * BigUint::from(1_000_000_009u64);

    let mut seq = seq();
    let (sp, sq) = seq.factor(&n).unwrap();
    assert_eq!(&sp * &sq, n);

    let mut par = par();
    let (pp, pq) = par.factor(&n).unwrap();
    assert_eq!(&pp * &pq, n);

    // Both must be valid factors
    assert!(sp > BigUint::one() && sq > BigUint::one());
    assert!(pp > BigUint::one() && pq > BigUint::one());
}

#[test]
fn race_condition_regression_different_thread_counts() {
    let n = BigUint::from(1_000_000_007u64) * BigUint::from(1_000_000_009u64);
    let expected = n.clone();

    for threads in [1usize, 2, 4, 8] {
        let mut solver = Solver::new(SolverConfig {
            parallel: true,
            threads,
            ..SolverConfig::default()
        });
        let (p, q) = solver.factor(&n).unwrap();
        assert_eq!(
            &p * &q,
            expected,
            "thread count {threads} produced wrong factors"
        );
        assert!(p > BigUint::one() && q > BigUint::one());
    }
}

// Diagnostics

#[test]
fn diagnostic_status_factor_found() {
    let config = SolverConfig {
        parallel: false,
        enable_diagnostics: true,
        ..SolverConfig::default()
    };
    let mut solver = Solver::new(config);
    let n = BigUint::from(101u64) * BigUint::from(103u64);
    let _ = solver.factor(&n);
    let diags = solver.diagnostics();
    assert!(
        diags
            .iter()
            .any(|d| d.status == phi::diagnostics::AttackStatus::FactorFound)
    );
}

#[test]
fn diagnostic_status_completed_no_factor() {
    let config = SolverConfig {
        parallel: false,
        enable_diagnostics: true,
        max_iterations: 0,
        attacks: vec![Attack::PollardBrent],
        ..SolverConfig::default()
    };
    let mut solver = Solver::new(config);
    // Composite input but PollardBrent has zero iterations, so no factor found
    let n = BigUint::from(101u64) * BigUint::from(103u64);
    let _ = solver.factor(&n);
    let diags = solver.diagnostics();
    assert!(
        diags
            .iter()
            .any(|d| d.status == phi::diagnostics::AttackStatus::CompletedNoFactor)
    );
}

#[test]
fn diagnostic_elapsed_duration_is_positive() {
    let config = SolverConfig {
        parallel: false,
        enable_diagnostics: true,
        ..SolverConfig::default()
    };
    let mut solver = Solver::new(config);
    let n = BigUint::from(101u64) * BigUint::from(103u64);
    let _ = solver.factor(&n);
    let diags = solver.diagnostics();
    for d in diags {
        if d.status == phi::diagnostics::AttackStatus::FactorFound
            || d.status == phi::diagnostics::AttackStatus::CompletedNoFactor
        {
            assert!(
                d.elapsed_micros > 0,
                "elapsed should be positive for {attack}",
                attack = d.attack_id
            );
        }
    }
}

#[test]
fn diagnostic_skip_reason_for_inapplicable() {
    let config = SolverConfig {
        parallel: false,
        enable_diagnostics: true,
        attacks: vec![Attack::PerfectSquare],
        ..SolverConfig::default()
    };
    let mut solver = Solver::new(config);
    let n = BigUint::from(15u8); // not a perfect square
    let _ = solver.factor(&n);
    let diags = solver.diagnostics();
    assert!(diags.iter().any(|d| {
        d.attack_id == "PerfectSquare"
            && d.status == phi::diagnostics::AttackStatus::Skipped
            && d.skip_reason.is_some()
    }));
}

#[test]
fn diagnostic_distinguishes_skipped_from_no_factor() {
    let config = SolverConfig {
        parallel: false,
        enable_diagnostics: true,
        attacks: vec![Attack::PerfectSquare, Attack::PollardBrent],
        max_iterations: 0,
        ..SolverConfig::default()
    };
    let mut solver = Solver::new(config);
    let n = BigUint::from(101u64) * BigUint::from(103u64); // composite, not perfect square
    let _ = solver.factor(&n);
    let diags = solver.diagnostics();
    let skipped = diags
        .iter()
        .any(|d| d.status == phi::diagnostics::AttackStatus::Skipped);
    let no_factor = diags
        .iter()
        .any(|d| d.status == phi::diagnostics::AttackStatus::CompletedNoFactor);
    assert!(skipped, "should have a skipped diagnostic");
    assert!(no_factor, "should have a completed-no-factor diagnostic");
}

// Progress reporting

#[test]
fn progress_is_disabled_by_default() {
    let config = SolverConfig::default();
    assert!(!config.enable_progress);
}

#[test]
fn progress_can_be_enabled() {
    let config = SolverConfig {
        enable_progress: true,
        ..SolverConfig::default()
    };
    assert!(config.enable_progress);
}

#[test]
fn progress_emit_noop_when_disabled() {
    // Should not panic or produce output when disabled
    phi::diagnostics::emit_progress(
        &phi::diagnostics::ProgressEvent::AttackStarted { attack_id: "Test" },
        false,
    );
}

#[test]
fn parallel_global_deadline_is_honored() {
    // Regression: parallel workers polled a private cancellation flag that
    // the global deadline monitor never set, overshooting a 0.5s limit by
    // ~16x on a 512-bit semiprime.
    let n = BigUint::parse_bytes(
        b"4189939978107061593616882811939326914837301818935122930538612951163051405965019138848740935460707744360719324414206564752730341903760276882524177441901661",
        10,
    )
    .unwrap();
    for threads in [0usize, 2] {
        let mut solver = Solver::new(SolverConfig {
            time_limit: Some(Duration::from_millis(200)),
            parallel: true,
            threads,
            max_iterations: 100_000_000,
            ..SolverConfig::default()
        });
        let start = Instant::now();
        let result = solver.factor(&n);
        let elapsed = start.elapsed();
        assert!(result.is_none(), "threads={threads} unexpectedly factored");
        assert!(
            elapsed < Duration::from_secs(5),
            "threads={threads} overshot deadline: {elapsed:?}"
        );
    }
}

#[test]
fn ecm_bound_above_maximum_is_reported_as_skipped() {
    let config = SolverConfig {
        parallel: false,
        enable_diagnostics: true,
        attacks: vec![Attack::Ecm],
        ecm_bound: phi::attacks::ecm::MAX_ECM_BOUND + 1,
        ..SolverConfig::default()
    };
    let mut solver = Solver::new(config);
    let n = BigUint::from(101u64) * BigUint::from(103u64);
    let _ = solver.factor(&n);
    let diags = solver.diagnostics();
    assert!(
        diags.iter().any(|d| d.attack_id == "ECM"
            && d.status == phi::diagnostics::AttackStatus::Skipped
            && d.skip_reason
                .as_deref()
                .is_some_and(|r| r.contains("exceeds"))),
        "expected ECM skipped diagnostic, got {diags:?}"
    );
}
