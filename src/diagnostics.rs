//! Attack diagnostics and metadata for the PHI solver.
//!
//! Provides structured tracking of attack execution, including status,
//! elapsed time, parameters used, skip reasons, and failure categories.

use serde::{Deserialize, Serialize};
use std::io::IsTerminal;
use std::time::Duration;

/// Cost tier for an attack, used for intelligent ordering.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum AttackCostTier {
    /// Very inexpensive (< 1ms typically): even check, perfect square
    Cheap,
    /// Moderate cost (1ms-1s typically): trial division, p-1 stage 1
    Moderate,
    /// Expensive (> 1s typically): ECM, Pollard-Brent, Fermat, Williams p+1
    Expensive,
}

/// Status of an individual attack execution.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum AttackStatus {
    /// Attack has not been executed yet.
    NotStarted,
    /// Attack was skipped due to applicability or configuration.
    Skipped,
    /// Attack executed but found no factor.
    CompletedNoFactor,
    /// Attack found a valid factor.
    FactorFound,
    /// Attack exceeded its time budget.
    TimedOut,
    /// Attack was cancelled.
    Cancelled,
    /// Attack encountered an error.
    Failed,
}

/// Metadata describing an attack's characteristics.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AttackMetadata {
    /// Stable identifier for the attack.
    pub id: &'static str,
    /// Human-readable name.
    pub name: &'static str,
    /// Computational cost tier.
    pub cost_tier: AttackCostTier,
    /// Whether the attack is deterministic (same input always produces same output).
    pub deterministic: bool,
    /// Whether the attack is safe to run in parallel with other attacks.
    pub parallel_safe: bool,
    /// Whether the attack requires user-provided parameters.
    pub requires_params: bool,
    /// Conditions under which this attack is mathematically applicable.
    pub applicable_conditions: Vec<&'static str>,
}

/// Diagnostic record for a single attack execution.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AttackDiagnostic {
    /// Attack identifier.
    pub attack_id: &'static str,
    /// Execution status.
    pub status: AttackStatus,
    /// Elapsed time in microseconds.
    pub elapsed_micros: u128,
    /// Parameters used, if any.
    pub params_used: Option<String>,
    /// Reason the attack was skipped, if applicable.
    pub skip_reason: Option<String>,
    /// Failure category, if the attack failed.
    pub failure_category: Option<String>,
}

/// Map each Attack variant to its metadata.
pub fn attack_metadata(attack: &crate::rsa::Attack) -> AttackMetadata {
    match attack {
        crate::rsa::Attack::TrialDivision => AttackMetadata {
            id: "TrialDivision",
            name: "Trial Division",
            cost_tier: AttackCostTier::Cheap,
            deterministic: true,
            parallel_safe: true,
            requires_params: false,
            applicable_conditions: vec!["composite modulus"],
        },
        crate::rsa::Attack::PerfectSquare => AttackMetadata {
            id: "PerfectSquare",
            name: "Perfect Square",
            cost_tier: AttackCostTier::Cheap,
            deterministic: true,
            parallel_safe: true,
            requires_params: false,
            applicable_conditions: vec!["perfect square modulus"],
        },
        crate::rsa::Attack::PerfectPower => AttackMetadata {
            id: "PerfectPower",
            name: "Perfect Power",
            cost_tier: AttackCostTier::Cheap,
            deterministic: true,
            parallel_safe: true,
            requires_params: false,
            applicable_conditions: vec!["perfect power modulus"],
        },
        crate::rsa::Attack::PollardBrent => AttackMetadata {
            id: "PollardBrent",
            name: "Pollard-Brent",
            cost_tier: AttackCostTier::Expensive,
            deterministic: false,
            parallel_safe: true,
            requires_params: false,
            applicable_conditions: vec!["composite modulus"],
        },
        crate::rsa::Attack::PollardPm1Stage1 => AttackMetadata {
            id: "PollardPm1Stage1",
            name: "Pollard p-1 Stage 1",
            cost_tier: AttackCostTier::Moderate,
            deterministic: true,
            parallel_safe: true,
            requires_params: false,
            applicable_conditions: vec!["p-1 is B-smooth for some factor p"],
        },
        crate::rsa::Attack::PollardPm1Stage2 => AttackMetadata {
            id: "PollardPm1Stage2",
            name: "Pollard p-1 Stage 2",
            cost_tier: AttackCostTier::Moderate,
            deterministic: true,
            parallel_safe: true,
            requires_params: false,
            applicable_conditions: vec!["p-1 has one large prime factor"],
        },
        crate::rsa::Attack::Ecm => AttackMetadata {
            id: "ECM",
            name: "Elliptic Curve Method Stage 1",
            cost_tier: AttackCostTier::Expensive,
            deterministic: false,
            parallel_safe: true,
            requires_params: false,
            applicable_conditions: vec!["composite modulus"],
        },
        crate::rsa::Attack::EcmStage2 => AttackMetadata {
            id: "EcmStage2",
            name: "Elliptic Curve Method Stage 2",
            cost_tier: AttackCostTier::Expensive,
            deterministic: false,
            parallel_safe: true,
            requires_params: false,
            applicable_conditions: vec!["composite modulus"],
        },
        crate::rsa::Attack::Fermat => AttackMetadata {
            id: "Fermat",
            name: "Fermat Factorization",
            cost_tier: AttackCostTier::Expensive,
            deterministic: true,
            parallel_safe: true,
            requires_params: false,
            applicable_conditions: vec!["close prime factors"],
        },
        crate::rsa::Attack::WilliamsPm1 => AttackMetadata {
            id: "WilliamsPm1",
            name: "Williams p+1",
            cost_tier: AttackCostTier::Expensive,
            deterministic: false,
            parallel_safe: true,
            requires_params: false,
            applicable_conditions: vec!["p+1 is B-smooth for some factor p"],
        },
    }
}

/// Return attack metadata ordered by cost tier (cheapest first),
/// then by a fixed secondary order for deterministic scheduling.
pub fn ordered_attack_metadata(attacks: &[crate::rsa::Attack]) -> Vec<AttackMetadata> {
    let mut metas: Vec<AttackMetadata> = attacks.iter().map(attack_metadata).collect();
    metas.sort_by_key(|a| a.cost_tier);
    metas
}

/// Create a diagnostic record for an attack that was skipped.
pub fn skipped_diagnostic(attack_id: &'static str, reason: &'static str) -> AttackDiagnostic {
    AttackDiagnostic {
        attack_id,
        status: AttackStatus::Skipped,
        elapsed_micros: 0,
        params_used: None,
        skip_reason: Some(reason.to_owned()),
        failure_category: None,
    }
}

/// Create a diagnostic record for an attack that found no factor.
pub fn no_factor_diagnostic(
    attack_id: &'static str,
    elapsed_micros: u128,
    params_used: Option<String>,
) -> AttackDiagnostic {
    AttackDiagnostic {
        attack_id,
        status: AttackStatus::CompletedNoFactor,
        elapsed_micros,
        params_used,
        skip_reason: None,
        failure_category: None,
    }
}

/// Create a diagnostic record for an attack that found a factor.
pub fn factor_found_diagnostic(
    attack_id: &'static str,
    elapsed_micros: u128,
    params_used: Option<String>,
) -> AttackDiagnostic {
    AttackDiagnostic {
        attack_id,
        status: AttackStatus::FactorFound,
        elapsed_micros,
        params_used,
        skip_reason: None,
        failure_category: None,
    }
}

/// Create a diagnostic record for an attack that timed out.
pub fn timed_out_diagnostic(
    attack_id: &'static str,
    elapsed_micros: u128,
    params_used: Option<String>,
) -> AttackDiagnostic {
    AttackDiagnostic {
        attack_id,
        status: AttackStatus::TimedOut,
        elapsed_micros,
        params_used,
        skip_reason: None,
        failure_category: Some("timeout".to_owned()),
    }
}

/// Create a diagnostic record for an attack that was cancelled.
pub fn cancelled_diagnostic(
    attack_id: &'static str,
    elapsed_micros: u128,
    params_used: Option<String>,
) -> AttackDiagnostic {
    AttackDiagnostic {
        attack_id,
        status: AttackStatus::Cancelled,
        elapsed_micros,
        params_used,
        skip_reason: None,
        failure_category: Some("cancelled".to_owned()),
    }
}

/// Create a diagnostic record for an attack that failed.
pub fn failed_diagnostic(
    attack_id: &'static str,
    elapsed_micros: u128,
    params_used: Option<String>,
    category: &'static str,
) -> AttackDiagnostic {
    AttackDiagnostic {
        attack_id,
        status: AttackStatus::Failed,
        elapsed_micros,
        params_used,
        skip_reason: None,
        failure_category: Some(category.to_owned()),
    }
}

/// Convert a Duration to microseconds.
pub fn duration_to_micros(d: Duration) -> u128 {
    (d.as_secs() as u128) * 1_000_000 + (d.subsec_micros() as u128)
}

/// Progress event emitted when progress reporting is enabled.
/// Events are sent to stderr to avoid corrupting JSON stdout.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProgressEvent {
    /// An attack has started execution.
    AttackStarted { attack_id: &'static str },
    /// An attack has completed execution.
    AttackCompleted {
        attack_id: &'static str,
        status: AttackStatus,
        elapsed_micros: u128,
    },
}

/// Emit a progress event to stderr as a JSON line. No-op if disabled.
pub fn emit_progress(event: &ProgressEvent, enabled: bool) {
    if enabled {
        let json = serde_json::to_string(event).unwrap_or_else(|_| format!("{event:?}"));
        eprintln!("{json}");
    }
}

/// Emit a progress event to stderr as a short human-readable trace line.
/// Color is used only when stderr is a terminal and NO_COLOR is unset.
pub fn emit_progress_human(event: &ProgressEvent) {
    let color = std::io::stderr().is_terminal() && std::env::var_os("NO_COLOR").is_none();
    let dim = |s: &str| {
        if color {
            format!("\x1b[2m{s}\x1b[0m")
        } else {
            s.to_owned()
        }
    };
    let paint = |code: &str, s: &str| {
        if color {
            format!("\x1b[{code}m{s}\x1b[0m")
        } else {
            s.to_owned()
        }
    };
    match event {
        ProgressEvent::AttackStarted { attack_id } => {
            eprintln!("  {} {}", paint("36", "→"), attack_id);
        }
        ProgressEvent::AttackCompleted {
            attack_id,
            status,
            elapsed_micros,
        } => {
            let secs = *elapsed_micros as f64 / 1_000_000.0;
            let (mark, word) = match status {
                AttackStatus::FactorFound => ("✓", "found factor"),
                AttackStatus::CompletedNoFactor => ("·", "no factor"),
                AttackStatus::TimedOut => ("!", "timed out"),
                AttackStatus::Cancelled => ("!", "cancelled"),
                AttackStatus::Failed => ("✗", "failed"),
                AttackStatus::Skipped => ("·", "skipped"),
                AttackStatus::NotStarted => ("·", "not started"),
            };
            let mark = match status {
                AttackStatus::FactorFound => paint("1;32", mark),
                AttackStatus::CompletedNoFactor => dim(mark),
                _ => paint("33", mark),
            };
            eprintln!(
                "  {} {}  {}  {}",
                mark,
                attack_id,
                word,
                dim(&format!("{secs:.2}s"))
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cost_tier_ordering() {
        assert!(AttackCostTier::Cheap < AttackCostTier::Moderate);
        assert!(AttackCostTier::Moderate < AttackCostTier::Expensive);
    }

    #[test]
    fn attack_metadata_trial_division() {
        let attack = crate::rsa::Attack::TrialDivision;
        let meta = attack_metadata(&attack);
        assert_eq!(meta.id, "TrialDivision");
        assert_eq!(meta.cost_tier, AttackCostTier::Cheap);
        assert!(meta.deterministic);
        assert!(meta.parallel_safe);
        assert!(!meta.requires_params);
    }

    #[test]
    fn attack_metadata_pollard_brent() {
        let attack = crate::rsa::Attack::PollardBrent;
        let meta = attack_metadata(&attack);
        assert_eq!(meta.id, "PollardBrent");
        assert_eq!(meta.cost_tier, AttackCostTier::Expensive);
        assert!(!meta.deterministic);
        assert!(meta.parallel_safe);
    }

    #[test]
    fn ordered_attack_metadata_sorts_by_cost() {
        let attacks = vec![
            crate::rsa::Attack::PollardBrent,
            crate::rsa::Attack::TrialDivision,
            crate::rsa::Attack::PerfectSquare,
        ];
        let metas = ordered_attack_metadata(&attacks);
        assert_eq!(metas[0].cost_tier, AttackCostTier::Cheap);
        assert_eq!(metas[1].cost_tier, AttackCostTier::Cheap);
        assert_eq!(metas[2].cost_tier, AttackCostTier::Expensive);
    }

    #[test]
    fn skipped_diagnostic_has_correct_status() {
        let d = skipped_diagnostic("TestAttack", "not applicable");
        assert_eq!(d.status, AttackStatus::Skipped);
        assert_eq!(d.skip_reason, Some("not applicable".to_owned()));
        assert_eq!(d.elapsed_micros, 0);
    }

    #[test]
    fn no_factor_diagnostic_has_correct_status() {
        let d = no_factor_diagnostic("TestAttack", 100, None);
        assert_eq!(d.status, AttackStatus::CompletedNoFactor);
        assert_eq!(d.elapsed_micros, 100);
        assert!(d.skip_reason.is_none());
    }

    #[test]
    fn duration_to_micros_conversion() {
        let d = std::time::Duration::from_millis(1500);
        assert_eq!(duration_to_micros(d), 1_500_000);
    }
}
