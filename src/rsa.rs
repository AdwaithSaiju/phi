use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{One, Zero};
use rand::{RngCore, thread_rng};

use crate::attacks::{
    common_factor, common_modulus, ecm, fermat, franklin_reiter, hastad, low_exponent,
    pollard_brent, pollard_pm1, wiener, williams_p1,
};
use crate::diagnostics::{
    AttackCostTier, AttackDiagnostic, ProgressEvent, duration_to_micros, emit_progress,
    emit_progress_human, factor_found_diagnostic, no_factor_diagnostic, skipped_diagnostic,
    timed_out_diagnostic,
};
use crate::math::integer_root::perfect_power_with_cancel;
use crate::parsing::rsa_keys::{parse_rsa_private_key_pem, parse_rsa_public_key_pem};

const PARALLEL_MIN_BITS: u64 = 48;

/// Cached mathematical properties of a modulus, computed once and reused
/// across applicability checks and attack selection so expensive properties
/// (primality, perfect power) are not recomputed.
#[derive(Clone, Debug, Default)]
struct ModulusProperties {
    bit_length: u64,
    is_even: bool,
    is_probable_prime: bool,
    is_perfect_square: bool,
    is_perfect_power: bool,
    perfect_power_base: Option<BigUint>,
}

impl ModulusProperties {
    /// Returns `None` if cancellation was observed while computing the
    /// properties.
    fn compute(n: &BigUint, want_perfect_power: bool, cancel: Option<&AtomicBool>) -> Option<Self> {
        let bit_length = n.bits();
        let is_even = n.is_even();
        let is_probable_prime = is_probable_prime_with_cancel(n, cancel)?;
        let sqrt = n.sqrt();
        let is_perfect_square = &sqrt * &sqrt == *n;
        // Perfect-power search is expensive; skip when not configured or for probable primes (exact, not heuristic).
        let perfect_power = if want_perfect_power && !is_probable_prime {
            perfect_power_with_cancel(n, cancel)
        } else {
            None
        };
        if cancel.is_some_and(|c| c.load(Ordering::Relaxed)) {
            return None;
        }
        let (is_perfect_power, perfect_power_base) = perfect_power
            .map(|(base, _)| (true, Some(base)))
            .unwrap_or((false, None));
        Some(Self {
            bit_length,
            is_even,
            is_probable_prime,
            is_perfect_square,
            is_perfect_power,
            perfect_power_base,
        })
    }
}

/// Deterministic applicability check: returns `None` when the attack can
/// mathematically apply to the given input, or `Some(reason)` when it is
/// genuinely inapplicable. These are sound mathematical checks, not
/// heuristics, and must never silently exclude a viable attack.
fn attack_skip_reason(
    attack: &crate::rsa::Attack,
    props: &ModulusProperties,
) -> Option<&'static str> {
    if props.bit_length < 2 {
        return Some("modulus too small");
    }
    if props.is_probable_prime {
        return Some("modulus is a probable prime");
    }
    match attack {
        crate::rsa::Attack::TrialDivision => None,
        crate::rsa::Attack::PerfectSquare => {
            if props.is_perfect_square {
                None
            } else {
                Some("modulus is not a perfect square")
            }
        }
        crate::rsa::Attack::PerfectPower => {
            if props.is_perfect_power {
                None
            } else {
                Some("modulus is not a perfect power")
            }
        }
        crate::rsa::Attack::PollardBrent => None,
        crate::rsa::Attack::PollardPm1Stage1 => None,
        crate::rsa::Attack::PollardPm1Stage2 => None,
        crate::rsa::Attack::Ecm => None,
        crate::rsa::Attack::EcmStage2 => None,
        crate::rsa::Attack::Fermat => None,
        crate::rsa::Attack::WilliamsPm1 => None,
    }
}

/// Config-level applicability: ECM bounds above the supported sieve limit
/// cannot run at all. Reported as an explicit skip instead of silently
/// executing a no-op attack.
fn ecm_unsupported_reason(
    attack: &crate::rsa::Attack,
    config: &SolverConfig,
) -> Option<&'static str> {
    match attack {
        crate::rsa::Attack::Ecm if config.ecm_bound > ecm::MAX_ECM_BOUND => {
            Some("ECM Stage 1 bound exceeds the supported maximum")
        }
        crate::rsa::Attack::EcmStage2
            if config.ecm_bound > ecm::MAX_ECM_BOUND
                || config.ecm_stage2_bound > ecm::MAX_ECM_BOUND =>
        {
            Some("ECM Stage 2 bound exceeds the supported maximum")
        }
        _ => None,
    }
}

/// Heuristic prioritization rank: lower runs first. Cheap deterministic
/// checks precede expensive probabilistic attacks. This is only a priority
/// ordering among applicable attacks; it never excludes an attack.
fn attack_priority(attack: &crate::rsa::Attack) -> u8 {
    match attack {
        crate::rsa::Attack::TrialDivision => 1,
        crate::rsa::Attack::PerfectSquare => 2,
        crate::rsa::Attack::PerfectPower => 3,
        crate::rsa::Attack::PollardPm1Stage1 => 4,
        crate::rsa::Attack::PollardPm1Stage2 => 5,
        crate::rsa::Attack::WilliamsPm1 => 6,
        crate::rsa::Attack::Ecm => 7,
        crate::rsa::Attack::EcmStage2 => 8,
        crate::rsa::Attack::Fermat => 9,
        crate::rsa::Attack::PollardBrent => 10,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[allow(clippy::upper_case_acronyms)]
pub struct RSA {
    pub n: BigUint,
    pub e: BigUint,
}

impl RSA {
    pub fn new(n: BigUint, e: BigUint) -> Self {
        Self { n, e }
    }

    pub fn decrypt(&self, c: &BigUint, solver: &mut Solver) -> Option<BigUint> {
        if self.n <= BigUint::from(3u8)
            || self.n.is_even()
            || self.e <= BigUint::one()
            || c >= &self.n
        {
            return None;
        }

        let result = solver.solve(&RsaProblem::Single(CipherPair {
            n: self.n.clone(),
            e: self.e.clone(),
            c: c.clone(),
            e_provided: true,
            c_provided: true,
        }))?;

        if !result.verified {
            return None;
        }

        result.plaintext
    }
}

fn valid_prime_factors(n: &BigUint, p: &BigUint, q: &BigUint) -> bool {
    p > &BigUint::one()
        && q > &BigUint::one()
        && p * q == *n
        && is_probable_prime(p)
        && is_probable_prime(q)
}

fn mod_inverse(a: &BigUint, m: &BigUint) -> Option<BigUint> {
    if m <= &BigUint::one() {
        return None;
    }

    let a = num_bigint::BigInt::from_biguint(num_bigint::Sign::Plus, a.clone());
    let m = num_bigint::BigInt::from_biguint(num_bigint::Sign::Plus, m.clone());
    let egcd = a.extended_gcd(&m);

    if !egcd.gcd.is_one() {
        return None;
    }

    egcd.x.mod_floor(&m).to_biguint()
}

fn crt_recombine(residues: &[BigUint], moduli: &[BigUint]) -> Option<BigUint> {
    if residues.is_empty() || residues.len() != moduli.len() {
        return None;
    }

    let mut x = residues[0].clone();
    let mut product = moduli[0].clone();

    for i in 1..residues.len() {
        let r_i = &residues[i];
        let m_i = &moduli[i];

        let x_mod = &x % m_i;
        let diff = (r_i + m_i - &x_mod) % m_i;
        let product_inv = mod_inverse(&product, m_i)?;
        let t = (diff * product_inv) % m_i;

        x = &x + &(t * &product);
        product *= m_i;
    }

    Some(x % &product)
}

#[derive(Clone, Debug)]
pub struct CipherPair {
    pub n: BigUint,
    pub e: BigUint,
    pub c: BigUint,
    pub e_provided: bool,
    pub c_provided: bool,
}

#[derive(Clone, Debug)]
pub enum RsaProblem {
    FactorOnly { n: BigUint },
    Single(CipherPair),
    Multi(Vec<CipherPair>),
}

#[derive(Clone, Debug)]
pub struct SolveResult {
    pub attack: &'static str,
    pub vulnerability: &'static str,
    pub explanation: String,
    pub p: Option<BigUint>,
    pub q: Option<BigUint>,
    pub d: Option<BigUint>,
    pub plaintext: Option<BigUint>,
    pub verified: bool,
    pub elapsed: Duration,
    pub factors: Vec<BigUint>,
}

#[derive(Clone, Debug, serde::Serialize)]
pub struct JsonResult {
    pub operation: String,
    pub status: String,
    pub attack: Option<String>,
    pub vulnerability: Option<String>,
    pub explanation: Option<String>,
    pub p: Option<String>,
    pub q: Option<String>,
    pub factors: Option<Vec<String>>,
    pub d: Option<String>,
    pub plaintext: Option<String>,
    pub plaintext_hex: Option<String>,
    pub plaintext_utf8: Option<String>,
    pub plaintext_ascii: Option<String>,
    pub verified: Option<bool>,
    pub elapsed_micros: Option<u128>,
    pub roots: Option<Vec<String>>,
    pub error: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub diagnostics: Option<Vec<crate::diagnostics::AttackDiagnostic>>,
}

impl JsonResult {
    pub fn success(operation: impl Into<String>) -> Self {
        Self {
            operation: operation.into(),
            status: "success".to_string(),
            attack: None,
            vulnerability: None,
            explanation: None,
            p: None,
            q: None,
            factors: None,
            d: None,
            plaintext: None,
            plaintext_hex: None,
            plaintext_utf8: None,
            plaintext_ascii: None,
            verified: None,
            elapsed_micros: None,
            roots: None,
            error: None,
            diagnostics: None,
        }
    }

    pub fn error(operation: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            operation: operation.into(),
            status: "error".to_string(),
            attack: None,
            vulnerability: None,
            explanation: None,
            p: None,
            q: None,
            factors: None,
            d: None,
            plaintext: None,
            plaintext_hex: None,
            plaintext_utf8: None,
            plaintext_ascii: None,
            verified: None,
            elapsed_micros: None,
            roots: None,
            error: Some(message.into()),
            diagnostics: None,
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[allow(clippy::upper_case_acronyms)]
pub enum Attack {
    #[default]
    TrialDivision,
    PerfectSquare,
    PerfectPower,
    PollardBrent,
    PollardPm1Stage1,
    PollardPm1Stage2,
    Ecm,
    EcmStage2,
    Fermat,
    WilliamsPm1,
}

#[derive(Clone, Debug)]
pub struct SolverConfig {
    pub time_limit: Option<Duration>,
    pub max_iterations: u64,

    pub wiener_max_iterations: u64,
    pub trial_division_bound: u64,
    pub pm1_bound: u64,
    pub pm1_stage2_bound: u64,
    pub ecm_bound: u64,
    pub ecm_stage2_bound: u64,
    pub williams_p1_bound: u64,
    pub parallel: bool,
    /// Worker count for parallel factorization. `0` selects Rayon's
    /// global default pool; a positive value gives this solver a
    /// dedicated pool of exactly that many threads.
    pub threads: usize,
    pub attacks: Vec<Attack>,
    pub franklin_reiter_offset: Option<BigUint>,
    pub enable_diagnostics: bool,
    pub per_attack_budget: Option<Duration>,
    pub deterministic_mode: bool,
    /// Human-readable attack trace on stderr (`--progress`).
    pub enable_progress: bool,
    /// JSON progress events on stderr (`--verbose`).
    pub enable_progress_json: bool,
}

impl Default for SolverConfig {
    fn default() -> Self {
        Self {
            time_limit: None,
            max_iterations: 1_000_000,
            wiener_max_iterations: wiener::DEFAULT_MAX_ITERATIONS,
            trial_division_bound: 1_000,
            pm1_bound: 100_000,
            pm1_stage2_bound: 1_000_000,
            ecm_bound: 10_000,
            ecm_stage2_bound: 100_000,
            williams_p1_bound: 10_000,
            parallel: true,
            threads: 0,
            attacks: vec![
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
            ],
            franklin_reiter_offset: None,
            enable_diagnostics: false,
            per_attack_budget: None,
            deterministic_mode: false,
            enable_progress: false,
            enable_progress_json: false,
        }
    }
}

pub struct Solver {
    config: SolverConfig,
    diagnostics: Vec<AttackDiagnostic>,
    pool: Option<Arc<rayon::ThreadPool>>,
    failure_reason: Option<String>,
}

/// Decrements the outstanding-attack counter when a worker finishes,
/// including on early return.
struct RemainingGuard<'a>(&'a AtomicUsize);

impl Drop for RemainingGuard<'_> {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::Relaxed);
    }
}

#[allow(clippy::too_many_arguments, clippy::type_complexity)]
fn parallel_scope_body<'scope>(
    scope: &rayon::Scope<'scope>,
    work: Vec<(&'static str, String, Attack)>,
    n: &'scope BigUint,
    config: &'scope SolverConfig,
    start: &'scope Instant,
    worker_cancel: &'scope Arc<AtomicBool>,
    winner: &'scope Arc<Mutex<Option<(&'static str, BigUint, BigUint)>>>,
    winner_poisoned: &'scope Arc<AtomicBool>,
    diagnostics: &'scope Arc<Mutex<Vec<AttackDiagnostic>>>,
    remaining: &'scope Arc<AtomicUsize>,
) {
    for (attack_id_str, cost_label, attack) in work {
        let worker_cancel = worker_cancel.clone();
        let winner = winner.clone();
        let winner_poisoned = winner_poisoned.clone();
        let diagnostics = diagnostics.clone();
        let remaining = remaining.clone();
        scope.spawn(move |_| {
            let _remaining_guard = RemainingGuard(&remaining);
            if worker_cancel.load(Ordering::Relaxed) {
                return;
            }
            // Global deadline takes precedence over per-attack budget.
            if config
                .time_limit
                .is_some_and(|limit| start.elapsed() >= limit)
            {
                return;
            }
            // Per-attack budget measured from global start; exceeded budget means skip.
            if config
                .per_attack_budget
                .is_some_and(|budget| start.elapsed() >= budget)
            {
                if config.enable_diagnostics {
                    let _guard = diagnostics.lock().map(|mut d| {
                        d.push(timed_out_diagnostic(
                            attack_id_str,
                            duration_to_micros(start.elapsed()),
                            Some(cost_label.clone()),
                        ));
                        d
                    });
                }
                return;
            }

            let attack_start = Instant::now();
            emit_attack_progress(
                config.enable_progress,
                config.enable_progress_json,
                &ProgressEvent::AttackStarted {
                    attack_id: attack_id_str,
                },
            );
            let result: Option<(BigUint, BigUint)> = match attack {
                Attack::PollardBrent => pollard_brent::factor_with_config(
                    n,
                    &pollard_brent::Config {
                        max_iterations: config.max_iterations,
                        deterministic: config.deterministic_mode,
                        ..pollard_brent::Config::default()
                    },
                    &worker_cancel,
                ),
                Attack::PollardPm1Stage2 => pollard_pm1::factor_with_stage2(
                    n,
                    &pollard_pm1::Config {
                        bound: config.pm1_bound,
                        base: 2,
                    },
                    config.pm1_stage2_bound,
                    &worker_cancel,
                ),
                Attack::PollardPm1Stage1 => pollard_pm1::factor(
                    n,
                    &pollard_pm1::Config {
                        bound: config.pm1_bound,
                        base: 2,
                    },
                    &worker_cancel,
                ),
                Attack::Ecm => ecm::ecm_stage1(n, config.ecm_bound, 10, &worker_cancel)
                    .and_then(|f| verified_factor_pair(n, &f)),
                Attack::EcmStage2 => ecm::ecm_stage2(
                    n,
                    config.ecm_bound,
                    config.ecm_stage2_bound,
                    10,
                    &worker_cancel,
                )
                .and_then(|f| verified_factor_pair(n, &f)),
                Attack::Fermat => fermat::factor(n, config.max_iterations, &worker_cancel),
                Attack::WilliamsPm1 => williams_p1::factor(
                    n,
                    &williams_p1::Config {
                        bound: config.williams_p1_bound,
                        base: 3,
                    },
                    &worker_cancel,
                ),
                _ => None,
            };

            let result_was_none = result.is_none();
            if let Some((p, q)) = result {
                record_winner(
                    &winner,
                    attack_id_str,
                    p,
                    q,
                    &worker_cancel,
                    &winner_poisoned,
                );
                if config.enable_diagnostics {
                    let _guard = diagnostics.lock().map(|mut d| {
                        d.push(factor_found_diagnostic(
                            attack_id_str,
                            duration_to_micros(attack_start.elapsed()),
                            Some(cost_label.clone()),
                        ));
                        d
                    });
                }
                emit_attack_progress(
                    config.enable_progress,
                    config.enable_progress_json,
                    &ProgressEvent::AttackCompleted {
                        attack_id: attack_id_str,
                        status: crate::diagnostics::AttackStatus::FactorFound,
                        elapsed_micros: duration_to_micros(attack_start.elapsed()),
                    },
                );
            } else {
                let elapsed = duration_to_micros(attack_start.elapsed());
                if config.enable_diagnostics {
                    let _guard = diagnostics.lock().map(|mut d| {
                        d.push(no_factor_diagnostic(
                            attack_id_str,
                            elapsed,
                            Some(cost_label.clone()),
                        ));
                        d
                    });
                }
                emit_attack_progress(
                    config.enable_progress,
                    config.enable_progress_json,
                    &ProgressEvent::AttackCompleted {
                        attack_id: attack_id_str,
                        status: crate::diagnostics::AttackStatus::CompletedNoFactor,
                        elapsed_micros: elapsed,
                    },
                );
            }

            // Per-attack budget from attack start; only missing factor is timed out (factor over budget stays success).
            if result_was_none
                && config
                    .per_attack_budget
                    .is_some_and(|budget| attack_start.elapsed() >= budget)
                && config.enable_diagnostics
            {
                let _guard = diagnostics.lock().map(|mut d| {
                    d.push(timed_out_diagnostic(
                        attack_id_str,
                        duration_to_micros(attack_start.elapsed()),
                        Some(cost_label.clone()),
                    ));
                    d
                });
            }
        });
    }
}

impl Solver {
    pub fn new(config: SolverConfig) -> Self {
        // Honor positive thread count with dedicated pool for solver lifetime; zero uses global pool; OS refusal falls back.
        let pool = if config.threads > 0 {
            rayon::ThreadPoolBuilder::new()
                .num_threads(config.threads)
                .build()
                .ok()
                .map(Arc::new)
        } else {
            None
        };
        Self {
            config,
            diagnostics: Vec::new(),
            pool,
            failure_reason: None,
        }
    }

    pub fn config(&self) -> &SolverConfig {
        &self.config
    }

    pub fn diagnostics(&self) -> &[AttackDiagnostic] {
        &self.diagnostics
    }

    /// Reason the last `solve` failed after factoring succeeded, if any.
    pub fn failure_reason(&self) -> Option<&str> {
        self.failure_reason.as_deref()
    }

    pub fn factor(&mut self, n: &BigUint) -> Option<(BigUint, BigUint)> {
        self.diagnostics.clear();
        if self.config.time_limit.is_some() {
            let cancel = AtomicBool::new(false);
            return self.factor_with_cancel(n, &cancel);
        }

        let cancel = AtomicBool::new(false);
        let start = Instant::now();
        self.factor_with_cancel_from(n, &cancel, &start)
            .map(|(_, p, q)| (p, q))
    }

    pub fn factor_with_cancel(
        &mut self,
        n: &BigUint,
        cancel: &AtomicBool,
    ) -> Option<(BigUint, BigUint)> {
        self.diagnostics.clear();
        if cancel.load(Ordering::Relaxed) {
            return None;
        }

        let start = Instant::now();
        if self.config.time_limit.is_none() {
            return self
                .factor_with_cancel_from(n, cancel, &start)
                .map(|(_, p, q)| (p, q));
        }

        let time_limit = self.config.time_limit;
        let worker_cancel = AtomicBool::new(false);
        let monitor_stop = AtomicBool::new(false);

        std::thread::scope(|scope| {
            let _stop_on_drop = StopOnDrop(&monitor_stop);
            scope.spawn(|| {
                while !monitor_stop.load(Ordering::Relaxed) {
                    if cancel.load(Ordering::Relaxed)
                        || time_limit.is_some_and(|limit| start.elapsed() >= limit)
                    {
                        worker_cancel.store(true, Ordering::Relaxed);
                        break;
                    }
                    std::thread::sleep(Duration::from_millis(1));
                }
            });

            let result = self
                .factor_with_cancel_from(n, &worker_cancel, &start)
                .map(|(_, p, q)| (p, q));
            monitor_stop.store(true, Ordering::Relaxed);
            result
        })
    }

    fn factor_with_cancel_from(
        &mut self,
        n: &BigUint,
        cancel: &AtomicBool,
        start: &Instant,
    ) -> Option<(&'static str, BigUint, BigUint)> {
        if n <= &BigUint::from(3u8) || cancel.load(Ordering::Relaxed) {
            return None;
        }

        if self.time_expired(start) {
            return None;
        }

        let props = ModulusProperties::compute(
            n,
            self.config.attacks.contains(&Attack::PerfectPower),
            Some(cancel),
        )?;

        // Even modulus: trial division by 2 is immediate.
        if props.is_even {
            if self.config.attacks.contains(&Attack::TrialDivision)
                && self.config.enable_diagnostics
            {
                self.diagnostics.push(factor_found_diagnostic(
                    "TrialDivision",
                    duration_to_micros(start.elapsed()),
                    Some(format!("{:?}", AttackCostTier::Cheap)),
                ));
            }
            return verified_factor_pair(n, &BigUint::from(2u8))
                .map(|(p, q)| ("TrialDivision", p, q));
        }

        if props.is_probable_prime {
            if self.config.enable_diagnostics {
                for attack in &self.config.attacks {
                    self.diagnostics.push(skipped_diagnostic(
                        Self::attack_id(attack),
                        "modulus is a probable prime",
                    ));
                }
            }
            return None;
        }

        if cancel.load(Ordering::Relaxed) || self.time_expired(start) {
            return None;
        }

        if self.config.attacks.contains(&Attack::PerfectSquare) && props.is_perfect_square {
            let attack_start = Instant::now();
            if let Some(pair) = verified_factor_pair(n, &n.sqrt()) {
                let elapsed = duration_to_micros(attack_start.elapsed());
                if self.config.enable_diagnostics {
                    self.diagnostics.push(factor_found_diagnostic(
                        "PerfectSquare",
                        elapsed,
                        Some(format!("{:?}", AttackCostTier::Cheap)),
                    ));
                }
                return Some(("PerfectSquare", pair.0, pair.1));
            }
            if self.config.enable_diagnostics {
                self.diagnostics.push(no_factor_diagnostic(
                    "PerfectSquare",
                    duration_to_micros(attack_start.elapsed()),
                    Some(format!("{:?}", AttackCostTier::Cheap)),
                ));
            }
        }

        if self.config.attacks.contains(&Attack::PerfectPower) && props.is_perfect_power {
            let attack_start = Instant::now();
            if let Some(base) = &props.perfect_power_base
                && let Some(pair) = verified_factor_pair(n, base)
            {
                let elapsed = duration_to_micros(attack_start.elapsed());
                if self.config.enable_diagnostics {
                    self.diagnostics.push(factor_found_diagnostic(
                        "PerfectPower",
                        elapsed,
                        Some(format!("{:?}", AttackCostTier::Cheap)),
                    ));
                }
                return Some(("PerfectPower", pair.0, pair.1));
            }
            if self.config.enable_diagnostics {
                self.diagnostics.push(no_factor_diagnostic(
                    "PerfectPower",
                    duration_to_micros(attack_start.elapsed()),
                    Some(format!("{:?}", AttackCostTier::Cheap)),
                ));
            }
        }

        if cancel.load(Ordering::Relaxed) || self.time_expired(start) {
            return None;
        }

        if self.config.attacks.contains(&Attack::TrialDivision) {
            let attack_start = Instant::now();
            if let Some(factors) = trial_division(n, self.config.trial_division_bound, cancel) {
                let elapsed = duration_to_micros(attack_start.elapsed());
                if self.config.enable_diagnostics {
                    self.diagnostics.push(factor_found_diagnostic(
                        "TrialDivision",
                        elapsed,
                        Some(format!("{:?}", AttackCostTier::Cheap)),
                    ));
                }
                return Some(("TrialDivision", factors.0, factors.1));
            }
            if self.config.enable_diagnostics {
                self.diagnostics.push(no_factor_diagnostic(
                    "TrialDivision",
                    duration_to_micros(attack_start.elapsed()),
                    Some(format!("{:?}", AttackCostTier::Cheap)),
                ));
            }
        }

        if cancel.load(Ordering::Relaxed) || self.time_expired(start) {
            return None;
        }

        if self.config.parallel && props.bit_length >= PARALLEL_MIN_BITS {
            self.factor_parallel(n, cancel, start, &props)
        } else {
            self.factor_sequential(n, cancel, start, &props)
        }
    }

    fn attack_id(attack: &Attack) -> &'static str {
        match attack {
            Attack::TrialDivision => "TrialDivision",
            Attack::PerfectSquare => "PerfectSquare",
            Attack::PerfectPower => "PerfectPower",
            Attack::PollardBrent => "PollardBrent",
            Attack::PollardPm1Stage1 => "PollardPm1Stage1",
            Attack::PollardPm1Stage2 => "PollardPm1Stage2",
            Attack::Ecm => "ECM",
            Attack::EcmStage2 => "EcmStage2",
            Attack::Fermat => "Fermat",
            Attack::WilliamsPm1 => "WilliamsPm1",
        }
    }

    fn attack_params(config: &SolverConfig, attack: &Attack) -> String {
        let tier = format!("{:?}", Self::attack_cost_tier(attack));
        match attack {
            Attack::TrialDivision => format!("{tier} bound={}", config.trial_division_bound),
            Attack::PerfectSquare | Attack::PerfectPower => tier,
            Attack::PollardBrent => format!("{tier} max_iterations={}", config.max_iterations),
            Attack::PollardPm1Stage1 => format!("{tier} bound={}", config.pm1_bound),
            Attack::PollardPm1Stage2 => {
                format!(
                    "{tier} bound={} stage2_bound={}",
                    config.pm1_bound, config.pm1_stage2_bound
                )
            }
            Attack::Ecm => format!("{tier} bound={}", config.ecm_bound),
            Attack::EcmStage2 => {
                format!(
                    "{tier} bound={} stage2_bound={}",
                    config.ecm_bound, config.ecm_stage2_bound
                )
            }
            Attack::Fermat => format!("{tier} max_iterations={}", config.max_iterations),
            Attack::WilliamsPm1 => format!("{tier} bound={}", config.williams_p1_bound),
        }
    }

    fn attack_cost_tier(attack: &Attack) -> AttackCostTier {
        match attack {
            Attack::TrialDivision => AttackCostTier::Cheap,
            Attack::PerfectSquare => AttackCostTier::Cheap,
            Attack::PerfectPower => AttackCostTier::Cheap,
            Attack::PollardBrent => AttackCostTier::Expensive,
            Attack::PollardPm1Stage1 => AttackCostTier::Moderate,
            Attack::PollardPm1Stage2 => AttackCostTier::Moderate,
            Attack::Ecm => AttackCostTier::Expensive,
            Attack::EcmStage2 => AttackCostTier::Expensive,
            Attack::Fermat => AttackCostTier::Expensive,
            Attack::WilliamsPm1 => AttackCostTier::Expensive,
        }
    }

    fn factor_sequential(
        &mut self,
        n: &BigUint,
        cancel: &AtomicBool,
        start: &Instant,
        props: &ModulusProperties,
    ) -> Option<(&'static str, BigUint, BigUint)> {
        let mut attacks: Vec<Attack> = self.config.attacks.clone();
        attacks.sort_by_key(attack_priority);

        for attack in &attacks {
            if cancel.load(Ordering::Relaxed) || self.time_expired(start) {
                return None;
            }

            // Global deadline takes precedence over per-attack budget.
            if self
                .config
                .per_attack_budget
                .is_some_and(|budget| start.elapsed() >= budget)
            {
                if self.config.enable_diagnostics {
                    self.diagnostics.push(timed_out_diagnostic(
                        Self::attack_id(attack),
                        duration_to_micros(start.elapsed()),
                        Some(format!("{:?}", Self::attack_cost_tier(attack))),
                    ));
                }
                return None;
            }

            if let Some(reason) = attack_skip_reason(attack, props) {
                if self.config.enable_diagnostics {
                    self.diagnostics
                        .push(skipped_diagnostic(Self::attack_id(attack), reason));
                }
                continue;
            }

            if let Some(reason) = ecm_unsupported_reason(attack, &self.config) {
                if self.config.enable_diagnostics {
                    self.diagnostics
                        .push(skipped_diagnostic(Self::attack_id(attack), reason));
                }
                continue;
            }

            // Trial division, perfect square, perfect power run in fast path first; no dangling progress start here.
            if matches!(
                attack,
                Attack::TrialDivision | Attack::PerfectSquare | Attack::PerfectPower
            ) {
                continue;
            }

            let attack_start = Instant::now();
            let params_used = if self.config.enable_diagnostics {
                Some(Self::attack_params(&self.config, attack))
            } else {
                None
            };
            let attack_id_str = Self::attack_id(attack);

            emit_attack_progress(
                self.config.enable_progress,
                self.config.enable_progress_json,
                &ProgressEvent::AttackStarted {
                    attack_id: attack_id_str,
                },
            );

            let result = match attack {
                Attack::PollardBrent => pollard_brent::factor_with_config(
                    n,
                    &pollard_brent::Config {
                        max_iterations: self.config.max_iterations,
                        deterministic: self.config.deterministic_mode,
                        ..pollard_brent::Config::default()
                    },
                    cancel,
                ),
                Attack::PollardPm1Stage1 => pollard_pm1::factor(
                    n,
                    &pollard_pm1::Config {
                        bound: self.config.pm1_bound,
                        base: 2,
                    },
                    cancel,
                ),
                Attack::PollardPm1Stage2 => pollard_pm1::factor_with_stage2(
                    n,
                    &pollard_pm1::Config {
                        bound: self.config.pm1_bound,
                        base: 2,
                    },
                    self.config.pm1_stage2_bound,
                    cancel,
                ),
                Attack::Ecm => ecm::ecm_stage1(n, self.config.ecm_bound, 10, cancel)
                    .and_then(|f| verified_factor_pair(n, &f)),
                Attack::EcmStage2 => ecm::ecm_stage2(
                    n,
                    self.config.ecm_bound,
                    self.config.ecm_stage2_bound,
                    10,
                    cancel,
                )
                .and_then(|f| verified_factor_pair(n, &f)),
                Attack::Fermat => fermat::factor(n, self.config.max_iterations, cancel),
                Attack::WilliamsPm1 => williams_p1::factor(
                    n,
                    &williams_p1::Config {
                        bound: self.config.williams_p1_bound,
                        base: 3,
                    },
                    cancel,
                ),
                _ => continue,
            };

            let elapsed = duration_to_micros(attack_start.elapsed());

            if let Some((p, q)) = result {
                if self.config.enable_diagnostics {
                    self.diagnostics.push(factor_found_diagnostic(
                        attack_id_str,
                        elapsed,
                        params_used,
                    ));
                }
                emit_attack_progress(
                    self.config.enable_progress,
                    self.config.enable_progress_json,
                    &ProgressEvent::AttackCompleted {
                        attack_id: attack_id_str,
                        status: crate::diagnostics::AttackStatus::FactorFound,
                        elapsed_micros: elapsed,
                    },
                );
                return Some((attack_id_str, p, q));
            }

            if self.config.enable_diagnostics {
                self.diagnostics.push(no_factor_diagnostic(
                    attack_id_str,
                    elapsed,
                    params_used.clone(),
                ));
            }
            emit_attack_progress(
                self.config.enable_progress,
                self.config.enable_progress_json,
                &ProgressEvent::AttackCompleted {
                    attack_id: attack_id_str,
                    status: crate::diagnostics::AttackStatus::CompletedNoFactor,
                    elapsed_micros: elapsed,
                },
            );

            // Per-attack budget from attack start; attack completed (budget not hard interrupt); classify and continue; gate and deadline bound scheduling.
            if self
                .config
                .per_attack_budget
                .is_some_and(|budget| attack_start.elapsed() >= budget)
                && self.config.enable_diagnostics
            {
                self.diagnostics
                    .push(timed_out_diagnostic(attack_id_str, elapsed, params_used));
            }

            if cancel.load(Ordering::Relaxed) || self.time_expired(start) {
                return None;
            }
        }

        None
    }

    #[allow(clippy::type_complexity)]
    fn factor_parallel(
        &mut self,
        n: &BigUint,
        cancel: &AtomicBool,
        start: &Instant,
        props: &ModulusProperties,
    ) -> Option<(&'static str, BigUint, BigUint)> {
        if cancel.load(Ordering::Relaxed) || self.time_expired(start) {
            return None;
        }

        let winner: Arc<Mutex<Option<(&'static str, BigUint, BigUint)>>> =
            Arc::new(Mutex::new(None));
        let winner_poisoned = Arc::new(AtomicBool::new(false));
        let worker_cancel = Arc::new(AtomicBool::new(false));
        let diagnostics: Arc<Mutex<Vec<AttackDiagnostic>>> = Arc::new(Mutex::new(Vec::new()));

        let config = &self.config;

        // Same applicable attack set as sequential, in priority order; pre-compute owned descriptors for 'static rayon closures.
        let mut attacks: Vec<Attack> = config.attacks.clone();
        attacks.sort_by_key(attack_priority);

        let mut work: Vec<(&'static str, String, Attack)> = Vec::new();
        for attack in &attacks {
            if let Some(reason) = attack_skip_reason(attack, props) {
                if config.enable_diagnostics {
                    let _guard = diagnostics.lock().map(|mut d| {
                        d.push(skipped_diagnostic(Self::attack_id(attack), reason));
                        d
                    });
                }
                continue;
            }
            if let Some(reason) = ecm_unsupported_reason(attack, config) {
                if config.enable_diagnostics {
                    let _guard = diagnostics.lock().map(|mut d| {
                        d.push(skipped_diagnostic(Self::attack_id(attack), reason));
                        d
                    });
                }
                continue;
            }
            work.push((
                Self::attack_id(attack),
                Self::attack_params(config, attack),
                attack.clone(),
            ));
        }

        let pool = self.pool.clone();
        let remaining = Arc::new(AtomicUsize::new(work.len()));
        // Forward the caller's cancellation flag (set by the deadline monitor)
        // to the workers' local flag from a dedicated OS thread. A Rayon task
        // here would starve on a single-threaded pool: the only thread would
        // be busy running an attack that is waiting for this flag.
        let forward_cancel = worker_cancel.clone();
        let forward_remaining = remaining.clone();
        std::thread::scope(|thread_scope| {
            thread_scope.spawn(move || {
                while forward_remaining.load(Ordering::Relaxed) > 0 {
                    if cancel.load(Ordering::Relaxed) {
                        forward_cancel.store(true, Ordering::Relaxed);
                        break;
                    }
                    std::thread::sleep(Duration::from_millis(1));
                }
            });
            match &pool {
                Some(pool) => pool.scope(|scope| {
                    parallel_scope_body(
                        scope,
                        work,
                        n,
                        config,
                        start,
                        &worker_cancel,
                        &winner,
                        &winner_poisoned,
                        &diagnostics,
                        &remaining,
                    )
                }),
                None => rayon::scope(|scope| {
                    parallel_scope_body(
                        scope,
                        work,
                        n,
                        config,
                        start,
                        &worker_cancel,
                        &winner,
                        &winner_poisoned,
                        &diagnostics,
                        &remaining,
                    )
                }),
            }
        });

        if let Ok(d) = diagnostics.lock() {
            self.diagnostics.extend(d.iter().cloned());
        }

        match winner.lock() {
            Ok(result) => result
                .as_ref()
                .map(|(attack, p, q)| (*attack, p.clone(), q.clone())),
            Err(err) => {
                winner_poisoned.store(true, Ordering::Relaxed);
                err.into_inner()
                    .as_ref()
                    .map(|(attack, p, q)| (*attack, p.clone(), q.clone()))
            }
        }
    }

    pub fn factor_completely(
        &mut self,
        n: &BigUint,
        start: &Instant,
        cancel: &AtomicBool,
    ) -> Option<Vec<BigUint>> {
        self.factor_completely_inner(n, start, cancel)
            .map(|(factors, _)| factors)
    }

    fn factor_completely_inner(
        &mut self,
        n: &BigUint,
        start: &Instant,
        cancel: &AtomicBool,
    ) -> Option<(Vec<BigUint>, Option<&'static str>)> {
        if n < &BigUint::from(2u8) {
            return None;
        }

        if n <= &BigUint::from(3u8) {
            return Some((vec![n.clone()], None));
        }

        if cancel.load(Ordering::Relaxed) || self.time_expired(start) {
            return None;
        }

        if n.is_even() {
            let two = BigUint::from(2u8);
            let mut rest = n.clone();
            let mut factors = Vec::new();

            while rest.is_even() {
                if cancel.load(Ordering::Relaxed) || self.time_expired(start) {
                    return None;
                }
                factors.push(two.clone());
                rest >>= 1usize;
            }

            if rest > BigUint::one() {
                factors.extend(self.factor_completely_inner(&rest, start, cancel)?.0);
            }

            return Some((factors, Some("TrialDivision")));
        }

        if is_probable_prime_with_cancel(n, Some(cancel))? {
            if cancel.load(Ordering::Relaxed) || self.time_expired(start) {
                return None;
            }
            return Some((vec![n.clone()], None));
        }

        if cancel.load(Ordering::Relaxed) || self.time_expired(start) {
            return None;
        }

        if self.config.attacks.contains(&Attack::PerfectSquare) {
            let square_root = n.sqrt();
            if &square_root * &square_root == *n {
                let (mut factors, _) = self.factor_completely_inner(&square_root, start, cancel)?;
                let repeated = factors.clone();
                factors.extend(repeated);
                factors.sort();
                return Some((factors, Some("PerfectSquare")));
            }
        }

        if self.config.attacks.contains(&Attack::PerfectPower)
            && let Some((base, exp)) = perfect_power_with_cancel(n, Some(cancel))
        {
            let (base_factors, _) = self.factor_completely_inner(&base, start, cancel)?;
            let mut all_factors = Vec::new();
            for _ in 0..exp {
                all_factors.extend(base_factors.clone());
            }
            all_factors.sort();
            return Some((all_factors, Some("PerfectPower")));
        }

        let (attack, p, q) = self.factor_with_cancel_from(n, cancel, start)?;
        let (mut p_factors, _) = self.factor_completely_inner(&p, start, cancel)?;
        let (mut q_factors, _) = self.factor_completely_inner(&q, start, cancel)?;
        p_factors.append(&mut q_factors);
        p_factors.sort();
        Some((p_factors, Some(attack)))
    }

    pub fn crt_decrypt(
        &self,
        c: &BigUint,
        d: &BigUint,
        e: &BigUint,
        primes: &[BigUint],
    ) -> Option<BigUint> {
        if primes.iter().any(|prime| !is_probable_prime(prime)) {
            return None;
        }

        self.crt_decrypt_inner(c, d, e, primes)
    }

    fn crt_decrypt_inner(
        &self,
        c: &BigUint,
        d: &BigUint,
        e: &BigUint,
        primes: &[BigUint],
    ) -> Option<BigUint> {
        if e <= &BigUint::one()
            || d.is_zero()
            || primes.len() < 2
            || primes
                .iter()
                .any(|prime| prime <= &BigUint::from(2u8) || prime.is_even())
        {
            return None;
        }

        let n: BigUint = primes.iter().cloned().reduce(|a, b| a * b)?;
        if n <= BigUint::from(3u8) || c >= &n {
            return None;
        }

        let distinct = {
            let mut sorted: Vec<BigUint> = primes.to_vec();
            sorted.sort();
            sorted.windows(2).all(|w| w[0] != w[1])
        };

        if distinct {
            let mut residues: Vec<BigUint> = Vec::with_capacity(primes.len());
            let mut moduli: Vec<BigUint> = Vec::with_capacity(primes.len());

            for prime in primes {
                let prime_minus_one = prime - BigUint::one();
                let d_reduced = d % &prime_minus_one;
                let residue = c.modpow(&d_reduced, prime);
                residues.push(residue);
                moduli.push(prime.clone());
            }

            let message = crt_recombine(&residues, &moduli)?;
            if message.modpow(e, &n) == *c {
                return Some(message);
            }
            None
        } else {
            let message = c.modpow(d, &n);
            if message.modpow(e, &n) == *c {
                Some(message)
            } else {
                None
            }
        }
    }

    fn time_expired(&self, start: &Instant) -> bool {
        self.config
            .time_limit
            .is_some_and(|limit| start.elapsed() >= limit)
    }

    pub fn solve(&mut self, problem: &RsaProblem) -> Option<SolveResult> {
        self.diagnostics.clear();
        self.failure_reason = None;
        let start = Instant::now();
        let cancel = AtomicBool::new(false);

        if self.config.time_limit.is_none() {
            return self.solve_inner(problem, start, &cancel);
        }

        let time_limit = self.config.time_limit;
        let monitor_stop = AtomicBool::new(false);
        std::thread::scope(|scope| {
            let _stop_on_drop = StopOnDrop(&monitor_stop);
            scope.spawn(|| {
                while !monitor_stop.load(Ordering::Relaxed) {
                    if cancel.load(Ordering::Relaxed)
                        || time_limit.is_some_and(|limit| start.elapsed() >= limit)
                    {
                        cancel.store(true, Ordering::Relaxed);
                        break;
                    }
                    std::thread::sleep(Duration::from_millis(1));
                }
            });

            let result = self.solve_inner(problem, start, &cancel);
            monitor_stop.store(true, Ordering::Relaxed);
            result
        })
    }

    fn solve_inner(
        &mut self,
        problem: &RsaProblem,
        start: Instant,
        cancel: &AtomicBool,
    ) -> Option<SolveResult> {
        if cancel.load(Ordering::Relaxed) || self.time_expired(&start) {
            return None;
        }

        match problem {
            RsaProblem::FactorOnly { n } => {
                if n < &BigUint::from(2u8) {
                    return None;
                }

                // Match factor() path: prime input records skipped diagnostic for every configured attack.
                if self.config.enable_diagnostics
                    && is_probable_prime_with_cancel(n, Some(cancel)).unwrap_or(false)
                {
                    for attack in &self.config.attacks {
                        self.diagnostics.push(skipped_diagnostic(
                            Self::attack_id(attack),
                            "modulus is a probable prime",
                        ));
                    }
                }

                let (factors, factor_attack) = self.factor_completely_inner(n, &start, cancel)?;
                let product = factors
                    .iter()
                    .fold(BigUint::one(), |acc, factor| acc * factor);
                if product != *n {
                    return None;
                }
                let elapsed = start.elapsed();

                let (p_out, q_out) = if factors.len() == 2 {
                    (Some(factors[0].clone()), Some(factors[1].clone()))
                } else {
                    (None, None)
                };

                let factors_text = factors
                    .iter()
                    .map(|f| f.to_string())
                    .collect::<Vec<_>>()
                    .join(", ");
                let explanation = if factors.len() == 1 {
                    format!("Recovered prime factor {factors_text} of n={n}")
                } else {
                    format!("Recovered prime factors {factors_text} of n={n}")
                };

                Some(SolveResult {
                    attack: factor_attack.unwrap_or("CompleteFactorization"),
                    vulnerability: "Complete probable-prime factorization",
                    explanation,
                    p: p_out,
                    q: q_out,
                    d: None,
                    plaintext: None,
                    verified: true,
                    elapsed,
                    factors,
                })
            }
            RsaProblem::Single(pair) => {
                let n = &pair.n;
                let e = &pair.e;
                let c = &pair.c;

                if n <= &BigUint::from(3u8) || e <= &BigUint::one() || c >= n {
                    return None;
                }

                if n.is_even() {
                    if let Some((p, q)) = verified_factor_pair(n, &BigUint::from(2u8)) {
                        return build_single_result(
                            self,
                            n,
                            e,
                            c,
                            &p,
                            &q,
                            "TrialDivision",
                            "Even modulus",
                            "Modulus is even; factor 2 recovered immediately".to_string(),
                            None,
                            cancel,
                            start,
                        );
                    }
                    return None;
                }

                if e <= &BigUint::from(17u8)
                    && let Some(m) = low_exponent::recover(n, e, c)
                {
                    let verified = m.modpow(e, n) == *c;
                    if verified && !cancel.load(Ordering::Relaxed) && !self.time_expired(&start) {
                        return Some(SolveResult {
                            attack: "LowExponent",
                            vulnerability: "Unpadded low public exponent (m^e < n)",
                            explanation: format!("Recovered plaintext m={m} via e-th root"),
                            p: None,
                            q: None,
                            d: None,
                            plaintext: Some(m),
                            verified,
                            elapsed: start.elapsed(),
                            factors: vec![],
                        });
                    }
                }

                if (e.bits() >= n.bits().saturating_sub(4) || e > &BigUint::from(17u8))
                    && let Some((p, q)) =
                        wiener::factor_with_limit(n, e, self.config.wiener_max_iterations, cancel)
                            .filter(|(p, q)| valid_prime_factors(n, p, q))
                {
                    return build_single_result(
                        self,
                        n,
                        e,
                        c,
                        &p,
                        &q,
                        "Wiener",
                        "Small private exponent (Wiener bound)",
                        format!("Wiener continued-fraction attack recovered factors p={p}, q={q}"),
                        None,
                        cancel,
                        start,
                    );
                }

                let (attack, p, q) = self.factor_with_cancel_from(n, cancel, &start)?;
                build_single_result(
                    self,
                    n,
                    e,
                    c,
                    &p,
                    &q,
                    attack,
                    "Composite modulus factorable by configured attacks",
                    format!("Factored n with {attack}"),
                    None,
                    cancel,
                    start,
                )
            }
            RsaProblem::Multi(pairs) => {
                if pairs.is_empty()
                    || pairs.iter().any(|pair| {
                        pair.n <= BigUint::from(3u8)
                            || pair.n.is_even()
                            || pair.e <= BigUint::one()
                            || pair.c >= pair.n
                    })
                {
                    return None;
                }

                let moduli: Vec<BigUint> = pairs.iter().map(|pair| pair.n.clone()).collect();
                for (index, shared, cofactor) in
                    common_factor::find_shared_factor_components(&moduli)
                {
                    if cancel.load(Ordering::Relaxed) || self.time_expired(&start) {
                        return None;
                    }

                    if let Some(result) = decrypt_with_shared_factor(
                        self,
                        &pairs[index],
                        &shared,
                        &cofactor,
                        cancel,
                        start,
                    ) {
                        return Some(result);
                    }
                }

                for i in 0..pairs.len() {
                    for j in (i + 1)..pairs.len() {
                        if cancel.load(Ordering::Relaxed) || self.time_expired(&start) {
                            return None;
                        }

                        if pairs[i].n == pairs[j].n {
                            let e1 = &pairs[i].e;
                            let e2 = &pairs[j].e;
                            if e1.gcd(e2).is_one()
                                && let Some(m) = common_modulus::recover(
                                    &pairs[i].n,
                                    e1,
                                    &pairs[i].c,
                                    e2,
                                    &pairs[j].c,
                                )
                            {
                                let verified = m.modpow(e1, &pairs[i].n) == pairs[i].c
                                    && m.modpow(e2, &pairs[j].n) == pairs[j].c;
                                if !verified
                                    || cancel.load(Ordering::Relaxed)
                                    || self.time_expired(&start)
                                {
                                    continue;
                                }
                                return Some(SolveResult {
                                    attack: "CommonModulus",
                                    vulnerability: "Common modulus with coprime exponents",
                                    explanation: format!(
                                        "Recovered plaintext m={m} from shared modulus n={}",
                                        pairs[i].n
                                    ),
                                    p: None,
                                    q: None,
                                    d: None,
                                    plaintext: Some(m),
                                    verified,
                                    elapsed: start.elapsed(),
                                    factors: vec![],
                                });
                            }
                        }
                    }
                }

                if pairs.len() == 2
                    && pairs[0].n == pairs[1].n
                    && pairs[0].e == BigUint::from(3u32)
                    && pairs[1].e == BigUint::from(3u32)
                    && let Some(offset) = &self.config.franklin_reiter_offset
                {
                    if cancel.load(Ordering::Relaxed) || self.time_expired(&start) {
                        return None;
                    }

                    if let Some(m) = franklin_reiter::franklin_reiter_e3(
                        &pairs[0].n,
                        &pairs[0].e,
                        &pairs[0].c,
                        &pairs[1].c,
                        offset,
                    ) {
                        return Some(SolveResult {
                            attack: "FranklinReiter",
                            vulnerability: "Related-message attack with known plaintext offset (e=3)",
                            explanation: format!(
                                "Recovered plaintext m={m} via Franklin-Reiter attack (offset={offset})"
                            ),
                            p: None,
                            q: None,
                            d: None,
                            plaintext: Some(m),
                            verified: true,
                            elapsed: start.elapsed(),
                            factors: vec![],
                        });
                    }
                }

                for (e_val, matching) in common_broadcast_candidates(pairs) {
                    if cancel.load(Ordering::Relaxed) || self.time_expired(&start) {
                        return None;
                    }

                    let ciphertexts: Vec<BigUint> =
                        matching.iter().map(|pair| pair.c.clone()).collect();
                    let moduli: Vec<BigUint> = matching.iter().map(|pair| pair.n.clone()).collect();

                    if let Some(m) = hastad::recover(&ciphertexts, &moduli, e_val) {
                        let verified = matching
                            .iter()
                            .all(|pair| m.modpow(&BigUint::from(e_val), &pair.n) == pair.c);
                        if verified && !cancel.load(Ordering::Relaxed) && !self.time_expired(&start)
                        {
                            return Some(SolveResult {
                                attack: "HastadBroadcast",
                                vulnerability: "Unpadded broadcast with small exponent",
                                explanation: format!(
                                    "Recovered plaintext m={m} via Håstad broadcast attack (e={e_val})"
                                ),
                                p: None,
                                q: None,
                                d: None,
                                plaintext: Some(m),
                                verified,
                                elapsed: start.elapsed(),
                                factors: vec![],
                            });
                        }
                    }
                }

                if pairs.len() == 1 {
                    self.solve_inner(&RsaProblem::Single(pairs[0].clone()), start, cancel)
                } else {
                    None
                }
            }
        }
    }
}

fn emit_attack_progress(human: bool, json: bool, event: &ProgressEvent) {
    if human {
        emit_progress_human(event);
    }
    if json {
        emit_progress(event, true);
    }
}

fn compute_phi(factors: &[BigUint]) -> BigUint {
    let mut phi = BigUint::one();
    let mut i = 0;
    while i < factors.len() {
        let p = &factors[i];
        let mut multiplicity: usize = 1;
        while i + multiplicity < factors.len() && factors[i + multiplicity] == *p {
            multiplicity += 1;
        }
        if multiplicity > 1 {
            let p_pow = p.pow((multiplicity - 1) as u32);
            phi *= p_pow * (p - BigUint::one());
        } else {
            phi *= p - BigUint::one();
        }
        i += multiplicity;
    }
    phi
}

#[allow(clippy::too_many_arguments)]
fn build_single_result(
    solver: &mut Solver,
    n: &BigUint,
    e: &BigUint,
    c: &BigUint,
    p: &BigUint,
    q: &BigUint,
    attack: &'static str,
    vulnerability: &'static str,
    explanation: String,
    plaintext: Option<BigUint>,
    cancel: &AtomicBool,
    start: Instant,
) -> Option<SolveResult> {
    solver.failure_reason = None;
    let factors = if valid_prime_factors(n, p, q) {
        vec![p.clone(), q.clone()]
    } else {
        let mut all_factors = Vec::new();
        let p_factors = solver.factor_completely(p, &start, cancel)?;
        let q_factors = solver.factor_completely(q, &start, cancel)?;
        all_factors.extend(p_factors);
        all_factors.extend(q_factors);
        all_factors.sort();
        all_factors
    };

    let product: BigUint = factors.iter().cloned().reduce(|a, b| a * b)?;
    if product != *n {
        return None;
    }

    let phi = compute_phi(&factors);
    let Some(d) = mod_inverse(e, &phi) else {
        let g = e.gcd(&phi);
        solver.failure_reason = Some(format!(
            "modulus factored but public exponent e={e} has no inverse modulo phi(n) \
             (gcd(e, phi(n)) = {g} != 1); cannot derive the private exponent"
        ));
        return None;
    };

    let plaintext = plaintext.or_else(|| solver.crt_decrypt_inner(c, &d, e, &factors));

    let verified = plaintext.as_ref().is_some_and(|m| m.modpow(e, n) == *c);

    let (p_out, q_out) = if factors.len() == 2 {
        (Some(factors[0].clone()), Some(factors[1].clone()))
    } else {
        (None, None)
    };

    Some(SolveResult {
        attack,
        vulnerability,
        explanation,
        p: p_out,
        q: q_out,
        d: Some(d),
        plaintext,
        verified,
        elapsed: start.elapsed(),
        factors,
    })
}

fn decrypt_with_shared_factor(
    solver: &mut Solver,
    pair: &CipherPair,
    g: &BigUint,
    q: &BigUint,
    cancel: &AtomicBool,
    start: Instant,
) -> Option<SolveResult> {
    let n = &pair.n;
    let e = &pair.e;
    let c = &pair.c;

    let result = build_single_result(
        solver,
        n,
        e,
        c,
        g,
        q,
        "CommonFactorGcd",
        "Shared prime factor between moduli",
        format!("Recovered factors g={g}, q={q} of n={n}"),
        None,
        cancel,
        start,
    )?;

    result.verified.then_some(result)
}

fn record_winner(
    winner: &Mutex<Option<(&'static str, BigUint, BigUint)>>,
    attack: &'static str,
    p: BigUint,
    q: BigUint,
    cancel: &AtomicBool,
    poisoned: &AtomicBool,
) {
    let mut result = match winner.lock() {
        Ok(guard) => guard,
        Err(err) => {
            poisoned.store(true, Ordering::Relaxed);
            err.into_inner()
        }
    };
    if result.is_none() {
        let _ = result.insert((attack, p, q));
        cancel.store(true, Ordering::Relaxed);
    }
}

fn common_broadcast_candidates(pairs: &[CipherPair]) -> Vec<(u32, Vec<&CipherPair>)> {
    fn collect_coprime_subsets<'a>(
        candidates: &[&'a CipherPair],
        target: usize,
        start: usize,
        selected: &mut Vec<&'a CipherPair>,
        visited: &mut usize,
        results: &mut Vec<Vec<&'a CipherPair>>,
    ) {
        if selected.len() == target {
            results.push(selected.clone());
            return;
        }

        if *visited >= 100_000 || results.len() >= 16 {
            return;
        }

        let needed = target - selected.len();
        if candidates.len().saturating_sub(start) < needed {
            return;
        }

        for index in start..=candidates.len() - needed {
            *visited += 1;
            if *visited > 100_000 || results.len() >= 16 {
                return;
            }

            let candidate = candidates[index];
            if selected
                .iter()
                .all(|chosen| chosen.n.gcd(&candidate.n).is_one())
            {
                selected.push(candidate);
                collect_coprime_subsets(candidates, target, index + 1, selected, visited, results);
                selected.pop();
            }
        }
    }

    let mut results = Vec::new();
    for exponent in 2u32..=17u32 {
        let exponent_big = BigUint::from(exponent);
        let candidates: Vec<&CipherPair> =
            pairs.iter().filter(|pair| pair.e == exponent_big).collect();

        if candidates.len() < exponent as usize {
            continue;
        }

        let mut selected = Vec::with_capacity(exponent as usize);
        let mut subsets = Vec::new();
        let mut visited = 0usize;
        collect_coprime_subsets(
            &candidates,
            exponent as usize,
            0,
            &mut selected,
            &mut visited,
            &mut subsets,
        );

        results.extend(subsets.into_iter().map(|subset| (exponent, subset)));
    }

    results
}

fn is_probable_prime(n: &BigUint) -> bool {
    is_probable_prime_with_cancel(n, None).unwrap_or(false)
}

/// Miller-Rabin probable-prime test. Returns `None` when `cancel` becomes
/// set between witness rounds.
fn is_probable_prime_with_cancel(n: &BigUint, cancel: Option<&AtomicBool>) -> Option<bool> {
    if n < &BigUint::from(2u8) {
        return Some(false);
    }

    const SMALL_PRIMES: [u32; 15] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47];
    for prime in SMALL_PRIMES {
        let prime = BigUint::from(prime);
        if n == &prime {
            return Some(true);
        }
        if n % &prime == BigUint::zero() {
            return Some(false);
        }
    }

    let n_minus_one = n - BigUint::one();
    let mut odd_part = n_minus_one.clone();
    let mut powers_of_two = 0u32;

    while odd_part.is_even() {
        odd_part >>= 1usize;
        powers_of_two += 1;
    }

    let bases = if n.bits() <= 64 {
        const DETERMINISTIC_BASES_64: [u64; 7] =
            [2, 325, 9_375, 28_178, 450_775, 9_780_504, 1_795_265_022];
        DETERMINISTIC_BASES_64
            .into_iter()
            .map(BigUint::from)
            .collect::<Vec<_>>()
    } else {
        let mut rng = thread_rng();
        let range = n - BigUint::from(3u8);
        let byte_len = n.to_bytes_be().len();
        (0..32)
            .map(|_| {
                let mut bytes = vec![0u8; byte_len];
                rng.fill_bytes(&mut bytes);
                BigUint::from_bytes_be(&bytes) % &range + BigUint::from(2u8)
            })
            .collect::<Vec<_>>()
    };

    'witness: for base in bases {
        if cancel.is_some_and(|c| c.load(Ordering::Relaxed)) {
            return None;
        }
        let base = base % n;
        if base.is_zero() || base.is_one() {
            continue;
        }

        let mut value = base.modpow(&odd_part, n);
        if value.is_one() || value == n_minus_one {
            continue;
        }

        for _ in 1..powers_of_two {
            value = (&value * &value) % n;
            if value == n_minus_one {
                continue 'witness;
            }
        }

        return Some(false);
    }

    Some(true)
}

struct StopOnDrop<'a>(&'a AtomicBool);

impl Drop for StopOnDrop<'_> {
    fn drop(&mut self) {
        self.0.store(true, Ordering::Relaxed);
    }
}

fn verified_factor_pair(n: &BigUint, factor: &BigUint) -> Option<(BigUint, BigUint)> {
    if factor <= &BigUint::one() || factor >= n || n % factor != BigUint::zero() {
        return None;
    }

    let other = n / factor;
    if other <= BigUint::one() || factor * &other != *n {
        return None;
    }

    Some((factor.clone(), other))
}

fn trial_division(n: &BigUint, bound: u64, cancel: &AtomicBool) -> Option<(BigUint, BigUint)> {
    if bound < 2 {
        return None;
    }

    let two = BigUint::from(2u8);
    if n % &two == BigUint::zero() {
        return verified_factor_pair(n, &two);
    }

    let mut divisor = 3u64;
    while divisor <= bound {
        if cancel.load(Ordering::Relaxed) {
            return None;
        }

        let candidate = BigUint::from(divisor);
        if n % &candidate == BigUint::zero() {
            return verified_factor_pair(n, &candidate);
        }
        divisor = match divisor.checked_add(2) {
            Some(next) => next,
            None => break,
        };
    }

    None
}

/// Convenience wrapper: common modulus attack with coprime exponents.
pub fn decrypt_common_modulus(
    n: &BigUint,
    e1: &BigUint,
    c1: &BigUint,
    e2: &BigUint,
    c2: &BigUint,
) -> Option<BigUint> {
    common_modulus::recover(n, e1, c1, e2, c2)
}

/// Convenience wrapper: Håstad broadcast attack.
pub fn decrypt_hastad(ciphertexts: &[BigUint], moduli: &[BigUint], e: u32) -> Option<BigUint> {
    hastad::recover(ciphertexts, moduli, e)
}

/// Convenience wrapper: Franklin-Reiter related-message attack (e=3).
pub fn franklin_reiter(
    n: &BigUint,
    e: &BigUint,
    c1: &BigUint,
    c2: &BigUint,
    d: &BigUint,
) -> Option<BigUint> {
    franklin_reiter::franklin_reiter_e3(n, e, c1, c2, d)
}

/// Convenience wrapper: shared-factor search across multiple moduli.
pub fn find_shared_factor_cli(
    moduli: &[BigUint],
) -> Option<(usize, usize, BigUint, BigUint, BigUint)> {
    common_factor::find_shared_factor(moduli)
}

/// Inspect a PEM-encoded RSA key and return a human-readable summary.
pub fn inspect_key_pem(contents: &str) -> Option<String> {
    let public = parse_rsa_public_key_pem(contents);
    if let Ok(key) = public {
        return Some(format!(
            "RSA Public Key\n  modulus: {}\n  public exponent: {}",
            key.modulus, key.public_exponent
        ));
    }
    let private = parse_rsa_private_key_pem(contents);
    if let Ok(key) = private {
        return Some(format!(
            "RSA Private Key\n  modulus: {}\n  public exponent: {}\n  private exponent: {}",
            key.modulus, key.public_exponent, key.private_exponent
        ));
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicBool;

    fn sequential_solver() -> Solver {
        Solver::new(SolverConfig {
            parallel: false,
            ..SolverConfig::default()
        })
    }

    #[test]
    fn rsa_decrypt_verifies_the_recovered_plaintext() {
        let mut solver = sequential_solver();
        let rsa = RSA::new(BigUint::from(10_403u32), BigUint::from(7u8));
        assert_eq!(
            rsa.decrypt(&BigUint::from(295u16), &mut solver),
            Some(BigUint::from(42u8))
        );
        assert!(
            rsa.decrypt(&BigUint::from(10_403u32), &mut solver)
                .is_none()
        );
    }

    #[test]
    fn rsa_decrypt_rejects_even_moduli_and_invalid_exponents() {
        let mut solver = sequential_solver();
        let even_rsa = RSA::new(BigUint::from(100u8), BigUint::from(7u8));
        let invalid_exponent_rsa = RSA::new(BigUint::from(101u8), BigUint::one());

        assert!(even_rsa.decrypt(&BigUint::from(2u8), &mut solver).is_none());
        assert!(
            invalid_exponent_rsa
                .decrypt(&BigUint::from(2u8), &mut solver)
                .is_none()
        );
    }

    #[test]
    fn crt_decryption_verifies_two_prime_and_repeated_prime_keys() {
        let solver = sequential_solver();
        let message = solver.crt_decrypt(
            &BigUint::from(295u16),
            &BigUint::from(3643u16),
            &BigUint::from(7u8),
            &[BigUint::from(101u8), BigUint::from(103u8)],
        );
        assert_eq!(message, Some(BigUint::from(42u8)));

        let n = BigUint::from(169u16);
        let plaintext = BigUint::from(42u8);
        let exponent = BigUint::from(5u8);
        let private_exponent = BigUint::from(125u8);
        let ciphertext = plaintext.modpow(&exponent, &n);
        assert_eq!(
            solver.crt_decrypt(
                &ciphertext,
                &private_exponent,
                &exponent,
                &[BigUint::from(13u8), BigUint::from(13u8)],
            ),
            Some(plaintext)
        );
    }

    #[test]
    fn crt_decryption_rejects_invalid_inputs() {
        let solver = sequential_solver();
        assert!(
            solver
                .crt_decrypt(
                    &BigUint::one(),
                    &BigUint::one(),
                    &BigUint::from(3u8),
                    &[BigUint::zero(), BigUint::from(5u8)],
                )
                .is_none()
        );
        assert!(
            solver
                .crt_decrypt(
                    &BigUint::from(40u8),
                    &BigUint::from(3u8),
                    &BigUint::from(7u8),
                    &[BigUint::from(5u8), BigUint::from(7u8)],
                )
                .is_none()
        );
    }

    #[test]
    fn factor_only_rejects_zero_and_one() {
        let mut solver = sequential_solver();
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
    }

    #[test]
    fn factor_only_accepts_a_prime_input() {
        let mut solver = sequential_solver();
        let result = solver
            .solve(&RsaProblem::FactorOnly {
                n: BigUint::from(13u8),
            })
            .unwrap();

        assert!(result.verified);
        assert_eq!(result.factors, vec![BigUint::from(13u8)]);
    }

    #[test]
    fn factor_only_returns_a_complete_small_factorization() {
        let mut solver = sequential_solver();
        let result = solver
            .solve(&RsaProblem::FactorOnly {
                n: BigUint::from(15u8),
            })
            .unwrap();

        assert!(result.verified);
        assert_eq!(result.factors, vec![BigUint::from(3u8), BigUint::from(5u8)]);
    }

    #[test]
    fn factor_finds_an_exact_square_root_factor() {
        let mut solver = sequential_solver();
        let n = BigUint::from(13u8).pow(2);
        let (p, q) = solver.factor(&n).unwrap();
        assert_eq!(p, BigUint::from(13u8));
        assert_eq!(q, BigUint::from(13u8));
    }

    #[test]
    fn factor_only_detects_repeated_prime_factors() {
        let mut solver = sequential_solver();
        let result = solver
            .solve(&RsaProblem::FactorOnly {
                n: BigUint::from(169u16),
            })
            .unwrap();

        assert!(result.verified);
        assert_eq!(
            result.factors,
            vec![BigUint::from(13u8), BigUint::from(13u8)]
        );
    }

    #[test]
    fn multi_solver_does_not_silently_ignore_other_pairs() {
        let mut solver = sequential_solver();
        let pairs = vec![
            CipherPair {
                n: BigUint::from(15u8),
                e: BigUint::from(3u8),
                c: BigUint::from(2u8),
                e_provided: true,
                c_provided: true,
            },
            CipherPair {
                n: BigUint::from(77u8),
                e: BigUint::from(5u8),
                c: BigUint::from(3u8),
                e_provided: true,
                c_provided: true,
            },
        ];

        assert!(solver.solve(&RsaProblem::Multi(pairs)).is_none());
    }

    #[test]
    fn zero_time_limit_stops_before_factorization() {
        let mut solver = Solver::new(SolverConfig {
            time_limit: Some(Duration::ZERO),
            parallel: false,
            ..SolverConfig::default()
        });

        assert!(
            solver
                .solve(&RsaProblem::FactorOnly {
                    n: BigUint::from(15u8)
                })
                .is_none()
        );
    }

    #[test]
    fn configured_attack_list_is_respected() {
        let mut solver = Solver::new(SolverConfig {
            parallel: false,
            trial_division_bound: 100,
            attacks: Vec::new(),
            ..SolverConfig::default()
        });

        assert!(solver.factor(&BigUint::from(15u8)).is_none());
        assert!(solver.factor(&BigUint::from(169u16)).is_none());
    }

    #[test]
    fn configured_rayon_thread_count_runs_parallel_factorization() {
        let mut solver = Solver::new(SolverConfig {
            parallel: true,
            threads: 2,
            trial_division_bound: 2,
            attacks: vec![Attack::Fermat],
            max_iterations: 100,
            ..SolverConfig::default()
        });
        let n = BigUint::from(83u8) * BigUint::from(97u8);
        let (p, q) = solver.factor(&n).unwrap();
        assert_eq!(p * q, n);
    }

    #[test]
    fn configured_thread_count_creates_dedicated_pool() {
        // Regression: `threads` was stored but never used; positive count now builds dedicated pool, zero keeps global.
        for threads in [1usize, 2, 4] {
            let solver = Solver::new(SolverConfig {
                threads,
                ..SolverConfig::default()
            });
            let pool = solver.pool.as_ref().expect("dedicated pool expected");
            assert_eq!(pool.current_num_threads(), threads);
        }
        let solver = Solver::new(SolverConfig {
            threads: 0,
            ..SolverConfig::default()
        });
        assert!(solver.pool.is_none());
    }

    #[test]
    fn primality_screen_handles_small_and_64_bit_values() {
        assert!(is_probable_prime(&BigUint::from(2u8)));
        assert!(is_probable_prime(&BigUint::from(1_000_003u64)));
        assert!(!is_probable_prime(&BigUint::from(1_000_005u64)));
        assert!(!is_probable_prime(&BigUint::from(341_550_071_728_321u64)));
        assert!(!is_probable_prime(
            &(&BigUint::from(1_000_003u64) * BigUint::from(1_000_033u64))
        ));

        let large_prime =
            BigUint::parse_bytes(b"170141183460469231731687303715884105727", 10).unwrap();
        assert!(is_probable_prime(&large_prime));

        let large_composite =
            BigUint::from(1_000_000_000_039u64) * BigUint::from(1_000_000_000_061u64);
        assert!(!is_probable_prime(&large_composite));
    }

    #[test]
    fn pre_cancelled_factor_request_stops_immediately() {
        let mut solver = sequential_solver();
        let cancel = AtomicBool::new(true);
        assert!(
            solver
                .factor_with_cancel(&BigUint::from(8051u32), &cancel)
                .is_none()
        );
    }

    #[test]
    fn wiener_zero_limit_blocks_wiener_attack_in_solver() {
        let n = BigUint::from(1_022_117u32);
        let e = BigUint::from(816_077u32);
        let m = BigUint::from(424_242u32);
        let c = m.modpow(&e, &n);
        let pair = CipherPair {
            n,
            e,
            c,
            e_provided: true,
            c_provided: true,
        };
        let mut solver = Solver::new(SolverConfig {
            parallel: false,
            wiener_max_iterations: 0,
            attacks: Vec::new(),
            ..SolverConfig::default()
        });
        assert!(solver.solve(&RsaProblem::Single(pair)).is_none());
    }

    #[test]
    fn wiener_default_limit_recovers_sequentially_and_in_parallel() {
        let n = BigUint::from(1_022_117u32);
        let e = BigUint::from(816_077u32);
        let m = BigUint::from(424_242u32);
        let c = m.modpow(&e, &n);
        let pair = CipherPair {
            n,
            e,
            c,
            e_provided: true,
            c_provided: true,
        };

        let mut sequential = sequential_solver();
        let result = sequential
            .solve(&RsaProblem::Single(pair.clone()))
            .expect("sequential Wiener recovery");
        assert_eq!(result.attack, "Wiener");
        assert!(result.verified);
        assert_eq!(result.plaintext, Some(m.clone()));

        let mut parallel = Solver::new(SolverConfig {
            parallel: true,
            threads: 2,
            ..SolverConfig::default()
        });
        let result = parallel
            .solve(&RsaProblem::Single(pair))
            .expect("parallel Wiener recovery");
        assert_eq!(result.attack, "Wiener");
        assert_eq!(result.plaintext, Some(m));
    }

    #[test]
    fn ecm_only_solve_reports_ecm_attack() {
        // Only ECM is configured, so the reported attack must be ECM.
        let n = BigUint::from(91u32); // 7 * 13, factored by ECM in ecm tests with bound 20
        let e = BigUint::from(5u32); // gcd(5, phi(91)=72) == 1
        let m = BigUint::from(42u32);
        let c = m.modpow(&e, &n);
        let pair = CipherPair {
            n: n.clone(),
            e,
            c,
            e_provided: true,
            c_provided: true,
        };
        let mut solver = Solver::new(SolverConfig {
            parallel: false,
            attacks: vec![Attack::Ecm],
            ecm_bound: 20,
            ..SolverConfig::default()
        });
        let result = solver
            .solve(&RsaProblem::Single(pair))
            .expect("ECM-only solve should succeed");
        assert!(result.verified);
        assert_eq!(result.plaintext, Some(m));
        assert_eq!(result.attack, "ECM");
    }

    #[test]
    fn non_invertible_exponent_reports_factoring_succeeded_but_no_inverse() {
        // n = 101*103, phi(n) = 10200; gcd(10, 10200) = 10 != 1, so no private exponent exists.
        let n = BigUint::from(10403u32);
        let e = BigUint::from(10u32);
        let m = BigUint::from(42u32);
        let c = m.modpow(&e, &n);
        let pair = CipherPair {
            n,
            e,
            c,
            e_provided: true,
            c_provided: true,
        };
        let mut solver = sequential_solver();
        assert!(solver.solve(&RsaProblem::Single(pair)).is_none());
        let reason = solver
            .failure_reason()
            .expect("solver should record why decryption failed after factoring");
        assert!(
            reason.contains("no inverse"),
            "unexpected failure reason: {reason}"
        );
    }

    #[test]
    fn expired_deadline_stops_wiener_solver_path() {
        let n = BigUint::from(1_022_117u32);
        let e = BigUint::from(816_077u32);
        let m = BigUint::from(424_242u32);
        let c = m.modpow(&e, &n);
        let pair = CipherPair {
            n,
            e,
            c,
            e_provided: true,
            c_provided: true,
        };
        let mut solver = Solver::new(SolverConfig {
            time_limit: Some(Duration::ZERO),
            parallel: false,
            ..SolverConfig::default()
        });
        assert!(solver.solve(&RsaProblem::Single(pair)).is_none());
    }

    #[test]
    fn record_winner_recovers_result_from_poisoned_mutex() {
        let winner: Mutex<Option<(&'static str, BigUint, BigUint)>> = Mutex::new(None);
        let poisoned = AtomicBool::new(false);
        let cancel = AtomicBool::new(false);

        std::thread::scope(|scope| {
            let handle = scope.spawn(|| {
                let _guard = winner.lock().unwrap();
                panic!("poison the winner mutex for the test");
            });
            assert!(handle.join().is_err());
        });
        assert!(!poisoned.load(Ordering::Relaxed));

        record_winner(
            &winner,
            "Wiener",
            BigUint::from(1009u32),
            BigUint::from(1013u32),
            &cancel,
            &poisoned,
        );

        assert!(poisoned.load(Ordering::Relaxed));
        assert!(cancel.load(Ordering::Relaxed));
        let recovered = winner
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .clone();
        assert_eq!(
            recovered,
            Some(("Wiener", BigUint::from(1009u32), BigUint::from(1013u32)))
        );
    }

    #[test]
    fn parallel_solver_small_modulus_uses_sequential_path() {
        let mut solver = Solver::new(SolverConfig {
            parallel: true,
            threads: 4,
            ..SolverConfig::default()
        });
        let n = BigUint::from(15u32);
        let (p, q) = solver.factor(&n).unwrap();
        assert_eq!(&p * &q, n);
        assert_eq!(p, BigUint::from(3u32));
        assert_eq!(q, BigUint::from(5u32));
    }

    #[test]
    fn parallel_solver_large_modulus_uses_parallel_path() {
        let mut solver = Solver::new(SolverConfig {
            parallel: true,
            threads: 4,
            ..SolverConfig::default()
        });
        let n = BigUint::from(1_000_000_007u64) * BigUint::from(1_000_000_009u64);
        assert!(n.bits() >= 48, "expected n.bits() >= 48, got {}", n.bits());
        let (p, q) = solver.factor(&n).unwrap();
        assert_eq!(&p * &q, n);
        assert!(p > BigUint::one() && q > BigUint::one());
    }

    #[test]
    fn parallel_solver_pre_cancelled_returns_none() {
        let mut solver = Solver::new(SolverConfig {
            parallel: true,
            threads: 4,
            ..SolverConfig::default()
        });
        let cancel = AtomicBool::new(true);
        assert!(
            solver
                .factor_with_cancel(&BigUint::from(15u32), &cancel)
                .is_none()
        );
    }

    #[test]
    fn parallel_solver_expired_deadline_returns_none() {
        let mut solver = Solver::new(SolverConfig {
            parallel: true,
            threads: 4,
            time_limit: Some(Duration::ZERO),
            ..SolverConfig::default()
        });
        assert!(solver.factor(&BigUint::from(15u32)).is_none());
    }

    #[test]
    fn parallel_solver_different_thread_counts_agree() {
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

    #[test]
    fn parallel_multi_prime_factor_does_not_cancel_recursive_factoring() {
        let p1 = BigUint::from(2658625969u64);
        let p2 = BigUint::from(2767054501u64);
        let p3 = BigUint::from(2922295637u64);
        let n = &p1 * &p2 * &p3;
        let e = BigUint::from(65537u32);

        let message = BigUint::from_bytes_be(b"CTF{ok}");
        let c = message.modpow(&e, &n);

        // Test decryption with parallel solver
        let mut solver = Solver::new(SolverConfig {
            parallel: true,
            threads: 4,
            ..SolverConfig::default()
        });
        let rsa = RSA::new(n.clone(), e.clone());
        let decrypted = rsa.decrypt(&c, &mut solver);
        assert_eq!(decrypted, Some(message.clone()));

        // Test factor-only with parallel solver
        let mut solver2 = Solver::new(SolverConfig {
            parallel: true,
            threads: 4,
            ..SolverConfig::default()
        });
        let result = solver2
            .solve(&RsaProblem::FactorOnly { n: n.clone() })
            .expect("factor-only should succeed");
        assert!(result.verified);
        let product: BigUint = result.factors.iter().cloned().product();
        assert_eq!(product, n);
    }
}
