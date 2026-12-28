use std::collections::{HashMap, HashSet};
use std::fs;
use std::io::IsTerminal;
use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use clap::{ArgAction, Parser};
use num_bigint::{BigInt, BigUint};
use num_traits::{Num, ToPrimitive};
use phi::attacks::coppersmith::coppersmith_univariate;
use phi::attacks::roca::detect as roca_detect;
use phi::decode::{DecodedPlaintext, decode};
use phi::parsing::rsa_keys::{parse_rsa_private_key_pem, parse_rsa_public_key_pem};
use phi::rsa::{
    Attack, CipherPair, JsonResult, RSA, RsaProblem, Solver, SolverConfig, decrypt_common_modulus,
    decrypt_hastad, franklin_reiter,
};

/// Maximum `--threads` value accepted by the CLI. Requesting more worker
/// threads than this is a configuration error, not a reason to spawn (and
/// likely fail to spawn) an unbounded number of OS threads.
const MAX_CLI_THREADS: usize = 1024;

const BANNER: &str = r"░▒▓███████▓▒░░▒▓█▓▒░░▒▓█▓▒░▒▓█▓▒░
░▒▓█▓▒░░▒▓█▓▒░▒▓█▓▒░░▒▓█▓▒░▒▓█▓▒░
░▒▓█▓▒░░▒▓█▓▒░▒▓█▓▒░░▒▓█▓▒░▒▓█▓▒░
░▒▓███████▓▒░░▒▓████████▓▒░▒▓█▓▒░
░▒▓█▓▒░      ░▒▓█▓▒░░▒▓█▓▒░▒▓█▓▒░
░▒▓█▓▒░      ░▒▓█▓▒░░▒▓█▓▒░▒▓█▓▒░
░▒▓█▓▒░      ░▒▓█▓▒░░▒▓█▓▒░▒▓█▓▒░";

#[derive(Parser, Debug)]
#[command(
    version,
    about = "RSA factorization and cryptanalysis toolkit",
    after_help = "Terms (integers are decimal, or hex with a 0x prefix):\n  n       modulus (= p * q)\n  p, q    prime factors of n\n  e       public exponent\n  d       private exponent (for franklin-reiter: known message difference)\n  c       ciphertext (encrypted message)"
)]
struct Cli {
    #[arg(
        short = 'T',
        long = "threads",
        default_value = "0",
        global = true,
        help = "Worker threads for parallel solving"
    )]
    threads: usize,

    #[arg(
        short = 'j',
        long = "json",
        global = true,
        help = "Print pretty-printed JSON on stdout"
    )]
    json: bool,

    #[arg(
        long = "diagnostics",
        global = true,
        help = "Record per-attack diagnostics (included in JSON output)"
    )]
    diagnostics: bool,

    #[arg(
        long = "progress",
        global = true,
        help = "Emit a human-readable attack trace to stderr"
    )]
    progress: bool,

    #[arg(
        short = 'q',
        long = "quiet",
        global = true,
        help = "Print only the result value, no banners or timing"
    )]
    quiet: bool,

    #[arg(
        short = 'v',
        long = "verbose",
        global = true,
        help = "Emit per-attack JSON events and record diagnostics"
    )]
    verbose: bool,

    #[arg(
        long = "no-banner",
        global = true,
        help = "Suppress the startup banner"
    )]
    no_banner: bool,

    #[arg(
        long = "max-iterations",
        global = true,
        help = "Iteration budget for Fermat and Pollard-Brent (default 1000000)"
    )]
    max_iterations: Option<u64>,

    #[command(subcommand)]
    command: Commands,
}

#[derive(clap::Subcommand, Debug)]
enum Commands {
    #[command(about = "Factor n into primes")]
    Factor {
        #[arg(help = "Modulus n to factor")]
        n: String,
        #[arg(
            short = 't',
            long,
            help = "Time limit in seconds; only checked between attacks"
        )]
        time_limit: Option<f64>,
    },
    #[command(about = "Recover the plaintext from a single ciphertext")]
    Decrypt {
        #[arg(help = "Modulus n")]
        n: String,
        #[arg(help = "Public exponent e")]
        e: String,
        #[arg(help = "Ciphertext c")]
        c: String,
        #[arg(
            short = 't',
            long,
            help = "Time limit in seconds; only checked between attacks"
        )]
        time_limit: Option<f64>,
    },
    #[command(about = "Håstad broadcast attack (same message, small e)")]
    Hastad {
        #[arg(help = "Public exponent e (same for every modulus)")]
        e: u32,
        #[arg(
            long = "ciphertext",
            action = ArgAction::Append,
            required = true,
            help = "Ciphertext c for one modulus (repeat)"
        )]
        ciphertexts: Vec<String>,
        #[arg(
            long = "modulus",
            action = ArgAction::Append,
            required = true,
            help = "Modulus n (repeat, same order as --ciphertext)"
        )]
        moduli: Vec<String>,
    },
    #[command(about = "Common-modulus attack (same n, coprime exponents)")]
    CommonModulus {
        #[arg(help = "Shared modulus n")]
        n: String,
        #[arg(help = "First public exponent e1")]
        e1: String,
        #[arg(help = "Ciphertext c1 under e1")]
        c1: String,
        #[arg(help = "Second public exponent e2")]
        e2: String,
        #[arg(help = "Ciphertext c2 under e2")]
        c2: String,
        #[arg(
            short = 't',
            long,
            help = "Time limit in seconds; only checked between attacks"
        )]
        time_limit: Option<f64>,
    },
    #[command(about = "Franklin-Reiter related-message attack (e = 3)")]
    FranklinReiter {
        #[arg(help = "Modulus n")]
        n: String,
        #[arg(help = "Public exponent e (must be 3)")]
        e: String,
        #[arg(help = "Ciphertext c1 of message m")]
        c1: String,
        #[arg(help = "Ciphertext c2 of message m + d")]
        c2: String,
        #[arg(help = "Known message difference d = m2 - m1")]
        d: String,
        #[arg(
            short = 't',
            long,
            help = "Time limit in seconds; only checked between attacks"
        )]
        time_limit: Option<f64>,
    },
    #[command(about = "Find a shared prime factor across moduli")]
    SharedFactor {
        #[arg(
            long = "modulus",
            action = ArgAction::Append,
            required = true,
            help = "Modulus n (repeat at least twice)"
        )]
        moduli: Vec<String>,
    },
    #[command(about = "Print the components of a PEM RSA key")]
    InspectKey {
        #[arg(help = "PEM file with a public or private RSA key")]
        pem_file: String,
        #[arg(
            short = 't',
            long,
            help = "Time limit in seconds; only checked between attacks"
        )]
        time_limit: Option<f64>,
    },
    #[command(about = "Find small roots of a monic polynomial mod N")]
    Coppersmith {
        #[arg(
            long = "coeff",
            action = ArgAction::Append,
            required = true,
            help = "Polynomial coefficient (repeat, constant term first)"
        )]
        coeffs: Vec<String>,
        #[arg(long, help = "Modulus N")]
        modulus: String,
        #[arg(long, help = "Root bound X (searches |root| <= X)")]
        bound: String,
        #[arg(long, help = "Shift parameter m (default 2)")]
        shift: Option<u32>,
        #[arg(
            short = 't',
            long,
            help = "Time limit in seconds; only checked between attacks"
        )]
        time_limit: Option<f64>,
    },
    #[command(about = "Check a key for the ROCA (RSALib) fingerprint")]
    Roca {
        #[arg(help = "PEM file with a public or private RSA key")]
        pem_file: String,
        #[arg(
            short = 't',
            long,
            help = "Time limit in seconds; only checked between attacks"
        )]
        time_limit: Option<f64>,
    },
    #[command(about = "Factor n with Williams p+1 (smooth p+1)")]
    WilliamsP1 {
        #[arg(help = "Modulus n to factor")]
        n: String,
        #[arg(
            short = 't',
            long,
            help = "Time limit in seconds; only checked between attacks"
        )]
        time_limit: Option<f64>,
        #[arg(long, help = "Smoothness bound B (default 10000)")]
        bound: Option<String>,
    },
    #[command(
        about = "Automatically try attacks on n, e, c or a parameter file",
        after_help = "Examples:\n  phi auto --n <N> --e <E> --c <C>\n  phi auto --file challenge.txt\n\nParameter file format, one entry per line (decimal or 0x hex):\n  n = <modulus>\n  e = <public exponent>\n  c = <ciphertext>\nFor several pairs use indexed keys n1/e1/c1, n2/e2/c2, ...\nA bare n with no e/c means factor-only mode."
    )]
    Auto {
        #[arg(long, help = "Modulus (decimal or 0x hex)")]
        n: Option<String>,
        #[arg(long, help = "Public exponent (required with --c)")]
        e: Option<String>,
        #[arg(long, help = "Ciphertext (required with --e)")]
        c: Option<String>,
        #[arg(
            long,
            help = "Parameter file (see below); cannot be combined with --n/--e/--c"
        )]
        file: Option<String>,
        #[arg(
            short = 't',
            long,
            help = "Time limit in seconds; only checked between attacks"
        )]
        time_limit: Option<f64>,
        #[arg(long, help = "Run attacks sequentially instead of in parallel")]
        sequential: bool,
        #[arg(
            long,
            help = "Known plaintext offset d = m2 - m1 for Franklin-Reiter (e = 3)"
        )]
        fr_offset: Option<String>,
    },
}

#[derive(Clone, Debug)]
struct ParsedParams {
    n: Vec<(String, BigUint)>,
    e: Vec<(String, BigUint)>,
    c: Vec<(String, BigUint)>,
}

/// Maximum number of decimal digits accepted from the CLI / parameter
/// files. Decimal parsing is superlinear in the digit count, so an
/// unbounded digit string is a denial-of-service vector even before any
/// solving starts. 20,000 digits is ~66,000 bits — far beyond any RSA
/// challenge modulus (8,192-bit moduli need 2,467 digits) — while keeping
/// worst-case parsing time bounded.
const MAX_DECIMAL_DIGITS: usize = 20_000;
const MAX_HEX_DIGITS: usize = 80_000;
/// Maximum input file size read by the CLI (parameter and PEM files).
/// Matches the 16 MiB caps enforced by the PEM/DER parsers, but checked
/// while reading instead of after the whole file is in memory.
const MAX_INPUT_FILE_BYTES: u64 = 16 * 1024 * 1024;

fn read_input_file(path: &Path) -> Result<String, String> {
    use std::io::Read;
    let file =
        fs::File::open(path).map_err(|e| format!("failed to read parameter file {path:?}: {e}"))?;
    let mut contents = String::new();
    file.take(MAX_INPUT_FILE_BYTES + 1)
        .read_to_string(&mut contents)
        .map_err(|e| format!("failed to read parameter file {path:?}: {e}"))?;
    if contents.len() as u64 > MAX_INPUT_FILE_BYTES {
        return Err(format!(
            "input file {path:?} exceeds the {MAX_INPUT_FILE_BYTES}-byte limit"
        ));
    }
    Ok(contents)
}

fn parse_biguint(value: &str) -> Result<BigUint, String> {
    let trimmed = value.trim();
    let (radix, digits) = if trimmed.starts_with("0x") || trimmed.starts_with("0X") {
        (16, &trimmed[2..])
    } else {
        (10, trimmed)
    };
    let limit = if radix == 16 {
        MAX_HEX_DIGITS
    } else {
        MAX_DECIMAL_DIGITS
    };
    if digits.len() > limit {
        return Err(format!("integer exceeds the {limit}-digit input limit"));
    }
    BigUint::parse_bytes(digits.as_bytes(), radix)
        .ok_or_else(|| format!("invalid integer: {value}"))
}

fn parse_bigint(value: &str) -> Result<BigInt, String> {
    let trimmed = value.trim();
    let (radix, digits, negative) = if let Some(rest) = trimmed.strip_prefix('-') {
        if let Some(hex) = rest.strip_prefix("0x").or_else(|| rest.strip_prefix("0X")) {
            (16, hex, true)
        } else {
            (10, rest, true)
        }
    } else if let Some(hex) = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
    {
        (16, hex, false)
    } else {
        (10, trimmed, false)
    };
    let limit = if radix == 16 {
        MAX_HEX_DIGITS
    } else {
        MAX_DECIMAL_DIGITS
    };
    if digits.len() > limit {
        return Err(format!("integer exceeds the {limit}-digit input limit"));
    }
    let magnitude =
        BigInt::from_str_radix(digits, radix).map_err(|_| format!("invalid integer: {value}"))?;
    if negative {
        Ok(-magnitude)
    } else {
        Ok(magnitude)
    }
}

/// Color is for interactive terminals only: never in quiet/JSON mode,
/// never when stdout is piped, and never when NO_COLOR is set.
fn color_enabled(quiet: bool, json: bool) -> bool {
    !quiet && !json && std::env::var_os("NO_COLOR").is_none() && std::io::stdout().is_terminal()
}

fn styled_label(enabled: bool, label: &str) -> String {
    if enabled {
        format!("\x1b[2m{label}\x1b[0m")
    } else {
        label.to_owned()
    }
}

fn styled_ok(enabled: bool, text: &str) -> String {
    if enabled {
        format!("\x1b[32m{text}\x1b[0m")
    } else {
        text.to_owned()
    }
}

fn styled_warn(enabled: bool, text: &str) -> String {
    if enabled {
        format!("\x1b[33m{text}\x1b[0m")
    } else {
        text.to_owned()
    }
}

fn verified_word(enabled: bool, verified: bool) -> String {
    if verified {
        styled_ok(enabled, "yes")
    } else {
        styled_warn(enabled, "no")
    }
}

/// Print a decoded plaintext result, honoring `--quiet` (value only) and
/// default (full decoded output with verification).
fn indent_block(text: &str) -> String {
    text.lines()
        .map(|line| {
            if line.is_empty() {
                String::new()
            } else {
                format!("  {line}")
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}

fn format_duration(d: Duration) -> String {
    let micros = d.as_micros();
    if micros < 1_000 {
        format!("{micros}µs")
    } else if micros < 1_000_000 {
        format!("{:.2}ms", d.as_secs_f64() * 1_000.0)
    } else if d.as_secs() < 60 {
        format!("{:.2}s", d.as_secs_f64())
    } else {
        let secs = d.as_secs();
        let mins = secs / 60;
        let rem = d.as_secs_f64() - (mins * 60) as f64;
        format!("{mins}m {rem:.1}s")
    }
}

fn print_decoded(quiet: bool, color: bool, decoded: &DecodedPlaintext) {
    print_decoded_with_options(quiet, color, decoded, true);
}

fn print_decoded_with_options(
    quiet: bool,
    color: bool,
    decoded: &DecodedPlaintext,
    show_verified: bool,
) {
    if quiet {
        println!("{}", decoded.integer);
        return;
    }
    print_field(color, "integer", &decoded.integer);
    print_field(color, "hex", &decoded.hex);
    print_field(color, "bytes", decoded.bytes.len());
    if let Some(ref utf8) = decoded.utf8 {
        print_field(color, "utf8", utf8);
    }
    if let Some(ref ascii) = decoded.ascii {
        print_field(color, "ascii", ascii);
    }
    if let Some(ref msg) = decoded.pkcs1_v15_message {
        let msg_hex: String = msg.iter().map(|b| format!("{b:02x}")).collect();
        print_field(color, "pkcs#1 hex", msg_hex);
        if let Ok(s) = std::str::from_utf8(msg) {
            print_field(color, "pkcs#1 utf8", s);
        }
    }
    if show_verified {
        print_field(
            color,
            "verified",
            format!("{} (re-encryption matches)", styled_ok(color, "yes")),
        );
    }
}

/// One factor for the `factor` command: a prime factor, or an unsplit
/// composite cofactor that could not be factored within the budget.
#[derive(Clone, Debug)]
struct FactorEntry {
    value: BigUint,
    composite: bool,
}

fn factor_entry_label(entry: &FactorEntry) -> String {
    if entry.composite {
        format!("composite:{}", entry.value)
    } else {
        entry.value.to_string()
    }
}

/// Append the prime factors of `value` to `out`. If complete factoring
/// fails, retry one split so partially factored values still expose their
/// prime factors; anything that still cannot be split is labelled composite.
fn collect_factor_entries(
    solver: &mut Solver,
    value: &BigUint,
    start: &Instant,
    cancel: &AtomicBool,
    out: &mut Vec<FactorEntry>,
) {
    if let Some(factors) = solver.factor_completely(value, start, cancel) {
        out.extend(factors.into_iter().map(|f| FactorEntry {
            value: f,
            composite: false,
        }));
        return;
    }
    let expired = solver
        .config()
        .time_limit
        .is_some_and(|limit| start.elapsed() >= limit);
    if !expired
        && !cancel.load(Ordering::Relaxed)
        && let Some((a, b)) = solver.factor_with_cancel(value, cancel)
    {
        collect_factor_entries(solver, &a, start, cancel, out);
        collect_factor_entries(solver, &b, start, cancel, out);
        return;
    }
    out.push(FactorEntry {
        value: value.clone(),
        composite: true,
    });
}

fn print_factor_list(
    quiet: bool,
    color: bool,
    n: &BigUint,
    entries: &[FactorEntry],
    verified: bool,
    elapsed: Duration,
) {
    if quiet {
        for entry in entries {
            println!("{}", factor_entry_label(entry));
        }
        return;
    }
    let factors = entries
        .iter()
        .map(|entry| {
            if entry.composite {
                styled_warn(color, &format!("composite:{}", entry.value))
            } else {
                entry.value.to_string()
            }
        })
        .collect::<Vec<_>>()
        .join(", ");
    print_field(color, "n", format!("{n} ({} bits)", n.bits()));
    print_field(color, "factors", factors);
    print_field(color, "verified", verified_word(color, verified));
    print_field(color, "elapsed", format_duration(elapsed));
}

/// Print a factorization result, honoring `--quiet` (values only).
fn print_factors(
    quiet: bool,
    color: bool,
    n: &BigUint,
    p: &BigUint,
    q: &BigUint,
    elapsed: Duration,
) {
    if quiet {
        println!("{p}");
        println!("{q}");
        return;
    }
    print_field(color, "n", format!("{n} ({} bits)", n.bits()));
    print_field(color, "p", p);
    print_field(color, "q", q);
    print_field(color, "verified", verified_word(color, p * q == *n));
    print_field(color, "elapsed", format_duration(elapsed));
}

fn parse_duration(seconds: Option<f64>) -> Result<Option<Duration>, String> {
    seconds
        .map(|value| {
            if !value.is_finite() || value < 0.0 {
                return Err("time limit must be a finite, non-negative number".to_owned());
            }
            Duration::try_from_secs_f64(value)
                .map_err(|_| "time limit is outside the supported range".to_owned())
        })
        .transpose()
}

fn parse_parameter_file(path: &Path) -> Result<ParsedParams, String> {
    let contents = read_input_file(path)?;

    let mut n_entries = Vec::new();
    let mut e_entries = Vec::new();
    let mut c_entries = Vec::new();
    let mut seen_keys = HashSet::new();

    for (line_no, raw_line) in contents.lines().enumerate() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }

        let eq_pos = line
            .find('=')
            .ok_or_else(|| format!("line {}: missing '=' in '{line}'", line_no + 1))?;

        let key = line[..eq_pos].trim().to_lowercase();
        if key.is_empty() {
            return Err(format!("line {}: empty key", line_no + 1));
        }
        if !seen_keys.insert(key.clone()) {
            return Err(format!("line {}: duplicate key '{key}'", line_no + 1));
        }
        let value = line[eq_pos + 1..].trim();

        let value = if value.len() >= 2
            && ((value.starts_with('"') && value.ends_with('"'))
                || (value.starts_with('\'') && value.ends_with('\'')))
        {
            &value[1..value.len() - 1]
        } else {
            value
        };

        let parsed = parse_biguint(value).map_err(|e| format!("line {}: {e}", line_no + 1))?;

        if key == "n" {
            n_entries.push((key.clone(), parsed));
        } else if key == "e" {
            e_entries.push((key.clone(), parsed));
        } else if key == "c" {
            c_entries.push((key.clone(), parsed));
        } else if let Some(index) = key.strip_prefix('n') {
            if index.parse::<usize>().is_ok() {
                n_entries.push((key, parsed));
            } else {
                return Err(format!("line {}: unknown key '{key}'", line_no + 1));
            }
        } else if let Some(index) = key.strip_prefix('e') {
            if index.parse::<usize>().is_ok() {
                e_entries.push((key, parsed));
            } else {
                return Err(format!("line {}: unknown key '{key}'", line_no + 1));
            }
        } else if let Some(index) = key.strip_prefix('c') {
            if index.parse::<usize>().is_ok() {
                c_entries.push((key, parsed));
            } else {
                return Err(format!("line {}: unknown key '{key}'", line_no + 1));
            }
        } else {
            return Err(format!("line {}: unknown key '{key}'", line_no + 1));
        }
    }

    Ok(ParsedParams {
        n: n_entries,
        e: e_entries,
        c: c_entries,
    })
}

fn build_cipher_pairs(params: &ParsedParams) -> Result<Vec<CipherPair>, String> {
    if params.n.is_empty() {
        return Err("parameter file must specify at least one modulus (n)".to_owned());
    }

    let mut indices: HashMap<String, CipherPair> = HashMap::new();
    let mut has_e: HashSet<String> = HashSet::new();
    let mut has_c: HashSet<String> = HashSet::new();

    for (key, n_val) in &params.n {
        let index = key.trim_start_matches('n');
        indices.insert(
            index.to_string(),
            CipherPair {
                n: n_val.clone(),
                e: BigUint::from(0u8),
                c: BigUint::from(0u8),
                e_provided: false,
                c_provided: false,
            },
        );
    }

    for (key, e_val) in &params.e {
        let index = key.trim_start_matches('e');
        has_e.insert(index.to_string());
        let entry = indices
            .get_mut(index)
            .ok_or_else(|| format!("e{index} specified without matching n{index}"))?;
        entry.e = e_val.clone();
        entry.e_provided = true;
    }

    for (key, c_val) in &params.c {
        let index = key.trim_start_matches('c');
        has_c.insert(index.to_string());
        let entry = indices
            .get_mut(index)
            .ok_or_else(|| format!("c{index} specified without matching n{index}"))?;
        entry.c = c_val.clone();
        entry.c_provided = true;
    }

    if has_e.contains("") != has_c.contains("") {
        return Err("bare n entry must provide both e and c, or neither".to_owned());
    }

    for index in indices.keys() {
        if !index.is_empty() && (!has_e.contains(index) || !has_c.contains(index)) {
            return Err(format!(
                "indexed entry n{index} is missing e{index} or c{index}"
            ));
        }
    }

    let mut result: Vec<CipherPair> = indices.into_values().collect();
    result.sort_by(|a, b| a.n.cmp(&b.n));
    Ok(result)
}

fn attach_diagnostics(result: &mut JsonResult, solver: &Solver) {
    if solver.config().enable_diagnostics {
        result.diagnostics = Some(solver.diagnostics().to_vec());
    }
}

/// Gradient stops (RGB) for the banner, top to bottom.
const BANNER_GRADIENT: [(u8, u8, u8); 3] = [(56, 189, 248), (167, 139, 250), (244, 114, 182)];

fn banner_line_color(index: usize, total: usize) -> (u8, u8, u8) {
    let t = if total <= 1 {
        0.0
    } else {
        index as f64 / (total - 1) as f64
    };
    let (from, to, local) = if t < 0.5 {
        (BANNER_GRADIENT[0], BANNER_GRADIENT[1], t * 2.0)
    } else {
        (BANNER_GRADIENT[1], BANNER_GRADIENT[2], (t - 0.5) * 2.0)
    };
    let mix = |a: u8, b: u8| (a as f64 + (b as f64 - a as f64) * local).round() as u8;
    (mix(from.0, to.0), mix(from.1, to.1), mix(from.2, to.2))
}

/// Banner on stderr, with blank lines around it, so stdout (values or
/// JSON) stays clean for piping. Shown only on interactive terminals when
/// neither `--quiet` nor `--json` is set.
fn print_banner() {
    if !std::io::stderr().is_terminal() {
        return;
    }
    let color = std::env::var_os("NO_COLOR").is_none();
    eprintln!();
    let lines: Vec<&str> = BANNER.lines().collect();
    for (i, line) in lines.iter().enumerate() {
        if color {
            let (r, g, b) = banner_line_color(i, lines.len());
            eprintln!("  \x1b[1;38;2;{r};{g};{b}m{line}\x1b[0m");
        } else {
            eprintln!("  {line}");
        }
    }
    eprintln!();
}

const FIELD_WIDTH: usize = 14;
const FIELD_INDENT: usize = 2 + FIELD_WIDTH + 2;

fn terminal_width() -> usize {
    std::env::var("COLUMNS")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
        .filter(|&w| w >= FIELD_INDENT + 20)
        .unwrap_or(100)
}

fn print_separator(color: bool) {
    let rule = "─".repeat(terminal_width() - 2);
    println!("  {}", styled_label(color, &rule));
}

fn value_style(label: &str) -> &'static str {
    match label {
        "attack" => "\x1b[1;36m",
        "utf8" | "ascii" | "plaintext" | "pkcs#1 utf8" | "root" => "\x1b[1;32m",
        "hex" | "pkcs#1 hex" => "\x1b[33m",
        "elapsed" => "\x1b[2m",
        _ => "",
    }
}

fn print_field(color: bool, label: &str, value: impl std::fmt::Display) {
    let text = value.to_string();
    let avail = terminal_width() - FIELD_INDENT;

    let mut wrapped: Vec<&str> = Vec::new();
    if text.len() <= avail || text.contains('\x1b') {
        wrapped.push(text.as_str());
    } else {
        let mut rest = text.as_str();
        while rest.len() > avail {
            let mut split = avail;
            let mut last_space = 0;
            for (idx, ch) in rest.char_indices() {
                if idx > avail {
                    break;
                }
                if ch.is_whitespace() {
                    last_space = idx + ch.len_utf8();
                }
            }
            if last_space >= avail / 2 {
                split = last_space;
            } else {
                while !rest.is_char_boundary(split) {
                    split -= 1;
                }
            }
            wrapped.push(&rest[..split]);
            rest = rest[split..].trim_start();
        }
        if !rest.is_empty() {
            wrapped.push(rest);
        }
    }

    let prefix = styled_label(color, &format!("{label:<FIELD_WIDTH$}"));
    let pad = " ".repeat(FIELD_INDENT);
    let style = if color && !text.contains('\x1b') {
        value_style(label)
    } else {
        ""
    };
    let styled = |line: &str| {
        if style.is_empty() {
            line.to_owned()
        } else {
            format!("{style}{line}\x1b[0m")
        }
    };
    for (i, line) in wrapped.iter().enumerate() {
        if i == 0 {
            println!("  {prefix}  {}", styled(line));
        } else {
            println!("{pad}{}", styled(line));
        }
    }
}

fn run(cli: Cli, json: bool) -> Result<(), String> {
    let max_iterations = cli.max_iterations.unwrap_or(1_000_000);
    if max_iterations == 0 {
        return Err("max-iterations must be at least 1".to_owned());
    }
    let color = color_enabled(cli.quiet, json);
    if cli.threads > MAX_CLI_THREADS {
        return Err(format!(
            "threads must be at most {MAX_CLI_THREADS} (0 selects the Rayon default)"
        ));
    }
    match cli.command {
        Commands::Factor { n, time_limit } => {
            let n = parse_biguint(&n)?;
            let mut solver = Solver::new(SolverConfig {
                time_limit: parse_duration(time_limit)?,
                max_iterations,
                threads: cli.threads,
                enable_diagnostics: cli.diagnostics,
                enable_progress: cli.progress,
                enable_progress_json: cli.verbose,
                ..SolverConfig::default()
            });
            let start = Instant::now();
            let cancel = AtomicBool::new(false);
            match solver.factor(&n) {
                Some((p, q)) => {
                    let mut entries = Vec::new();
                    for part in [&p, &q] {
                        collect_factor_entries(&mut solver, part, &start, &cancel, &mut entries);
                    }
                    entries.sort_by(|a, b| a.value.cmp(&b.value));
                    let verified = entries
                        .iter()
                        .fold(BigUint::from(1u8), |acc, e| acc * &e.value)
                        == n;
                    if !verified {
                        return Err("internal error: factors do not multiply to n".to_owned());
                    }
                    if json {
                        let mut result = JsonResult::success("factor");
                        if entries.len() == 2 && entries.iter().all(|e| !e.composite) {
                            result.p = Some(entries[0].value.to_string());
                            result.q = Some(entries[1].value.to_string());
                        }
                        result.factors = Some(entries.iter().map(factor_entry_label).collect());
                        result.verified = Some(true);
                        result.elapsed_micros = Some(start.elapsed().as_micros());
                        attach_diagnostics(&mut result, &solver);
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&result).map_err(|e| e.to_string())?
                        );
                    } else {
                        print_factor_list(
                            cli.quiet,
                            color,
                            &n,
                            &entries,
                            verified,
                            start.elapsed(),
                        );
                    }
                }
                None => {
                    let message = "no factorization found within the configured budget";
                    if json {
                        let mut result = JsonResult::error("factor", message);
                        attach_diagnostics(&mut result, &solver);
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&result).map_err(|e| e.to_string())?
                        );
                    }
                    return Err(message.to_owned());
                }
            }
        }
        Commands::Decrypt {
            n,
            e,
            c,
            time_limit,
        } => {
            let rsa = RSA::new(parse_biguint(&n)?, parse_biguint(&e)?);
            let ciphertext = parse_biguint(&c)?;
            let mut solver = Solver::new(SolverConfig {
                time_limit: parse_duration(time_limit)?,
                max_iterations,
                threads: cli.threads,
                enable_diagnostics: cli.diagnostics,
                enable_progress: cli.progress,
                enable_progress_json: cli.verbose,
                ..SolverConfig::default()
            });
            let start = Instant::now();
            match rsa.decrypt(&ciphertext, &mut solver) {
                Some(message) => {
                    if json {
                        let decoded = decode(&message, Some(&rsa.n));
                        let mut result = JsonResult::success("decrypt");
                        result.plaintext = Some(message.to_string());
                        result.plaintext_hex = Some(decoded.hex);
                        result.plaintext_utf8 = decoded.utf8;
                        result.plaintext_ascii = decoded.ascii;
                        result.verified = Some(true);
                        result.elapsed_micros = Some(start.elapsed().as_micros());
                        attach_diagnostics(&mut result, &solver);
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&result).map_err(|e| e.to_string())?
                        );
                    } else {
                        let decoded = decode(&message, Some(&rsa.n));
                        print_decoded(cli.quiet, color, &decoded);
                        if !cli.quiet {
                            print_field(color, "elapsed", format_duration(start.elapsed()));
                        }
                    }
                }
                None => {
                    let message = solver
                        .failure_reason()
                        .map(|reason| format!("decryption failed: {reason}"))
                        .unwrap_or_else(|| {
                            "decryption failed or the input is not supported".to_owned()
                        });
                    if json {
                        let mut result = JsonResult::error("decrypt", message.clone());
                        attach_diagnostics(&mut result, &solver);
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&result).map_err(|e| e.to_string())?
                        );
                    }
                    return Err(message);
                }
            }
        }
        Commands::Hastad {
            e,
            ciphertexts,
            moduli,
        } => {
            let ciphertexts = ciphertexts
                .iter()
                .map(|value| parse_biguint(value))
                .collect::<Result<Vec<_>, _>>()?;
            let moduli = moduli
                .iter()
                .map(|value| parse_biguint(value))
                .collect::<Result<Vec<_>, _>>()?;
            let start = Instant::now();
            match decrypt_hastad(&ciphertexts, &moduli, e) {
                Some(message) => {
                    let elapsed = start.elapsed();
                    if json {
                        let decoded = decode(&message, None);
                        let mut result = JsonResult::success("hastad");
                        result.attack = Some("HastadBroadcast".to_string());
                        result.plaintext = Some(message.to_string());
                        result.plaintext_hex = Some(decoded.hex);
                        result.plaintext_utf8 = decoded.utf8;
                        result.plaintext_ascii = decoded.ascii;
                        result.verified = Some(true);
                        result.elapsed_micros = Some(elapsed.as_micros());
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&result).map_err(|e| e.to_string())?
                        );
                    } else {
                        let decoded = decode(&message, None);
                        print_decoded(cli.quiet, color, &decoded);
                        if !cli.quiet {
                            print_field(color, "elapsed", format_duration(elapsed));
                        }
                    }
                }
                None => return Err("Håstad attack failed or inputs were invalid".to_owned()),
            }
        }
        Commands::CommonModulus {
            n,
            e1,
            c1,
            e2,
            c2,
            time_limit,
        } => {
            let _ = parse_duration(time_limit)?;
            let n = parse_biguint(&n)?;
            let e1 = parse_biguint(&e1)?;
            let c1 = parse_biguint(&c1)?;
            let e2 = parse_biguint(&e2)?;
            let c2 = parse_biguint(&c2)?;
            let start = Instant::now();
            match decrypt_common_modulus(&n, &e1, &c1, &e2, &c2) {
                Some(message) => {
                    let elapsed = start.elapsed();
                    if json {
                        let decoded = decode(&message, Some(&n));
                        let mut result = JsonResult::success("common-modulus");
                        result.attack = Some("CommonModulus".to_string());
                        result.plaintext = Some(message.to_string());
                        result.plaintext_hex = Some(decoded.hex);
                        result.plaintext_utf8 = decoded.utf8;
                        result.plaintext_ascii = decoded.ascii;
                        result.verified = Some(true);
                        result.elapsed_micros = Some(elapsed.as_micros());
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&result).map_err(|e| e.to_string())?
                        );
                    } else {
                        let decoded = decode(&message, Some(&n));
                        print_decoded(cli.quiet, color, &decoded);
                        if !cli.quiet {
                            print_field(color, "elapsed", format_duration(elapsed));
                        }
                    }
                }
                None => {
                    return Err("common modulus attack failed or inputs were invalid".to_owned());
                }
            }
        }
        Commands::FranklinReiter {
            n,
            e,
            c1,
            c2,
            d,
            time_limit,
        } => {
            let _ = parse_duration(time_limit)?;
            let n = parse_biguint(&n)?;
            let e = parse_biguint(&e)?;
            let c1 = parse_biguint(&c1)?;
            let c2 = parse_biguint(&c2)?;
            let d = parse_biguint(&d)?;
            let start = Instant::now();
            match franklin_reiter(&n, &e, &c1, &c2, &d) {
                Some(message) => {
                    let elapsed = start.elapsed();
                    if json {
                        let decoded = decode(&message, Some(&n));
                        let mut result = JsonResult::success("franklin-reiter");
                        result.attack = Some("FranklinReiter".to_string());
                        result.plaintext = Some(message.to_string());
                        result.plaintext_hex = Some(decoded.hex);
                        result.plaintext_utf8 = decoded.utf8;
                        result.plaintext_ascii = decoded.ascii;
                        result.verified = Some(true);
                        result.elapsed_micros = Some(elapsed.as_micros());
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&result).map_err(|e| e.to_string())?
                        );
                    } else {
                        let decoded = decode(&message, Some(&n));
                        print_decoded(cli.quiet, color, &decoded);
                        if !cli.quiet {
                            print_field(color, "elapsed", format_duration(elapsed));
                        }
                    }
                }
                None => {
                    return Err("Franklin-Reiter attack failed or inputs were invalid".to_owned());
                }
            }
        }
        Commands::SharedFactor { moduli } => {
            let parsed: Vec<BigUint> = moduli
                .iter()
                .map(|m| parse_biguint(m))
                .collect::<Result<Vec<_>, _>>()?;
            let start = Instant::now();
            match phi::rsa::find_shared_factor_cli(&parsed) {
                Some((i, j, g, qi, qj)) => {
                    let elapsed = start.elapsed();
                    if json {
                        let mut result = JsonResult::success("shared-factor");
                        result.attack = Some("CommonFactorGcd".to_string());
                        result.p = Some(g.to_string());
                        result.q = Some(qi.to_string());
                        result.verified = Some(true);
                        result.elapsed_micros = Some(elapsed.as_micros());
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&result).map_err(|e| e.to_string())?
                        );
                    } else if cli.quiet {
                        println!("{g}");
                        println!("{qi}");
                        println!("{qj}");
                    } else {
                        print_field(color, "pair", format!("moduli {i} and {j}"));
                        print_field(color, "g", &g);
                        print_field(color, "n_i / g", &qi);
                        print_field(color, "n_j / g", &qj);
                        print_field(
                            color,
                            "verified",
                            verified_word(color, &g * &qi == parsed[i] && &g * &qj == parsed[j]),
                        );
                        print_field(color, "elapsed", format_duration(elapsed));
                    }
                }
                None => {
                    if json {
                        let result = JsonResult::error(
                            "shared-factor",
                            "no shared factor found among the provided moduli",
                        );
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&result).map_err(|e| e.to_string())?
                        );
                    } else if cli.quiet {
                        // Quiet mode with no result: print nothing on stdout.
                    } else {
                        println!(
                            "  {}",
                            styled_label(color, "no shared factor found among the provided moduli")
                        );
                    }
                }
            }
        }
        Commands::InspectKey {
            pem_file,
            time_limit,
        } => {
            let _ = parse_duration(time_limit)?;
            let contents = read_input_file(Path::new(&pem_file))?;
            if let Ok(key) = parse_rsa_public_key_pem(&contents) {
                if json {
                    let mut result = JsonResult::success("inspect-key");
                    result.explanation = phi::rsa::inspect_key_pem(&contents);
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&result).map_err(|e| e.to_string())?
                    );
                } else if cli.quiet {
                    println!("{}", key.modulus);
                    println!("{}", key.public_exponent);
                } else {
                    print_field(color, "type", "RSA Public Key");
                    print_field(color, "bits", key.modulus.bits());
                    print_field(color, "n", &key.modulus);
                    print_field(color, "e", &key.public_exponent);
                }
            } else if let Ok(key) = parse_rsa_private_key_pem(&contents) {
                if json {
                    let mut result = JsonResult::success("inspect-key");
                    result.explanation = phi::rsa::inspect_key_pem(&contents);
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&result).map_err(|e| e.to_string())?
                    );
                } else if cli.quiet {
                    println!("{}", key.modulus);
                    println!("{}", key.public_exponent);
                    println!("{}", key.private_exponent);
                } else {
                    print_field(color, "type", "RSA Private Key");
                    print_field(color, "bits", key.modulus.bits());
                    print_field(color, "n", &key.modulus);
                    print_field(color, "e", &key.public_exponent);
                    print_field(color, "d", &key.private_exponent);
                }
            } else {
                return Err("failed to parse key from PEM file".to_owned());
            }
        }
        Commands::Coppersmith {
            coeffs,
            modulus,
            bound,
            shift,
            time_limit,
        } => {
            let _ = parse_duration(time_limit)?;
            let n = BigInt::from_biguint(num_bigint::Sign::Plus, parse_biguint(&modulus)?);
            let x_bound = BigInt::from_biguint(num_bigint::Sign::Plus, parse_biguint(&bound)?);
            let f_coeffs: Result<Vec<BigInt>, String> =
                coeffs.iter().map(|c| parse_bigint(c)).collect();
            let f = f_coeffs?;
            let m = shift.unwrap_or(2);
            let start = Instant::now();
            match coppersmith_univariate(&f, &n, &x_bound, m) {
                Ok(result) => {
                    let elapsed = start.elapsed();
                    if json {
                        let mut json_result = JsonResult::success("coppersmith");
                        json_result.attack = Some("Coppersmith".to_string());
                        json_result.explanation = Some(format!(
                            "Found {} root(s) via univariate Coppersmith attack",
                            result.roots.len()
                        ));
                        json_result.roots =
                            Some(result.roots.iter().map(|r| r.to_string()).collect());
                        json_result.verified = Some(true);
                        json_result.elapsed_micros = Some(elapsed.as_micros());
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&json_result).map_err(|e| e.to_string())?
                        );
                    } else if cli.quiet {
                        for root in &result.roots {
                            println!("{root}");
                        }
                    } else {
                        print_field(color, "modulus", &n);
                        print_field(color, "bound", &x_bound);
                        print_field(color, "shift", m);
                        print_field(color, "dimension", result.dimension);
                        print_field(color, "roots", result.roots.len());
                        for root in &result.roots {
                            print_field(color, "root", root);
                        }
                        print_field(color, "verified", verified_word(color, true));
                        print_field(color, "elapsed", format_duration(elapsed));
                    }
                }
                Err(e) => {
                    if json {
                        let result = JsonResult::error("coppersmith", e.to_string());
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&result).map_err(|e| e.to_string())?
                        );
                    } else if cli.quiet {
                        // Quiet mode with no result: print nothing on stdout.
                    } else {
                        return Err(format!("Coppersmith attack failed: {e}"));
                    }
                }
            }
        }
        Commands::Roca {
            pem_file,
            time_limit,
        } => {
            let _ = parse_duration(time_limit)?;
            let contents = read_input_file(Path::new(&pem_file))?;
            let modulus = parse_rsa_public_key_pem(&contents)
                .map(|key| key.modulus)
                .or_else(|_| parse_rsa_private_key_pem(&contents).map(|key| key.modulus));
            match modulus {
                Ok(modulus) => {
                    let n_val = BigInt::from_biguint(num_bigint::Sign::Plus, modulus);
                    match roca_detect(&n_val) {
                        Ok(result) => {
                            if json {
                                let roca_json = serde_json::json!({
                                    "operation": "roca",
                                    "status": "success",
                                    "attack": "ROCA",
                                    "vulnerable": result.vulnerable,
                                    "matches_remainder": result.matches_remainder,
                                    "residue": result.residue.to_string(),
                                    "primorial": result.primorial.to_string(),
                                    "explanation": if result.vulnerable {
                                        "Modulus matches ROCA fingerprint (Infineon RSALib)"
                                    } else {
                                        "Modulus does not match ROCA fingerprint"
                                    },
                                    "verified": result.vulnerable
                                });
                                println!(
                                    "{}",
                                    serde_json::to_string_pretty(&roca_json)
                                        .map_err(|e| e.to_string())?
                                );
                            } else if cli.quiet {
                                println!("{}", result.vulnerable);
                            } else {
                                let status = if result.vulnerable {
                                    styled_warn(color, "matches ROCA fingerprint")
                                } else {
                                    styled_ok(color, "no match")
                                };
                                print_field(color, "vulnerable", status);
                                print_field(color, "residue", &result.residue);
                                print_field(color, "primorial", &result.primorial);
                            }
                        }
                        Err(e) => {
                            if json {
                                let result = JsonResult::error("roca", e.to_string());
                                println!(
                                    "{}",
                                    serde_json::to_string_pretty(&result)
                                        .map_err(|e| e.to_string())?
                                );
                            } else if cli.quiet {
                                // Quiet mode with no result: print nothing on stdout.
                            } else {
                                return Err(format!("ROCA detection failed: {e}"));
                            }
                        }
                    }
                }
                Err(_) => {
                    return Err("failed to parse key from PEM file".to_owned());
                }
            }
        }
        Commands::WilliamsP1 {
            n,
            time_limit,
            bound,
        } => {
            let n_val = parse_biguint(&n)?;
            let b = match bound {
                Some(b_str) => parse_biguint(b_str.as_str())?,
                None => BigUint::from(10_000u64),
            };
            let mut solver = Solver::new(SolverConfig {
                time_limit: parse_duration(time_limit)?,
                max_iterations,
                threads: cli.threads,
                enable_diagnostics: cli.diagnostics,
                enable_progress: cli.progress,
                enable_progress_json: cli.verbose,
                williams_p1_bound: b
                    .to_u64()
                    .ok_or("bound must fit in a 64-bit unsigned integer")?,
                attacks: vec![Attack::WilliamsPm1],
                ..SolverConfig::default()
            });
            let start = Instant::now();
            match solver.factor(&n_val) {
                Some((p, q)) => {
                    if json {
                        let mut result = JsonResult::success("williams-p1");
                        result.attack = Some("WilliamsPm1".to_string());
                        result.p = Some(p.to_string());
                        result.q = Some(q.to_string());
                        result.factors = Some(vec![p.to_string(), q.to_string()]);
                        result.verified = Some(true);
                        result.elapsed_micros = Some(start.elapsed().as_micros());
                        attach_diagnostics(&mut result, &solver);
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&result).map_err(|e| e.to_string())?
                        );
                    } else {
                        print_factors(cli.quiet, color, &n_val, &p, &q, start.elapsed());
                    }
                }
                None => {
                    if json {
                        let mut result = JsonResult::error(
                            "williams-p1",
                            "no factorization found within the configured budget",
                        );
                        attach_diagnostics(&mut result, &solver);
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&result).map_err(|e| e.to_string())?
                        );
                    } else if cli.quiet {
                        // Quiet mode with no result: print nothing on stdout.
                    } else {
                        println!("no factorization found within the configured budget");
                    }
                }
            }
        }
        Commands::Auto {
            n,
            e,
            c,
            file,
            time_limit,
            sequential,
            fr_offset,
        } => {
            let time_limit = parse_duration(time_limit)?;

            if file.is_some() && (n.is_some() || e.is_some() || c.is_some()) {
                return Err("use either --file or the direct --n/--e/--c arguments".to_owned());
            }

            let pairs: Vec<CipherPair> = if let Some(path) = file {
                let params = parse_parameter_file(Path::new(&path))?;
                build_cipher_pairs(&params)?
            } else {
                let e_provided = e.is_some();
                let c_provided = c.is_some();
                if e_provided != c_provided {
                    return Err("--e and --c must be provided together".to_owned());
                }
                let n_val = parse_biguint(n.as_deref().ok_or(
                    "auto requires --n <N> --e <E> --c <C>, a bare --n <N>, or --file <PATH> \
                         (file lines: n = ..., e = ..., c = ...)",
                )?)?;
                let e_val = match &e {
                    Some(e_str) => parse_biguint(e_str)?,
                    None => BigUint::from(0u8),
                };
                let c_val = match &c {
                    Some(c_str) => parse_biguint(c_str)?,
                    None => BigUint::from(0u8),
                };
                vec![CipherPair {
                    n: n_val,
                    e: e_val,
                    c: c_val,
                    e_provided,
                    c_provided,
                }]
            };

            let config = SolverConfig {
                time_limit,
                max_iterations,
                parallel: !sequential,
                threads: cli.threads,
                enable_diagnostics: cli.diagnostics,
                enable_progress: cli.progress,
                enable_progress_json: cli.verbose,
                franklin_reiter_offset: match fr_offset.as_deref() {
                    Some(value) => Some(parse_biguint(value)?),
                    None => None,
                },
                ..SolverConfig::default()
            };

            let problem = if pairs.len() == 1 {
                let pair = pairs
                    .into_iter()
                    .next()
                    .ok_or_else(|| "auto requires a cipher pair".to_owned())?;
                if !pair.e_provided || !pair.c_provided {
                    RsaProblem::FactorOnly { n: pair.n }
                } else {
                    RsaProblem::Single(pair)
                }
            } else {
                RsaProblem::Multi(pairs)
            };

            let mut solver = Solver::new(config);
            let start = Instant::now();
            match solver.solve(&problem) {
                Some(result) => {
                    if json {
                        let modulus = match &problem {
                            RsaProblem::Single(pair) => Some(&pair.n),
                            RsaProblem::Multi(pairs) => pairs.first().map(|p| &p.n),
                            RsaProblem::FactorOnly { .. } => None,
                        };
                        let mut json_result = JsonResult::success("auto");
                        json_result.attack = Some(result.attack.to_string());
                        json_result.vulnerability = Some(result.vulnerability.to_string());
                        json_result.explanation = Some(result.explanation.clone());
                        json_result.p = result.p.map(|p| p.to_string());
                        json_result.q = result.q.map(|q| q.to_string());
                        json_result.factors =
                            Some(result.factors.iter().map(|f| f.to_string()).collect());
                        json_result.d = result.d.map(|d| d.to_string());
                        json_result.plaintext = result.plaintext.as_ref().map(|p| p.to_string());
                        json_result.verified = Some(result.verified);
                        json_result.elapsed_micros = Some(start.elapsed().as_micros());

                        if solver.config().enable_diagnostics {
                            json_result.diagnostics = Some(solver.diagnostics().to_vec());
                        }

                        if let Some(plaintext) = &result.plaintext
                            && let Some(modulus) = modulus
                        {
                            let decoded = decode(plaintext, Some(modulus));
                            json_result.plaintext_hex = Some(decoded.hex.clone());
                            json_result.plaintext_utf8 = decoded.utf8.clone();
                            json_result.plaintext_ascii = decoded.ascii.clone();
                        }

                        println!(
                            "{}",
                            serde_json::to_string_pretty(&json_result).map_err(|e| e.to_string())?
                        );
                    } else if cli.quiet {
                        if let Some(p) = &result.p {
                            println!("{p}");
                        }
                        if let Some(q) = &result.q {
                            println!("{q}");
                        }
                        if let Some(plaintext) = &result.plaintext {
                            println!("{plaintext}");
                        }
                    } else {
                        print_separator(color);
                        print_field(color, "attack", result.attack);
                        print_field(color, "vulnerability", result.vulnerability);
                        print_field(color, "explanation", &result.explanation);
                        let has_params = result.p.is_some()
                            || result.q.is_some()
                            || result.factors.len() > 2
                            || result.d.is_some();
                        if has_params {
                            print_separator(color);
                            if let Some(p) = &result.p {
                                print_field(color, "p", p);
                            }
                            if let Some(q) = &result.q {
                                print_field(color, "q", q);
                            }
                            if result.factors.len() > 2 {
                                let factors_str: Vec<String> =
                                    result.factors.iter().map(|f| f.to_string()).collect();
                                print_field(color, "factors", factors_str.join(", "));
                            }
                            if let Some(d) = &result.d {
                                print_field(color, "d", d);
                            }
                        }
                        let mut has_plaintext = false;
                        if let Some(plaintext) = &result.plaintext {
                            print_separator(color);
                            let modulus = match &problem {
                                RsaProblem::Single(pair) => Some(&pair.n),
                                RsaProblem::Multi(pairs) => pairs.first().map(|p| &p.n),
                                RsaProblem::FactorOnly { .. } => None,
                            };
                            if let Some(modulus) = modulus {
                                let decoded = decode(plaintext, Some(modulus));
                                print_decoded_with_options(cli.quiet, color, &decoded, false);
                                has_plaintext = true;
                            } else {
                                print_field(color, "plaintext", plaintext);
                            }
                        }
                        print_separator(color);
                        let verified_text = if has_plaintext && result.verified {
                            format!("{} (re-encryption matches)", styled_ok(color, "yes"))
                        } else {
                            verified_word(color, result.verified)
                        };
                        print_field(color, "verified", verified_text);
                        print_field(color, "elapsed", format_duration(start.elapsed()));
                    }

                    if !result.verified {
                        return Err("solve produced unverified result".to_owned());
                    }
                }
                None => {
                    let message = solver
                        .failure_reason()
                        .map(|reason| reason.to_owned())
                        .unwrap_or_else(|| {
                            "no attack succeeded within the configured budget".to_owned()
                        });
                    if json {
                        let mut result = JsonResult::error("auto", message);
                        if solver.config().enable_diagnostics {
                            result.diagnostics = Some(solver.diagnostics().to_vec());
                        }
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&result).map_err(|e| e.to_string())?
                        );
                    } else if cli.quiet {
                        // Quiet mode with no result: print nothing on stdout.
                    } else {
                        return Err(message);
                    }
                }
            }
        }
    }
    Ok(())
}

fn main() {
    let mut cli = match Cli::try_parse() {
        Ok(cli) => cli,
        Err(e) => {
            let to_stderr = e.use_stderr();
            let tty = if to_stderr {
                std::io::stderr().is_terminal()
            } else {
                std::io::stdout().is_terminal()
            };
            let use_color = tty && std::env::var_os("NO_COLOR").is_none();
            let rendered = if use_color {
                e.render().ansi().to_string()
            } else {
                e.render().to_string()
            };
            if to_stderr {
                print_banner();
                // Style the error heading and each missing argument for legibility.
                for (i, line) in rendered.lines().enumerate() {
                    let trimmed = line.trim_start();
                    let pad = &line[..line.len() - trimmed.len()];
                    if i == 0 && trimmed.starts_with("error:") {
                        eprintln!(
                            "  {pad}{}",
                            if use_color {
                                format!("\x1b[1;31m{trimmed}\x1b[0m")
                            } else {
                                trimmed.to_owned()
                            }
                        );
                    } else if trimmed.starts_with('<') || trimmed.starts_with("--") {
                        eprintln!(
                            "  {pad}{}",
                            if use_color {
                                format!("\x1b[1;36m{trimmed}\x1b[0m")
                            } else {
                                trimmed.to_owned()
                            }
                        );
                    } else {
                        eprintln!("  {line}");
                    }
                }
                let subcommand = std::env::args_os()
                    .nth(1)
                    .map(|a| a.to_string_lossy().into_owned());
                let example = match subcommand.as_deref() {
                    Some("factor") => Some("phi factor <N>"),
                    Some("decrypt") => Some("phi decrypt <N> <E> <C>"),
                    Some("hastad") => Some(
                        "phi hastad <E> --ciphertext <C> --ciphertext <C> --ciphertext <C> \
                         --modulus <N> --modulus <N> --modulus <N>",
                    ),
                    Some("common-modulus") => Some("phi common-modulus <N> <E1> <C1> <E2> <C2>"),
                    Some("franklin-reiter") => Some("phi franklin-reiter <N> <E> <C1> <C2> <D>"),
                    Some("shared-factor") => Some("phi shared-factor --modulus <N> --modulus <N>"),
                    Some("inspect-key") => Some("phi inspect-key <PEM_FILE>"),
                    Some("coppersmith") => {
                        Some("phi coppersmith --coeff <C0> --coeff <C1> --modulus <N> --bound <X>")
                    }
                    Some("roca") => Some("phi roca <PEM_FILE>"),
                    Some("williams-p1") => Some("phi williams-p1 <N>"),
                    Some("auto") => Some("phi auto --n <N> --e <E> --c <C>"),
                    _ => None,
                };
                eprintln!();
                match example {
                    Some(example) => eprintln!(
                        "  {} try '{}'",
                        if use_color {
                            "\x1b[1;32mhint:\x1b[0m"
                        } else {
                            "hint:"
                        },
                        example
                    ),
                    None => eprintln!("  hint: try 'phi --help'"),
                }
            } else {
                eprintln!("{}", indent_block(&rendered));
            }
            std::process::exit(e.exit_code());
        }
    };
    let json = cli.json;
    if !cli.quiet && !json && !cli.no_banner {
        print_banner();
    }
    // --verbose turns on diagnostics and JSON attack events on stderr.
    if cli.verbose {
        cli.diagnostics = true;
    }
    if let Err(error) = run(cli, json) {
        let styled = if std::io::stderr().is_terminal() && std::env::var_os("NO_COLOR").is_none() {
            "\x1b[1;31merror:\x1b[0m".to_string()
        } else {
            "error:".to_owned()
        };
        eprintln!("  {styled} {error}");
        std::process::exit(2);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn threads_option_is_accepted_after_subcommand() {
        let cli = Cli::try_parse_from(["phi", "factor", "10403", "--threads", "2"])
            .expect("global thread option should parse after subcommand");
        assert_eq!(cli.threads, 2);
    }

    #[test]
    fn excessive_threads_value_is_rejected() {
        let cli = Cli::try_parse_from([
            "phi",
            "factor",
            "10403",
            "--threads",
            &format!("{}", MAX_CLI_THREADS + 1),
        ])
        .expect("should parse");
        let result = run(cli, false);
        assert!(result.is_err());
        assert!(result.unwrap_err().contains("threads"));
    }

    #[test]
    fn run_factor_with_explicit_threads_succeeds() {
        for threads in ["0", "1", "2"] {
            let cli = Cli::try_parse_from(["phi", "factor", "10403", "--threads", threads])
                .expect("should parse");
            assert!(run(cli, true).is_ok(), "threads={threads} should succeed");
        }
    }

    #[test]
    fn parses_decimal_integers() {
        assert_eq!(parse_biguint("12345"), Ok(BigUint::from(12345u64)));
    }

    #[test]
    fn parses_hexadecimal_integers() {
        assert_eq!(parse_biguint("0xFF"), Ok(BigUint::from(255u64)));
        assert_eq!(parse_biguint("0x10"), Ok(BigUint::from(16u64)));
    }

    #[test]
    fn rejects_invalid_decimal_integers() {
        assert!(parse_biguint("-1").is_err());
        assert!(parse_biguint("not-a-number").is_err());
    }

    #[test]
    fn validates_time_limits() {
        assert_eq!(parse_duration(Some(0.0)), Ok(Some(Duration::ZERO)));
        assert!(parse_duration(Some(f64::NAN)).is_err());
        assert!(parse_duration(Some(f64::INFINITY)).is_err());
        assert!(parse_duration(Some(-1.0)).is_err());
    }

    #[test]
    fn max_iterations_flag_parses_and_rejects_zero() {
        let cli = Cli::try_parse_from(["phi", "factor", "10403", "--max-iterations", "5000000"])
            .expect("should parse");
        assert_eq!(cli.max_iterations, Some(5_000_000));

        let zero = Cli::try_parse_from(["phi", "factor", "10403", "--max-iterations", "0"])
            .expect("should parse");
        assert!(run(zero, false).is_err());

        // Default when the flag is absent.
        let plain = Cli::try_parse_from(["phi", "factor", "10403"]).expect("should parse");
        assert_eq!(plain.max_iterations, None);
    }

    #[test]
    fn max_iterations_can_be_raised_for_fermat() {
        // Two 32-bit primes: Fermat needs 1,100,001 iterations, so the default
        // budget of 1,000,000 is not enough but 1,200,000 is.
        let n = BigUint::from(19_291_183_403_521_065_863u128);
        let cfg_default = SolverConfig {
            attacks: vec![Attack::Fermat],
            ..SolverConfig::default()
        };
        let mut solver = Solver::new(cfg_default);
        assert!(
            solver.factor(&n).is_none(),
            "default budget should not factor"
        );

        let cfg_raised = SolverConfig {
            attacks: vec![Attack::Fermat],
            max_iterations: 1_200_000,
            ..SolverConfig::default()
        };
        let mut solver = Solver::new(cfg_raised);
        let (f1, f2) = solver.factor(&n).expect("raised budget should factor");
        assert_eq!(&f1 * &f2, n);
    }

    #[test]
    fn banner_has_expected_shape() {
        assert_eq!(BANNER.lines().count(), 7);
        assert!(BANNER.starts_with("░▒▓"), "{BANNER}");
        // Gradient runs from the first stop to the last, through the middle.
        assert_eq!(banner_line_color(0, 7), BANNER_GRADIENT[0]);
        assert_eq!(banner_line_color(3, 7), BANNER_GRADIENT[1]);
        assert_eq!(banner_line_color(6, 7), BANNER_GRADIENT[2]);
    }

    #[test]
    fn styling_helpers_wrap_only_when_enabled() {
        assert_eq!(styled_label(false, "n"), "n");
        assert_eq!(styled_label(true, "n"), "\x1b[2mn\x1b[0m");
        assert_eq!(styled_ok(true, "yes"), "\x1b[32myes\x1b[0m");
        assert_eq!(styled_warn(true, "no"), "\x1b[33mno\x1b[0m");
        assert_eq!(verified_word(false, true), "yes");
        assert_eq!(verified_word(false, false), "no");
        // Quiet and JSON output never get color.
        assert!(!color_enabled(true, false));
        assert!(!color_enabled(false, true));
    }

    #[test]
    fn time_limit_help_states_checked_between_attacks() {
        let err = Cli::try_parse_from(["phi", "factor", "--help"])
            .expect_err("--help should be reported as an error by try_parse_from");
        assert!(
            err.to_string().contains("only checked between attacks"),
            "help text missing time-limit semantics: {err}"
        );
    }

    #[test]
    fn parses_parameter_file_basic() {
        let contents = "n = 10403\ne = 7\nc = 295\n";
        let path = write_temp_file("test_basic.param", contents);
        let params = parse_parameter_file(Path::new(&path)).expect("should parse");
        assert_eq!(params.n.len(), 1);
        assert_eq!(params.n[0].0, "n");
        assert_eq!(params.n[0].1, BigUint::from(10403u64));
        assert_eq!(params.e[0].1, BigUint::from(7u64));
        assert_eq!(params.c[0].1, BigUint::from(295u64));
        std::fs::remove_file(&path).ok();
    }

    #[test]
    fn parses_parameter_file_with_comments_and_quotes() {
        let contents = "# RSA challenge\nn = \"10403\"\ne = \"7\"\nc = \"295\"\n";
        let path = write_temp_file("test_quoted.param", contents);
        let params = parse_parameter_file(Path::new(&path)).expect("should parse");
        assert_eq!(params.n[0].1, BigUint::from(10403u64));
        assert_eq!(params.e[0].1, BigUint::from(7u64));
        assert_eq!(params.c[0].1, BigUint::from(295u64));
        std::fs::remove_file(&path).ok();
    }

    #[test]
    fn parses_indexed_multi_key_entries() {
        let contents = "n1 = 10403\ne1 = 3\nc1 = 100\nn2 = 11663\ne2 = 3\nc2 = 200\n";
        let path = write_temp_file("test_indexed.param", contents);
        let params = parse_parameter_file(Path::new(&path)).expect("should parse");
        assert_eq!(params.n.len(), 2);
        assert_eq!(params.e.len(), 2);
        assert_eq!(params.c.len(), 2);
        std::fs::remove_file(&path).ok();
    }

    #[test]
    fn parses_hex_in_parameter_file() {
        let contents = "n = 0x28A3\ne = 7\n";
        let path = write_temp_file("test_hex.param", contents);
        let params = parse_parameter_file(Path::new(&path)).expect("should parse");
        assert_eq!(params.n[0].1, BigUint::from(10403u64));
        std::fs::remove_file(&path).ok();
    }

    #[test]
    fn rejects_duplicate_parameter_keys() {
        let contents = "n = 10403\nn = 11663\n";
        let path = write_temp_file("test_duplicate.param", contents);
        assert!(parse_parameter_file(Path::new(&path)).is_err());
        std::fs::remove_file(&path).ok();
    }

    #[test]
    fn rejects_partial_bare_cipher_pair() {
        let contents = "n = 10403\ne = 7\n";
        let path = write_temp_file("test_partial_bare.param", contents);
        let params = parse_parameter_file(Path::new(&path)).unwrap();
        assert!(build_cipher_pairs(&params).is_err());
        std::fs::remove_file(&path).ok();
    }

    #[test]
    fn rejects_single_quote_character_value_without_panic() {
        // Regression: a lone quote character panicked on slicing [1..0].
        for contents in ["n = 10403\ne = \"\n", "n = 10403\ne = '\n"] {
            let path = write_temp_file("test_single_quote.param", contents);
            let result = parse_parameter_file(Path::new(&path));
            assert!(result.is_err(), "expected error for {contents:?}");
            std::fs::remove_file(&path).ok();
        }
    }

    #[test]
    fn rejects_unknown_key_in_parameter_file() {
        let contents = "n = 10403\nfoo = bar\n";
        let path = write_temp_file("test_bad.param", contents);
        assert!(parse_parameter_file(Path::new(&path)).is_err());
        std::fs::remove_file(&path).ok();
    }

    #[test]
    fn rejects_missing_e_for_indexed_n() {
        let contents = "n1 = 10403\nn2 = 11663\ne1 = 3\n";
        let path = write_temp_file("test_missing.param", contents);
        let params = parse_parameter_file(Path::new(&path)).expect("should parse");
        assert!(build_cipher_pairs(&params).is_err());
        std::fs::remove_file(&path).ok();
    }

    #[test]
    fn builds_cipher_pairs_from_params() {
        let contents = "n = 10403\ne = 7\nc = 295\n";
        let path = write_temp_file("test_pairs.param", contents);
        let params = parse_parameter_file(Path::new(&path)).expect("should parse");
        let pairs = build_cipher_pairs(&params).expect("should build pairs");
        assert_eq!(pairs.len(), 1);
        assert_eq!(pairs[0].n, BigUint::from(10403u64));
        assert_eq!(pairs[0].e, BigUint::from(7u64));
        assert_eq!(pairs[0].c, BigUint::from(295u64));
        std::fs::remove_file(&path).ok();
    }

    #[test]
    fn parses_hastad_repeated_arguments() {
        let cli = Cli::try_parse_from([
            "phi",
            "hastad",
            "3",
            "--ciphertext",
            "10",
            "--ciphertext",
            "20",
            "--ciphertext",
            "30",
            "--modulus",
            "101",
            "--modulus",
            "103",
            "--modulus",
            "107",
        ])
        .expect("arguments should parse");
        match cli.command {
            Commands::Hastad {
                e,
                ciphertexts,
                moduli,
            } => {
                assert_eq!(e, 3);
                assert_eq!(ciphertexts, ["10", "20", "30"]);
                assert_eq!(moduli, ["101", "103", "107"]);
            }
            _ => panic!("unexpected command"),
        }
    }

    fn write_temp_file(name: &str, contents: &str) -> std::path::PathBuf {
        let path = std::env::temp_dir().join(name);
        std::fs::write(&path, contents).expect("should write temp file");
        path
    }

    #[test]
    fn auto_config_sequential_flag() {
        let mut par = Solver::new(SolverConfig {
            parallel: true,
            ..SolverConfig::default()
        });
        let mut seq = Solver::new(SolverConfig {
            parallel: false,
            ..SolverConfig::default()
        });
        let n = BigUint::from(1009u64) * BigUint::from(1013u64);
        let (pp, pq) = par
            .factor_with_cancel(&n, &std::sync::atomic::AtomicBool::new(false))
            .expect("parallel should factor");
        let (sp, sq) = seq.factor(&n).expect("sequential should factor");
        assert_eq!(&pp * &pq, n);
        assert_eq!(&sp * &sq, n);
        assert!((pp == sp && pq == sq) || (pp == sq && pq == sp));
    }

    #[test]
    fn json_result_success_serializes() {
        let result = JsonResult::success("factor");
        assert_eq!(result.status, "success");
        assert_eq!(result.operation, "factor");
        assert!(result.error.is_none());
        assert!(result.verified.is_none());
    }

    #[test]
    fn json_result_error_serializes() {
        let result = JsonResult::error("decrypt", "decryption failed");
        assert_eq!(result.status, "error");
        assert_eq!(result.operation, "decrypt");
        assert_eq!(result.error, Some("decryption failed".to_string()));
    }

    #[test]
    fn json_result_large_integer_serializes_as_decimal_string() {
        let mut result = JsonResult::success("factor");
        let big = BigUint::from(1_000_003u64) * BigUint::from(1_000_033u64);
        result.p = Some(big.to_string());
        let json = serde_json::to_string(&result).expect("should serialize");
        let parsed: serde_json::Value = serde_json::from_str(&json).expect("should parse");
        assert_eq!(parsed["status"], "success");
        assert_eq!(parsed["p"], big.to_string());
    }

    #[test]
    fn json_result_includes_attack_info() {
        let mut result = JsonResult::success("auto");
        result.attack = Some("Wiener".to_string());
        result.vulnerability = Some("Small private exponent".to_string());
        result.verified = Some(true);
        let json = serde_json::to_string(&result).expect("should serialize");
        let parsed: serde_json::Value = serde_json::from_str(&json).expect("should parse");
        assert_eq!(parsed["attack"], "Wiener");
        assert_eq!(parsed["vulnerability"], "Small private exponent");
        assert_eq!(parsed["verified"], true);
    }

    #[test]
    fn run_factor_json_mode() {
        let cli = Cli::try_parse_from(["phi", "factor", "10403", "--json"]).expect("should parse");
        assert!(cli.json);
        let result = run(cli, true);
        assert!(result.is_ok());
    }

    #[test]
    fn run_factor_json_mode_no_factor() {
        let cli =
            Cli::try_parse_from(["phi", "factor", "1000003", "--json"]).expect("should parse");
        assert!(cli.json);
        let result = run(cli, true);
        assert!(result.is_err(), "expected Err, got {result:?}");
    }

    #[test]
    fn failed_factor_returns_error() {
        // 1000003 is prime, so no factorization exists; run() must return Err
        // so main() exits nonzero instead of reporting failure with exit code 0.
        let cli = Cli::try_parse_from(["phi", "factor", "1000003"]).expect("should parse");
        let result = run(cli, false);
        assert!(result.is_err(), "expected Err, got {result:?}");
    }

    fn collect_entries(solver: &mut Solver, n: &BigUint) -> Vec<(BigUint, bool)> {
        let start = Instant::now();
        let cancel = AtomicBool::new(false);
        let mut entries = Vec::new();
        collect_factor_entries(solver, n, &start, &cancel, &mut entries);
        entries.sort_by(|a, b| a.value.cmp(&b.value));
        entries
            .into_iter()
            .map(|e| (e.value, e.composite))
            .collect()
    }

    #[test]
    fn factor_entries_cover_semiprime_and_multiprime() {
        let mut solver = Solver::new(SolverConfig::default());
        let n = BigUint::from(10403u32);
        let entries = collect_entries(&mut solver, &n);
        assert_eq!(
            entries,
            vec![
                (BigUint::from(101u32), false),
                (BigUint::from(103u32), false)
            ]
        );

        let mut solver = Solver::new(SolverConfig::default());
        let primes = [2658625969u64, 2767054501, 2922295637];
        let n = primes
            .iter()
            .map(|p| BigUint::from(*p))
            .product::<BigUint>();
        let entries = collect_entries(&mut solver, &n);
        let expected: Vec<(BigUint, bool)> =
            primes.iter().map(|p| (BigUint::from(*p), false)).collect();
        assert_eq!(entries, expected);
        let product = entries
            .iter()
            .fold(BigUint::from(1u8), |acc, (v, _)| acc * v);
        assert_eq!(product, n);
    }

    #[test]
    fn factor_entries_label_unsplittable_cofactor_composite() {
        // Only small trial division is configured: 101 splits off, but
        // 10007*10009 cannot be split within the bound.
        let mut solver = Solver::new(SolverConfig {
            parallel: false,
            attacks: vec![Attack::TrialDivision],
            trial_division_bound: 200,
            ..SolverConfig::default()
        });
        let n = BigUint::from(101u64) * BigUint::from(10007u64) * BigUint::from(10009u64);
        let entries = collect_entries(&mut solver, &n);
        assert_eq!(
            entries,
            vec![
                (BigUint::from(101u64), false),
                (BigUint::from(100160063u64), true),
            ]
        );
        let product = entries
            .iter()
            .fold(BigUint::from(1u8), |acc, (v, _)| acc * v);
        assert_eq!(product, n);
    }

    #[test]
    fn run_decrypt_json_mode() {
        let cli = Cli::try_parse_from(["phi", "decrypt", "10403", "7", "295", "--json"])
            .expect("should parse");
        assert!(cli.json);
        let result = run(cli, true);
        assert!(result.is_ok());
    }

    #[test]
    fn failed_decrypt_returns_error() {
        // c >= n is rejected by RSA::decrypt; run() must return Err so main() exits nonzero.
        let cli =
            Cli::try_parse_from(["phi", "decrypt", "10403", "7", "10403"]).expect("should parse");
        let result = run(cli, false);
        assert!(result.is_err(), "expected Err, got {result:?}");
    }

    #[test]
    fn decrypt_non_invertible_exponent_error_names_the_reason() {
        // n = 10403, phi(n) = 10200, gcd(10, 10200) = 10 != 1; c = 42^10 mod n = 9660.
        let cli =
            Cli::try_parse_from(["phi", "decrypt", "10403", "10", "9660"]).expect("should parse");
        let result = run(cli, false);
        let err = result.expect_err("decryption should fail");
        assert!(err.contains("no inverse"), "unexpected error: {err}");
    }

    #[test]
    fn run_auto_json_mode() {
        let cli = Cli::try_parse_from([
            "phi", "auto", "--n", "10403", "--e", "7", "--c", "295", "--json",
        ])
        .expect("should parse");
        assert!(cli.json);
        let result = run(cli, true);
        assert!(result.is_ok());
    }

    #[test]
    fn run_auto_json_mode_with_fr_offset() {
        let cli = Cli::try_parse_from([
            "phi",
            "auto",
            "--n",
            "10403",
            "--e",
            "3",
            "--c",
            "100",
            "--json",
            "--fr-offset",
            "7",
        ])
        .expect("should parse");
        assert!(cli.json);
        let result = run(cli, true);
        // With fr-offset but only one pair, Franklin-Reiter not applicable; command should not crash.
        assert!(result.is_ok());
    }

    #[test]
    fn run_auto_json_mode_invalid_input() {
        let cli =
            Cli::try_parse_from(["phi", "factor", "not-a-number", "--json"]).expect("should parse");
        assert!(cli.json);
        let result = run(cli, true);
        assert!(result.is_err());
    }

    #[test]
    fn json_output_is_valid_json_document() {
        let mut result = JsonResult::success("factor");
        result.p = Some(BigUint::from(101u32).to_string());
        result.q = Some(BigUint::from(103u32).to_string());
        result.verified = Some(true);
        let json = serde_json::to_string(&result).expect("should serialize");
        // Must be parseable as a single JSON document
        let _: serde_json::Value = serde_json::from_str(&json).expect("should be valid JSON");
        // Must not contain trailing text
        assert!(json.trim_start().starts_with('{'));
        assert!(json.trim_end().ends_with('}'));
    }

    #[test]
    fn json_status_success_and_error() {
        let success = JsonResult::success("test");
        assert_eq!(success.status, "success");
        let error = JsonResult::error("test", "something went wrong");
        assert_eq!(error.status, "error");
        assert_eq!(error.error, Some("something went wrong".to_string()));
    }

    #[test]
    fn run_coppersmith_json_mode() {
        let cli = Cli::try_parse_from([
            "phi",
            "coppersmith",
            "--coeff=-7",
            "--coeff=1",
            "--modulus=101",
            "--bound=100",
            "--json",
        ])
        .expect("should parse");
        assert!(cli.json);
        let result = run(cli, true);
        assert!(result.is_ok());
    }

    #[test]
    fn run_coppersmith_invalid_coeffs() {
        let cli = Cli::try_parse_from([
            "phi",
            "coppersmith",
            "--coeff=2",
            "--coeff=2",
            "--modulus=101",
            "--bound=100",
            "--json",
        ])
        .expect("should parse");
        assert!(cli.json);
        // In JSON mode, errors are reported in JSON output, not as process errors
        let result = run(cli, true);
        assert!(result.is_ok());
    }

    #[test]
    fn run_roca_valid_public_key_succeeds() {
        // Regression: roca split key text on '=' which never matched, so valid keys always failed.
        let pem = "-----BEGIN RSA PUBLIC KEY-----\nMAcCAgyhAgER\n-----END RSA PUBLIC KEY-----\n";
        let path = write_temp_file("test_roca_valid.pem", pem);
        let cli = Cli::try_parse_from(["phi", "roca", path.to_str().unwrap(), "--json"])
            .expect("should parse");
        let result = run(cli, true);
        std::fs::remove_file(&path).ok();
        assert!(result.is_ok());
    }

    #[test]
    fn rejects_integer_beyond_digit_limit() {
        let too_long = "1".repeat(MAX_DECIMAL_DIGITS + 1);
        assert!(parse_biguint(&too_long).is_err());
        let at_limit = "9".repeat(MAX_DECIMAL_DIGITS);
        assert!(parse_biguint(&at_limit).is_ok());
        let too_long_hex = format!("0x{}", "f".repeat(MAX_HEX_DIGITS + 1));
        assert!(parse_biguint(&too_long_hex).is_err());
    }

    #[test]
    fn parameter_file_lone_quote_does_not_panic() {
        // Regression: a line like `n="` must return an error, not panic on string slicing.
        for contents in ["n = \"\n", "n = '\n", "n = \"\n", "n = ''\n"] {
            let path = write_temp_file("test_lone_quote.param", contents);
            let result = parse_parameter_file(Path::new(&path));
            assert!(result.is_err(), "expected error for {contents:?}");
            std::fs::remove_file(&path).ok();
        }
    }

    #[test]
    fn run_roca_invalid_key() {
        let cli = Cli::try_parse_from(["phi", "roca", "/nonexistent/key.pem", "--json"])
            .expect("should parse");
        assert!(cli.json);
        let result = run(cli, true);
        assert!(result.is_err());
    }

    #[test]
    fn parses_bigint_decimal() {
        assert_eq!(parse_bigint("12345"), Ok(BigInt::from(12345i64)));
        assert_eq!(parse_bigint("-12345"), Ok(BigInt::from(-12345i64)));
    }

    #[test]
    fn parses_bigint_hex() {
        assert_eq!(parse_bigint("0xFF"), Ok(BigInt::from(255i64)));
        assert_eq!(parse_bigint("0x10"), Ok(BigInt::from(16i64)));
        assert_eq!(parse_bigint("-0xFF"), Ok(BigInt::from(-255i64)));
        assert_eq!(parse_bigint("0XFF"), Ok(BigInt::from(255i64)));
    }

    #[test]
    fn rejects_invalid_bigint() {
        assert!(parse_bigint("not-a-number").is_err());
        assert!(parse_bigint("0xGG").is_err());
    }

    #[test]
    fn quiet_flag_is_parsed() {
        let cli = Cli::try_parse_from(["phi", "factor", "10403", "--quiet"]).expect("should parse");
        assert!(cli.quiet);
        assert!(!cli.verbose);
    }

    #[test]
    fn verbose_flag_is_parsed() {
        let cli =
            Cli::try_parse_from(["phi", "factor", "10403", "--verbose"]).expect("should parse");
        assert!(cli.verbose);
        assert!(!cli.quiet);
    }

    #[test]
    fn short_quiet_flag_is_parsed() {
        let cli = Cli::try_parse_from(["phi", "factor", "10403", "-q"]).expect("should parse");
        assert!(cli.quiet);
    }

    #[test]
    fn short_verbose_flag_is_parsed() {
        let cli = Cli::try_parse_from(["phi", "factor", "10403", "-v"]).expect("should parse");
        assert!(cli.verbose);
    }

    #[test]
    fn common_modulus_accepts_time_limit() {
        let cli = Cli::try_parse_from([
            "phi",
            "common-modulus",
            "10403",
            "7",
            "295",
            "11",
            "83",
            "--time-limit",
            "5.0",
        ])
        .expect("should parse");
        match cli.command {
            Commands::CommonModulus { time_limit, .. } => {
                assert_eq!(time_limit, Some(5.0));
            }
            _ => panic!("unexpected command"),
        }
    }

    #[test]
    fn franklin_reiter_accepts_time_limit() {
        let cli = Cli::try_parse_from([
            "phi",
            "franklin-reiter",
            "10403",
            "3",
            "295",
            "100",
            "7",
            "--time-limit",
            "10.0",
        ])
        .expect("should parse");
        match cli.command {
            Commands::FranklinReiter { time_limit, .. } => {
                assert_eq!(time_limit, Some(10.0));
            }
            _ => panic!("unexpected command"),
        }
    }

    #[test]
    fn coppersmith_accepts_time_limit() {
        let cli = Cli::try_parse_from([
            "phi",
            "coppersmith",
            "--coeff=-7",
            "--coeff=1",
            "--modulus=101",
            "--bound=100",
            "--time-limit",
            "3.0",
        ])
        .expect("should parse");
        match cli.command {
            Commands::Coppersmith { time_limit, .. } => {
                assert_eq!(time_limit, Some(3.0));
            }
            _ => panic!("unexpected command"),
        }
    }

    #[test]
    fn roca_accepts_time_limit() {
        let pem = "-----BEGIN RSA PUBLIC KEY-----\nMAcCAgyhAgER\n-----END RSA PUBLIC KEY-----\n";
        let path = write_temp_file("test_roca_timelimit.pem", pem);
        let cli =
            Cli::try_parse_from(["phi", "roca", path.to_str().unwrap(), "--time-limit", "2.0"])
                .expect("should parse");
        std::fs::remove_file(&path).ok();
        match cli.command {
            Commands::Roca { time_limit, .. } => {
                assert_eq!(time_limit, Some(2.0));
            }
            _ => panic!("unexpected command"),
        }
    }

    #[test]
    fn inspect_key_accepts_time_limit() {
        let pem = "-----BEGIN RSA PUBLIC KEY-----\nMAcCAgyhAgER\n-----END RSA PUBLIC KEY-----\n";
        let path = write_temp_file("test_inspect_timelimit.pem", pem);
        let cli = Cli::try_parse_from([
            "phi",
            "inspect-key",
            path.to_str().unwrap(),
            "--time-limit",
            "1.0",
        ])
        .expect("should parse");
        std::fs::remove_file(&path).ok();
        match cli.command {
            Commands::InspectKey { time_limit, .. } => {
                assert_eq!(time_limit, Some(1.0));
            }
            _ => panic!("unexpected command"),
        }
    }
}
