# phi

`phi` is a Rust CLI and library for breaking weak RSA instances. It factors
moduli, recovers plaintexts, inspects PEM keys, detects ROCA keys, and decodes
plaintext bytes. Built mainly for CTF challenges, coursework, and testing bad
RSA parameter choices.

It will not break properly generated 2048-bit RSA. Every attack here targets a
specific flaw (close primes, smooth `p-1` or `p+1`, small `d`, reused primes,
unpadded broadcast, predictable keygen, etc.). If none apply, it runs until its
budget runs out.

## Build

Requires Rust 1.88+ (edition 2024). No system libraries.

```sh
cargo build --release
```

Binary lands at `target/release/phi`.

Run the checks locally:

```sh
cargo test --all-targets
cargo clippy --all-targets --all-features -- -D warnings
cargo fmt --all -- --check
```

One 1024-bit Coppersmith test is marked `#[ignore]` because it is slow in debug
mode. Run it in release mode with:

```sh
cargo test --release --all-targets -- stereotyped_1024bit_cases --ignored
```

CI builds and tests on Linux, macOS, and Windows, and uploads release binaries
as artifacts (`phi-ubuntu-latest`, `phi-macos-15`, `phi-windows-latest`).

## Quick start

Factor a modulus:

```sh
phi factor 10403
phi factor 10403 --quiet     # just the factors, one per line
phi factor 10403 --json      # JSON on stdout
```

Decrypt a single ciphertext:

```sh
phi decrypt 10403 7 295
```

Let `auto` pick applicable attacks from arguments or a parameter file:

```sh
phi auto --n 10403 --e 7 --c 295
phi auto --n 2799779
phi auto --file challenge.txt
```

All integers accept decimal or `0x`-prefixed hex. `phi --help` and
`phi help <command>` show usage and a symbol glossary (`n`, `p`, `q`, `e`, `d`,
`c`).

## Parameter files

`phi auto --file` takes simple `key = value` lines. Blank lines and `#`
comments are ignored; values may be quoted. Duplicate keys are rejected with
the line number.

Single key:

```text
# challenge.txt
n = 55285899002998417942182379359526775713332890810910323503136387758360159751896444456153995813035061546080528335027981927683592575857455693162156733850288007884113655565440657254501508781824225379423192204408100631282105467496179447368719073186400012507908184758536692774729291315160589771559518114248176566697
e = 65537
c = 5812818676005969073884181893781603722659326811540731727267785476361366466153889726195183574103820603231417551468838551150051564785125352616925198412871910787984078085445042023669051991002120825825293890725166594296136819619173060348357831649942379043862311434766768901378274560725175775552905479302596611737
```

Multiple keys use indexed names (`n1`, `e1`, `c1`, `n2`, `e2`, `c2`, ...). A
bare `n` with no `e`/`c` runs in factor-only mode; giving only one of `e` or
`c` is an error.

## Worked challenge: PHI IS COOL

```text
# PHI IS COOL
================

Someone claims their RSA encryption is unbreakable.

They even named their encryption system after mathematical elegance.

But perhaps they forgot one important detail: the primes.

Can you recover the hidden message?

n = 9798264037322163018805832767414265535467470970403941357787866673908014037849945228470138013340007871478022000349650103286241671539658636342501292570254097

e = 65537

c = 2087891662841109436014251333803185729637619384307077600143896828641340300186096879702569431522925382811962070597686573019911510759077726355944470253386000

Flag format: PHI{...}
```

Save the three numbers as `challenge.txt`:

```text
n = 9798264037322163018805832767414265535467470970403941357787866673908014037849945228470138013340007871478022000349650103286241671539658636342501292570254097
e = 65537
c = 2087891662841109436014251333803185729637619384307077600143896828641340300186096879702569431522925382811962070597686573019911510759077726355944470253386000
```

Run `phi auto --file challenge.txt`:

```text
  attack          Fermat
  p               98986181042214993712221946785134215005642029958299061481598533151899562869123
  q               98986181042214993712221946785134215011329154198305175547480733185521528402139
  d               4998629168619698771239974560106940414007651012778817696206410643994087940269900205391102179010486813828197189450249693130614952472589783042929381555889225
  integer         106713575432361115785205446069544053885
  hex             5048497b7068315f31735f6330306c7d
  utf8            PHI{ph1_1s_c00l}
  verified        yes (re-encryption matches)
  elapsed         5.67ms
```

The flag is `PHI{ph1_1s_c00l}`.

Why it breaks: `p` and `q` are both about 10^76 and differ by roughly 10^22.
Fermat's method starts at `a = ceil(sqrt(n))` and looks for `a^2 - n = b^2`,
which happens after only a few steps when `|p - q|` is small relative to `n`.
From there `p = a - b`, `q = a + b`, `d = e^-1 mod phi(n)`, and `m = c^d mod n`.

The same instance can be fed directly as positional arguments:

```sh
phi decrypt <n> 65537 <c>
```

## Commands

| Command | Usage |
| --- | --- |
| `auto` | `phi auto --n <N> [--e <E> --c <C>]` or `--file <PATH>` (`--sequential`, `--fr-offset <D>`) |
| `factor` | `phi factor <N>` (prints `composite:<val>` for any unsplit cofactor) |
| `decrypt` | `phi decrypt <N> <E> <C>` |
| `hastad` | `phi hastad <E> --ciphertext <C> --modulus <N> ...` |
| `common-modulus` | `phi common-modulus <N> <E1> <C1> <E2> <C2>` |
| `franklin-reiter` | `phi franklin-reiter <N> <E> <C1> <C2> <D>` (`e = 3`, known offset `d`) |
| `shared-factor` | `phi shared-factor --modulus <N> --modulus <N> ...` |
| `coppersmith` | `phi coppersmith --coeff <C0> --coeff <C1> ... --modulus <N> --bound <X> [--shift <M>]` |
| `inspect-key` | `phi inspect-key <PEM_FILE>` |
| `roca` | `phi roca <PEM_FILE>` |
| `williams-p1` | `phi williams-p1 <N> [--bound <B>]` |

`auto` tries low-exponent roots, Wiener, and configured factoring attacks for a
single key. With multiple pairs it also tries batch GCD shared factors, common
modulus, Håstad broadcast, and Franklin-Reiter.

### Global flags

| Flag | Description |
| --- | --- |
| `-q`, `--quiet` | Output result values only, one per line |
| `-j`, `--json` | Pretty-printed JSON on stdout |
| `-v`, `--verbose` | Emit per-attack JSON events to stderr and record diagnostics |
| `--no-banner` | Suppress the startup banner |
| `--diagnostics` | Record per-attack diagnostics (included in JSON output) |
| `--progress` | Print a human-readable attack trace (arrows, timings) to stderr |
| `-T`, `--threads <N>` | Worker threads for parallel factoring (`0` uses Rayon's default pool) |
| `-t`, `--time-limit <S>` | Cooperative deadline in seconds |
| `--max-iterations <N>` | Iteration budget for Fermat and Pollard-Brent (default `1000000`) |

Results, quiet values, and JSON always go to stdout. Human output shows aligned
fields with modulus bit length (for `factor` and `inspect-key`), verification
status, and elapsed time. The banner only prints to stderr on interactive
terminals and is skipped for `--quiet`, `--json`, `--no-banner`, and piped
stderr. Color respects `NO_COLOR`.

Failures exit with code `2` and print a short error on stderr. Bad arguments
include a usage hint.

## Attacks

### Factoring

- Trial division (handles even `n` immediately)
- Perfect square and perfect power detection (exact integer roots, prime exponents)
- Pollard-Brent rho with batched GCD, restarts, and optional deterministic mode
- Pollard `p-1` Stage 1 and Stage 2 (precomputed prime-gap power table)
- Fermat factorization
- ECM Stage 1 and batched Stage 2 (odd-only sieve, capped at 50,000,000)
- Williams `p+1` Stage 1 applied incrementally per prime power (bases `3..=100`)

Stage 2 for `p-1` and ECM uses single-large-prime pairing, not FFT/BSGS.

### RSA & lattice attacks

- Low-exponent exact root when `m^e < n` (`2 <= e <= 17`)
- Wiener continued-fraction attack for small `d`
- Håstad broadcast (CRT + exact `e`-th root, re-encrypted to verify)
- Common modulus (extended GCD on coprime `e1`, `e2`)
- Franklin-Reiter for `e = 3` (polynomial GCD over `Z/nZ`)
- Batch GCD shared-factor detection (product/remainder tree)
- ROCA fingerprint check against the full cycle of `65537` mod `primorial(37)`
  (order 27720, cached in memory). Detection only; it does not factor `n`.
- Univariate Coppersmith small roots over `x^j * f(x)^i * N^(m-1-i)` scaled by
  `X^k`, reduced with exact rational LLL (`delta = 3/4`). Returned roots are
  checked against `f(x) == 0 (mod N)`.

Not implemented: Boneh-Durfee, bivariate Coppersmith, partial key exposure,
Quadratic Sieve, GNFS.

### Key parsing & decoding

- PEM parsing with strict Base64 decoding (16 MiB cap)
- DER tag/length validation
- PKCS#1 public/private keys (including multi-prime CRT fields)
- PKCS#8 `PrivateKeyInfo` and `SubjectPublicKeyInfo` (`rsaEncryption` OID)
- Plaintext decoding to integer, hex, bytes, UTF-8, ASCII, and PKCS#1 v1.5 type-2

## Verification & limits

- Factors are multiplied back and checked against `n`.
- Plaintexts are re-encrypted and checked against `c`.
- Primality uses deterministic Miller-Rabin below `2^64` and 32 random rounds
  above it (probable prime).
- `--time-limit` is cooperative and checked at attack boundaries; a single long
  LLL reduction or modpow can overrun it.
- Coppersmith rejects lattices where `dimension^3 * entry_bits > 4_000_000`
  before construction, and root extraction is heuristic (linear rows plus
  pairwise primitive polynomial GCD).
- CLI integers are capped at 20,000 decimal / 80,000 hex digits; files at 16 MiB.
- Parallel factoring starts at 48 bits.

## Project layout

- `src/main.rs` — CLI
- `src/rsa.rs` — `RSA`, `Solver`, `SolverConfig`, `RsaProblem`, `SolveResult`, `JsonResult`
- `src/attacks/` — one module per attack
- `src/lll/` — exact rational LLL reduction and verification
- `src/math/integer_root.rs` — integer `n`-th roots and perfect powers
- `src/parsing/` — PEM, DER, and RSA key parsing
- `src/decode.rs` — plaintext decoding and formatting
- `src/diagnostics.rs` — diagnostics, progress events, and timing
- `examples/attacks.rs` — benchmark harness
- `tests/` — integration tests (`math_validation.rs`, `solver_intelligence.rs`)

## License

MIT. See [LICENSE](LICENSE).
