import P256.Spec

/-!
# p256 0.14.0

## What NIST P-256 does

P-256 (NIST P-256, also called secp256r1) is the elliptic curve most of the internet uses for
public-key cryptography, in TLS and X.509 certificates. Like all public-key systems it has a
**secret key** (a number you keep) and a **public key** (a point on the curve you publish). This
crate gives three things:

- **signatures (ECDSA)**: you sign the SHA-256 hash of a message with your secret key; anyone
  checks it with your public key. The crate picks each signature's secret nonce deterministically
  from the key and the hash (RFC 6979), so a bad random generator cannot leak the key.
- **key agreement (ECDH)**: two parties combine their own secret key with the other's public key
  and both get the same shared secret. The crate returns it raw; it still needs a key derivation
  before use.
- **hashing to the curve (RFC 9380)**: turn any bytes into a curve point.

It also makes random keys and reads and writes keys in the usual formats: SEC 1 point bytes, and
the DER key files of SEC 1, PKCS #8 and SPKI.

This is the crate's release specification: it states the 13 functions a program uses for
signatures and key agreement (making a key, loading it from its bytes, publishing and loading the
public key, signing, verifying, recovering a key from a signature, ECDH and the group law), one
entry point per core function, each in its own theorem. Hashing to the curve and the secret-key
files are outside it (Outside the theorems).

## How it works

**The numbers.** Everything is arithmetic modulo two fixed 256-bit primes: the field prime `p`
for point coordinates (kept in Montgomery form so multiplication is fast) and the group order `n`
for secret keys.

**The points.** The curve is the set of `(x, y)` with `y² = x³ − 3x + b mod p`, plus an identity
point. Two points add by the curve's group law (`ProjectivePoint::add`). The crate keeps a point as
projective coordinates `(x, y, z)`, standing for `(x/z, y/z)` and for the identity when `z` is 0,
so that adding needs no field inversion, and adds by the complete formulas of [Renes, Costello and
Batina](https://eprint.iacr.org/2015/1060), Algorithm 4, the version for `a = −3` (primeorder
0.14.0 `src/point_arithmetic.rs:215-247`): one fixed sequence of field multiplications and additions
that gives the right sum for every pair of points, doubling and the identity included, so the code
has no branch on the points; doubling uses the same paper's Algorithm 6. Multiplying a point by a
scalar `k` (`kP`) is done by doubling and adding. Going forward (`k` → `kG`, `G` the fixed base
point) is fast; going back (`kG` → `k`) is infeasible, and that is the whole security. This build
leaves out the crate's precomputed table of multiples of `G` (`precomputed-tables`), as the
specifications use no precomputed basepoint table (`Spec/Program.lean`, Build), so `kG` is computed
like any other `kP`.

**Keys.** A secret key is a scalar `d` with `1 ≤ d < n`; its public key is the point `dG`.

**ECDSA.** To sign hash `h`: pick nonce `k`, set `r = x(kG) mod n` and `s = k⁻¹ (h + r·d) mod n`;
the signature is `(r, s)`. The nonce is RFC 6979's (§3.2): an HMAC-SHA-256 generator (HMAC_DRBG)
seeded with `d` and `h` yields 32-byte candidates in turn, and the first one in `1..n` that gives
nonzero `r` and `s` is `k`, so one key and one message always give the same signature. To verify,
recompute a point from `h`, `r`, `s` and the public key and check its `x` is `r`. Key recovery
rebuilds the public key from `h`, `(r, s)` and two bits that say which of the points with `x = r`
(or `r + n`) was `kG`. **ECDH** is the `x` of the secret scalar times the other party's point.

**Point encodings (SEC 1).**

| Form | Bytes | Idea |
|---|---|---|
| uncompressed | `04 ‖ x ‖ y` (65) | both coordinates |
| compressed | `02`/`03 ‖ x` (33) | `x` and the parity of `y`; `y` is recovered by a square root |
| compact | `05 ‖ x` (33) | `x` only, `y` the smaller root; RustCrypto's own, not SEC 1 |
| identity | `00` | the point at infinity |

**Key files.** A public key is stored as a DER `SubjectPublicKeyInfo` (RFC 5480).

## Scope: the real crate, side by side

Most of the code p256 runs lives in the crates it builds on (elliptic-curve, primeorder,
primefield, ecdsa, sec1, hash2curve); p256's own files mostly name the types at P-256. Each
theorem's `specifies` and `source` lines link the exact code it states.

```
p256 0.14.0 (src/)                                P256/Statements.lean
├── lib.rs            SecretKey, PublicKey,        keys: from_bytes, public_key,
│                     NistP256                     from_sec1_bytes, to_sec1_bytes
├── arithmetic.rs     AffinePoint, ProjectivePoint group law: ProjectivePoint::add
├── arithmetic/
│   ├── field.rs, field/                           internals: the model, P256/Spec/
│   ├── scalar.rs, scalar/                         internals: the model, P256/Spec/
│   ├── hash2curve.rs GroupDigest, OSSWU           not covered (hash to curve)
│   └── tables.rs     basepoint table              not in the build (`precomputed-tables` off)
├── ecdsa.rs          SigningKey, VerifyingKey,    ECDSA: try_sign, verify,
│                     Signature                    recover_from_msg, from_der,
│                                                  from_slice, generate_from_rng,
│                                                  from_public_key_der
├── ecdh.rs           diffie_hellman               ECDH: diffie_hellman
└── test_vectors.rs,  test data (`test-vectors`    not in the build (no theorems)
    test_vectors/     feature)
elliptic-curve, primeorder, ecdsa, spki,          the code the theorems run, linked from
  sec1, rfc6979 (other crates)                    each theorem's `source` lines
P256/program/src/ (our wrappers)                  one entry point per theorem
```

## Standard

The published algorithm, written in Lean under `Standards/` and shared by every crate.

| Part | Standard | Lean |
|---|---|---|
| curve constants, field and scalar arithmetic | [SP 800-186 §3.2.1.3](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf) | `Standards/NIST/EllipticCurves/` |
| points, group law | [SEC 1 v2.0 §2.2.1](https://www.secg.org/sec1-v2.pdf) | `Standards/SECG/ECC/Curve.lean` |
| point encodings | [SEC 1 v2.0 §2.3.3–§2.3.4](https://www.secg.org/sec1-v2.pdf) | `Standards/SECG/ECC/Points.lean` |
| key pairs | [SEC 1 v2.0 §3.2.1](https://www.secg.org/sec1-v2.pdf) | `Standards/SECG/ECC/Keys.lean` |
| ECDSA sign / verify | [SEC 1 v2.0 §4.1.3, §4.1.4](https://www.secg.org/sec1-v2.pdf) | `Standards/SECG/ECC/ECDSA.lean` |
| ECDSA public key recovery | [SEC 1 v2.0 §4.1.6](https://www.secg.org/sec1-v2.pdf) | `Standards/SECG/ECC/PublicKeyRecovery.lean`; the model takes the crate's steps and the tests compare it with this |
| deterministic nonces | [RFC 6979 §3.2](https://www.rfc-editor.org/rfc/rfc6979#section-3.2) | `Standards/RFC/DeterministicSigning/` |
| SHA-256 | [FIPS 180-4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf) | `Standards/NIST/SHA2/` |
| ECDH | [SEC 1 v2.0 §3.3.1](https://www.secg.org/sec1-v2.pdf) | `Standards/SECG/ECC/Keys.lean` (`sharedSecret`); the model computes `Curve.scalarMul` itself and gives zeros for the identity |
| public key files: SPKI | [RFC 5480](https://www.rfc-editor.org/rfc/rfc5480) | `Standards/RFC/EllipticCurveSubjectPublicKeyInfo.lean` |
| DER signatures and key files | [X.690](https://www.itu.int/rec/T-REC-X.690) | `Standards/ITU/X690/` |
| raw signatures `r ‖ s` (`Signature::from_slice`) | IEEE Std 1363-2000 (IEEE P1363), which the crate's `Signature` docs name: no confirmed public copy, not consulted. The same layout is [RFC 7518 §3.4](https://www.rfc-editor.org/rfc/rfc7518#section-3.4) (32-octet big-endian `R`, then `S`), and the range `from_slice` checks is [SEC 1 v2.0 §4.1.4](https://www.secg.org/sec1-v2.pdf) step 1 (`1 ≤ r, s < n`) | none under `Standards/`: the form is two SEC 1 §2.3.7 integers side by side, with no open standard of its own to transcribe; `P256/Spec/Operations.lean` (`encodeSignature`) writes it and `P256/Spec/Ecdsa.lean` (`decodeSignature`, SEC 1 §2.3.8 and §4.1.4 step 1) reads it; Wycheproof's P1363 vectors test it |

## Model

The model is what this crate's API should return, in `P256/Spec/`. It calls the standards and adds
what the crate adds: the byte layouts the wrappers read and write, the compact SEC 1 form, the
error each function returns, the message signer and verifier over SHA-256, key recovery from a
message, and how `SigningKey::generate_from_rng` reads the caller's random bytes. The theorems say:
compiled code = model.

- `P256/Spec/Arith.lean`: byte forms and the argument checks every family shares
- `P256/Spec/Points.lean`: the group law and SEC 1 point decoding and encoding
- `P256/Spec/KeysEncoding.lean`, `Keys.lean`: keys and their SPKI DER files
- `P256/Spec/Ecdsa.lean`: ECDSA signing, verification, recovery, `Signature::from_der` and
  `Signature::from_slice`
- `P256/Spec/Ecdh.lean`, `Generate.lean`: ECDH and the random key
- `P256/Spec/Operations.lean`: the parameters every model shares (curve, hash, square roots) and
  the fixed-width `r || s` signature bytes
- `P256/Spec/Functions.lean`: what the slices of each entry point must hold, a premise of its call
- `P256/Spec/Program.lean`, `P256/Spec/Program/Functions.lean`: the compiled wrappers and what
  each call needs (`P256.Spec.Program.Routines`)

## Theorems (13, 0 BUGGED)

The wrapper adds no behaviour: it moves the inputs in, calls the one function and writes the
result to the caller's buffer. What it would check (the output buffer is large enough, the slice
lengths, the heap) is a premise of `ValidCall`, so every failure a theorem states comes from the
crate. Each row is one public function, its own entry point and one call theorem.

| Group | Operation | Rust source | Thms |
|---|---|---|---:|
| keys | `SecretKey::from_bytes`: a secret key from its 32 bytes | [secret_key.rs](https://docs.rs/crate/elliptic-curve/0.14.3/source/src/secret_key.rs#137) | 1 |
| keys | `SecretKey::public_key`: the public key `dG` | [secret_key.rs](https://docs.rs/crate/elliptic-curve/0.14.3/source/src/secret_key.rs#126) | 1 |
| keys | `PublicKey::from_sec1_bytes`: decode a SEC 1 point | [public_key.rs](https://docs.rs/crate/elliptic-curve/0.14.3/source/src/public_key.rs#126) | 1 |
| keys | `PublicKey::to_sec1_bytes`: encode it uncompressed | [public_key.rs](https://docs.rs/crate/elliptic-curve/0.14.3/source/src/public_key.rs#142) | 1 |
| key files | `DecodePublicKey::from_public_key_der` for `VerifyingKey`: read an SPKI public key | [traits.rs](https://docs.rs/crate/spki/0.8.1/source/src/traits.rs#77) | 1 |
| ECDSA | `Generate::generate_from_rng` for `SigningKey`: a key, its scalar and verifying key, from the caller's random bytes | [generate.rs](https://docs.rs/crate/crypto-common/0.2.2/source/src/generate.rs#17) | 1 |
| ECDSA | `Signer::try_sign` for `SigningKey`: sign a message | [signing.rs](https://docs.rs/crate/ecdsa/0.17.0/source/src/signing.rs#185) | 1 |
| ECDSA | `Verifier::verify` for `VerifyingKey`: check a signature | [verifying.rs](https://docs.rs/crate/ecdsa/0.17.0/source/src/verifying.rs#170) | 1 |
| ECDSA | `VerifyingKey::recover_from_msg`: the key from a signature | [recovery.rs](https://docs.rs/crate/ecdsa/0.17.0/source/src/recovery.rs#320) | 1 |
| ECDSA | `Signature::from_der`: decode a DER signature | [lib.rs](https://docs.rs/crate/ecdsa/0.17.0/source/src/lib.rs#223) | 1 |
| ECDSA | `Signature::from_slice`: read a raw signature, `r ‖ s` | [lib.rs](https://docs.rs/crate/ecdsa/0.17.0/source/src/lib.rs#212) | 1 |
| ECDH | `ecdh::diffie_hellman`: the raw shared secret | [ecdh.rs](https://docs.rs/crate/elliptic-curve/0.14.3/source/src/ecdh.rs#61) | 1 |
| group law | `ProjectivePoint::add`: the sum of two points | [projective.rs](https://docs.rs/crate/primeorder/0.14.0/source/src/projective.rs#101) | 1 |

The signer (`try_sign`) has a never-returns branch: the call never returns when no RFC 6979 nonce
candidate gives a signature (`Ecdsa.NeverSigns`, RFC 6979 §3.2 h.3's retry).
The call of `SigningKey::generate_from_rng` requires that the caller's random bytes hold a block in
`1..n`. A function that can fail returns its error as a named status (`invalidSecretKeyStatus` and
the others in `Spec/Program.lean`); one that cannot fail has no status in its theorem.

## Crate bugs (BUGGED)

None.

Two behaviours are stated as the crate behaves although a stricter reading exists; each is listed
here for review. In the first the crate accepts an input that a stricter rule refuses. Read by the
first rule for crate bugs (the standard the docs claim comes first),
it is an invalid input accepted, and its theorems would be BUGGED.
The two theorems state the crate's behaviour instead, for the reason given:

- **The compact form `05 ‖ x`**, which `PublicKey::from_sec1_bytes` and `VerifyingKey`'s
  `from_public_key_der` accept (host cases `Pk` and `spkik` of `Tests/Generated/C-keys-cases.txt`,
  status 0).
  - stricter rule: SEC 1 v2.0 §2.3.4 step 2.3 outputs "invalid" for a 33-octet string whose first
    octet is not `02` or `03`, and RFC 5480 §2.2 says "The public key MUST be rejected if any other
    value is included in the first octet."; `from_sec1_bytes`'s docs promise SEC 1's encoding and
    an error for any invalid one (elliptic-curve 0.14.3 `src/public_key.rs:114-123`)
  - reason, the same for every RustCrypto crate with this form: a deliberate RustCrypto variant
    the docs do not disclose. sec1 0.8.1 names the form in its public API (`Tag::Compact`,
    `src/point.rs:521-522`), which supports that reading for `from_sec1_bytes`; for
    `from_public_key_der`, RFC 5480 §2.2's rule leaves it weaker
  - kind: a gap in the crate's documentation

The second is a result where the standard says "invalid". The theorem states the crate's
behaviour, for the reason given:

- **ECDH with the identity as `public_key`**, which `ecdh::diffie_hellman` answers with 32 zero
  bytes, the `x` p256 stores for the identity (model `Ecdh.sharedX`; host case `rnd1+identity` of
  `Tests/Generated/D-ecdsa-native.txt`, 32 zero bytes).
  - stricter rule: SEC 1 v2.0 §3.3.1 outputs "invalid" when the product is the point at infinity,
    which for a secret in `1..n` happens only for the identity
  - reason: a missing disclosure, not a crate bug: `diffie_hellman`'s docs claim no standard, and
    its signature takes any `AffinePoint`, the identity included, and returns a `SharedSecret` with
    no error (elliptic-curve 0.14.3 `src/ecdh.rs:41-71`); the docs do not mention the zero result
  - kind: a gap in the crate's documentation

## Outside the theorems

- **Not covered: outside this release's scope (one entry point per core function):** field and
  scalar arithmetic (`FieldElement`, `Scalar`, `NonZeroScalar`, `ScalarValue`, `BlindedScalar`); the
  other point functions (`AffinePoint`, the rest of `ProjectivePoint`, `NonIdentity`, `Sec1Point`,
  `Tag`); the other key constructors, conversions and codecs (`SecretKey::from_slice`,
  `SecretKey::from_sec1_der`, PKCS #8 encoding and decoding, `EncodePrivateKey::to_pkcs8_der` for
  `SigningKey` among them, PEM, `FromStr`, `Display`, serde), with the encoders
  `SecretKey::to_sec1_der` and `EncodePublicKey::to_public_key_der` for `VerifyingKey`; the other
  signers, verifiers and recovery forms (digest, prehash, random-byte, async, multipart and DER
  forms, `hazmat`), with `SigningKey::sign_recoverable`; the other `Signature`, `DerSignature` and
  `RecoveryId` functions; `EphemeralSecret` and `SharedSecret`; the hash-to-curve functions
  (`hash_from_bytes`, `encode_from_bytes`, `hash_to_scalar`, `hash_to_field`, `expand_message`,
  `map_to_curve`); the other random constructors, the deprecated `SigningKey::random` (a forward to
  `generate_from_rng`) among them; formatting and erasure (`Debug`, `Display`, hex, `Zeroize`,
  `Drop`)
- **No logic:** constants, aliases, accessors, `Clone`/`Copy`/`Default`, comparisons, `From`
  conversions that move a field, derived `Debug` and serde
- **Other crates:** p256's re-exports of whole crates, `p256::elliptic_curve` (with `U256`, `U32`),
  `p256::pkcs8`, `p256::hash2curve` and `p256::ecdsa::signature` (`src/lib.rs:31-38`,
  `src/ecdsa.rs:45-48`); primefield's generic field element methods p256 does not use
- **Not in the build:** `read_*_file` / `write_*_file` (need std), encrypted PKCS #8, the
  basepoint table of `precomputed-tables` (off; `Spec/Program.lean`, Build), `p256::test_vectors`
  (`test-vectors`)
- **Not claimed:** timing, secret independence, calls above 4 GiB; `ProjectivePoint::add` on
  operands whose `z` is neither 1 nor the identity's 0: the public API builds a `ProjectivePoint`
  from bytes only through affine points, so the operands have `z = 1` or are the identity;
  general-`z` operands arise only from earlier arithmetic and are not covered

## Wrappers and links

- wrappers (the Rust we compile): `P256/program/src/` (`keys.rs`, `points.rs`, `signatures.rs`,
  `extras.rs`, one exported function per entry point, such as `p256_projective_point_add` calling
  `ProjectivePoint::add`)
- docs: https://docs.rs/p256/0.14.0/p256/
- source: https://docs.rs/crate/p256/0.14.0/source/
- build features, Rust types, comparator, full not-covered list: `P256/README.md`
-/

set_option autoImplicit false

namespace P256.Statements

open P256.Spec Prelude X86 P256.Spec.Program.Routines

/--
specifies: `SecretKey::from_bytes`, `elliptic-curve-0.14.3/src/secret_key.rs:137-147`

Rust:
purpose: read the 32 bytes `bytes` as a big-endian integer and accept it as the secret scalar `d`
  only if `1 ≤ d < n`
why: a stored secret key is typically its 32-byte scalar, which a program loads with this
input:
- `bytes: &FieldBytes`: the secret scalar, 32 bytes big-endian
output:
- `status: u32`: 0 if `bytes`, read big-endian, is in `1..n`; 1 if it is 0 or at least `n`, the
  crate's error
- `return: Result<SecretKey>`: on 0, the secret scalar `d`, written out as its 32 big-endian bytes
  (`to_bytes`) after an eight-byte length, since the value cannot leave the machine code; on 1,
  nothing
- nothing else is written (SEC 1 v2.0 §2.3.8 to read `d`, §3.2.1 for its range, §2.3.7 to write it
  back; model `Keys.secretFromBytes`; standard `Standards.SECG.ECC.Keys.decodeSecret`)
example: `bytes` = `69 62 … 18 8D` (32 bytes) gives status 0 and `69 62 … 18 8D` (32 bytes); 32 zero
  bytes give status 1
family: keys and their encodings
type: key handling, part of cryptography
source:
- docs: https://docs.rs/elliptic-curve/0.14.3/elliptic_curve/struct.SecretKey.html#method.from_bytes
- code: https://docs.rs/crate/elliptic-curve/0.14.3/source/src/secret_key.rs#137
- standard: https://www.secg.org/sec1-v2.pdf#page=20

Lean:

code and model:
- wrapper: `p256_secret_key_from_bytes` (`secretKeyFromBytes`), which calls `SecretKey::from_bytes`
- model: `Keys.secretFromBytes`, applied to the one slice `bytes`, 32 bytes big-endian

theorem says:
- run: it returns, and the run is unique: the minimum fuel and final state are determined
- accepted: EAX is 0 and the output holds the result's length, 8 bytes little-endian, then the
  result: the bytes of `Keys.secretFromBytes`
- rejected: EAX is 1 (`invalidSecretKeyStatus`), the model's failure (`Keys.secretFromBytes` gives
  `none`), and nothing is written to the output
- memory: on success the output, the allocator's state, the random source and the stack; on
  failure the allocator's state, the random source and the stack
- final state: again a supported machine state, with `MachineRamUnitStrideDecodable`
- preserved: RBX, RBP, R12 to R15 and the clear direction flag

call needs (`ValidCall`):
- inputs: the slices are the list after `initial`, in order, their count in RSI; the pointer
  table at RDI and the length table at RDX, each at a non-null address, give each slice's address
  and length, and the slice's bytes are in memory there, at a non-null address
  (`ValidCallWithSlices`, for the slices those addresses give)
- arguments: the slices are the bytes of values of the Rust arguments
  (`secretKeyFromBytes.arguments`): one slice, 32 bytes
- output: RCX is nonzero; on a call the function accepts (`secretKeyFromBytes.accepts`), the
  capacity in R8 is at least 8 plus the result's bytes (`outputBytes`) and that many bytes at RCX
  are writable; a rejected call writes nothing there and needs only the nonzero pointer
- heap: `heapBytes` is 0: the call allocates nothing, so the values of R9 and of the heap length,
  the first stack argument, are free
- statics: the entry points' `.bss` is RAM: the allocator's state, 24 bytes at 0x300000
  (`allocatorStateRegion`), and the random source, 16 bytes at 0x300018 (`randomSourceRegion`)
- stack: 560 bytes below RSP (`secretKeyFromBytes.minStackBytes`), the extraction's estimate
  (`Extracted.secretKeyFromBytesStackBytes`), which a proof checks; the deepest returning call path
  in the disassembly is 304 bytes, through the wrapper, into which `SecretKey::from_bytes` is
  inlined, and `fill_limbs_from_be_slice_truncated`; constant, since the input is 32 bytes and no loop allocates
  stack; RSP is at least that budget, and those bytes and the return address at RSP are RAM
- heap length slot: the first stack argument, 8 bytes above the return address, holds the heap
  length; the stack the call may write (`callStack`) runs from the budget below RSP through that
  slot
- alignment: RSP is 8 more than a multiple of 16
- low 4 GiB: tables, slices, output (on an accepted call), stack through the heap length slot and
  statics each end strictly below `userAddressLimit`; nothing bounds R9, as the heap is empty
- return address: below `userAddressLimit` and outside the program
- program: loaded at its link-time addresses, RIP at the entry, the direction flag clear
- separation: heap, statics and stack through the heap length slot pairwise disjoint, each avoiding
  the tables, every slice, the program and the page tables; on an accepted call the output too,
  apart from all of them
- overlap: the tables and slices may overlap one another
- machine: a supported machine state, with `MachineRamUnitStrideDecodable`: no SMRR range blocks
  memory, memory below `userAddressLimit` is write-back, string instructions step one element at a
  time, and the processor answers the decoder's leading-zero-count query
-/
def p256_secret_key_from_bytes_writes_secret_key_or_rejects_scalar : Prop :=
  ∀ [bindings : Machine.Bindings] {initial : Machine.RamState}
    {bytes : ByteArray}
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hMachine : SupportedIntegerMachineState bindings.processor initial)
    (hCall : ValidCall secretKeyFromBytes initial [bytes]),
    ∃ (fuel : Nat) (final : Machine.RamState),
      UniqueExecution initial fuel final ∧
      SupportedIntegerMachineState bindings.processor final ∧
      MachineRamUnitStrideDecodable bindings final ∧
      CalleeSavedRegistersUnchanged initial final ∧
      DirectionFlagUnset final ∧
      match Keys.secretFromBytes #[bytes] with
      | some result =>
        SuccessfulStatus final ∧
        MemoryWriteFrame initial final
          #v[outputRegion secretKeyFromBytes initial [bytes], allocatorStateRegion,
            randomSourceRegion, callStack secretKeyFromBytes initial] ∧
        readOutput secretKeyFromBytes initial final = .ok result
      | none =>
        FailureStatus final invalidSecretKeyStatus ∧
        MemoryWriteFrame initial final
          #v[allocatorStateRegion, randomSourceRegion, callStack secretKeyFromBytes initial]

/--
specifies: `SecretKey::public_key`, `elliptic-curve-0.14.3/src/secret_key.rs:126-131`

Rust:
purpose: compute the public key `dG`, the base point `G` multiplied by the secret scalar `d` of
  `self`
why: a key holder hands out the public key so others can verify its signatures or agree a key with
  it
input:
- `self: &SecretKey`: a secret key: a scalar `d` in `1..n`
output:
- `return: PublicKey`: the point `dG`, written out as its uncompressed SEC 1 encoding `04 || x || y`
  (65 bytes) after an eight-byte length, since the value cannot leave the machine code
- nothing else is written (SEC 1 v2.0 §3.2.1; model `Keys.publicKeyOfSecret`, through
  `Keys.publicPoint`; standard `Standards.SECG.ECC.Curve.scalarMul`, of the base point `G`)
example: `self` = `69 62 … 18 8D` (32 bytes) gives `04 1C … 8E 0F` (65 bytes)
family: keys and their encodings
type: key handling, part of cryptography
source:
- docs: https://docs.rs/elliptic-curve/0.14.3/elliptic_curve/struct.SecretKey.html#method.public_key
- code: https://docs.rs/crate/elliptic-curve/0.14.3/source/src/secret_key.rs#126
- standard: https://www.secg.org/sec1-v2.pdf#page=29

Lean:

code and model:
- wrapper: `p256_secret_key_public_key` (`secretKeyPublicKey`), which calls `SecretKey::public_key`
- model: `Keys.publicKeyOfSecret`, applied to the one slice `secretKey`, the Rust `self`, 32 bytes
  big-endian

theorem says:
- run: it returns, and the run is unique: the minimum fuel and final state are determined
- result: the output holds the result's length, 8 bytes little-endian, then the result: the bytes of
  `Keys.publicKeyOfSecret`
- memory: the output, the allocator's state, the random source and the stack
- final state: again a supported machine state, with `MachineRamUnitStrideDecodable`
- preserved: RBX, RBP, R12 to R15 and the clear direction flag

call needs (`ValidCall`):
- inputs: the slices are the list after `initial`, in order, their count in RSI; the pointer
  table at RDI and the length table at RDX, each at a non-null address, give each slice's address
  and length, and the slice's bytes are in memory there, at a non-null address
  (`ValidCallWithSlices`, for the slices those addresses give)
- arguments: the slices are the bytes of values of the Rust arguments
  (`secretKeyPublicKey.arguments`): one slice, 32 big-endian bytes in `1..n`
- output: RCX is nonzero, the capacity in R8 is at least 8 plus the result's bytes (`outputBytes`),
  and that many bytes at RCX are writable
- heap: `heapBytes` is 0: the call allocates nothing, so the values of R9 and of the heap length,
  the first stack argument, are free
- statics: the entry points' `.bss` is RAM: the allocator's state, 24 bytes at 0x300000
  (`allocatorStateRegion`), and the random source, 16 bytes at 0x300018 (`randomSourceRegion`)
- stack: 3832 bytes below RSP (`secretKeyPublicKey.minStackBytes`): the extraction gives no
  estimate, so the budget is the deepest returning call path in the disassembly, 3704 bytes, plus
  128 bytes of slack (`Spec/Program/Functions.lean`); constant, since variable-length inputs and
  results live in the caller's buffers and heap and no loop allocates stack; RSP is at least that
  budget, and those bytes and the return address at RSP are RAM
- heap length slot: the first stack argument, 8 bytes above the return address, holds the heap
  length; the stack the call may write (`callStack`) runs from the budget below RSP through that
  slot
- alignment: RSP is 8 more than a multiple of 16
- low 4 GiB: tables, slices, output, stack through the heap length slot and statics each end
  strictly below `userAddressLimit`; nothing bounds R9, as the heap is empty
- return address: below `userAddressLimit` and outside the program
- program: loaded at its link-time addresses, RIP at the entry, the direction flag clear
- separation: output, heap, statics and stack through the heap length slot pairwise disjoint, each
  avoiding the tables, every slice, the program and the page tables
- overlap: the tables and slices may overlap one another
- machine: a supported machine state, with `MachineRamUnitStrideDecodable`: no SMRR range blocks
  memory, memory below `userAddressLimit` is write-back, string instructions step one element at a
  time, and the processor answers the decoder's leading-zero-count query
-/
def p256_secret_key_public_key_writes_public_key : Prop :=
  ∀ [bindings : Machine.Bindings] {initial : Machine.RamState}
    {secretKey : ByteArray}
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hMachine : SupportedIntegerMachineState bindings.processor initial)
    (hCall : ValidCall secretKeyPublicKey initial [secretKey]),
    ∃ (fuel : Nat) (final : Machine.RamState),
      UniqueExecution initial fuel final ∧
      SupportedIntegerMachineState bindings.processor final ∧
      MachineRamUnitStrideDecodable bindings final ∧
      CalleeSavedRegistersUnchanged initial final ∧
      DirectionFlagUnset final ∧
      MemoryWriteFrame initial final
        #v[outputRegion secretKeyPublicKey initial [secretKey], allocatorStateRegion,
          randomSourceRegion, callStack secretKeyPublicKey initial] ∧
      readOutput secretKeyPublicKey initial final = .ok (Keys.publicKeyOfSecret #[secretKey])

/--
specifies: `PublicKey::from_sec1_bytes`, `elliptic-curve-0.14.3/src/public_key.rs:126-133`

Rust:
purpose: decode the SEC 1 encoding `bytes` into a curve point other than the identity: `02 || x` or
  `03 || x` decompressed, `04 || x || y` checked to be on the curve, and the compact form `05 || x`
  too, RustCrypto's addition to SEC 1, which the docs do not disclose, whose `y` is the
  smaller of the two roots
why: public keys arrive from other parties as SEC 1 bytes, which a program decodes before it
  verifies or agrees a key
input:
- `bytes: &[u8]`: the SEC 1 encoding of the key, any length
output:
- `status: u32`: 0 if `bytes` is `02 || x`, `03 || x`, `05 || x` (33 bytes) or `04 || x || y` (65
  bytes) of a point on the curve; 1 if it is the identity `00`, has another tag or length, or gives
  no point, the crate's error
- `return: Result<PublicKey>`: on 0, the decoded point, written out as its uncompressed SEC 1
  encoding `04 || x || y` (65 bytes) after an eight-byte length, since the value cannot leave the
  machine code; on 1, nothing
- nothing else is written (SEC 1 v2.0 §2.3.3–§2.3.4; model `Keys.publicKeyFromSec1`; standard
  `Standards.SECG.ECC.Points.decodePublicKey`)
example: `bytes` = `03 1C … CF 7F` (33 bytes) gives status 0 and `04 1C … 8E 0F` (65 bytes); `bytes`
  = `05 1C … CF 7F` (33 bytes) gives status 0 and `04 1C … 71 F0` (65 bytes); `bytes` = `00` gives
  status 1
family: keys and their encodings
type: key handling, part of cryptography
source:
- docs: https://docs.rs/elliptic-curve/0.14.3/elliptic_curve/struct.PublicKey.html#method.from_sec1_bytes
- code: https://docs.rs/crate/elliptic-curve/0.14.3/source/src/public_key.rs#126
- standard: https://www.secg.org/sec1-v2.pdf#page=17

Lean:

code and model:
- wrapper: `p256_public_key_from_sec1_bytes` (`publicKeyFromSec1Bytes`), which calls
  `PublicKey::from_sec1_bytes`
- model: `Keys.publicKeyFromSec1`, applied to the one slice `bytes`, any length

theorem says:
- run: it returns, and the run is unique: the minimum fuel and final state are determined
- accepted: EAX is 0 and the output holds the result's length, 8 bytes little-endian, then the
  result: the bytes of `Keys.publicKeyFromSec1`
- rejected: EAX is 1 (`invalidPublicKeyStatus`), the model's failure (`Keys.publicKeyFromSec1` gives
  `none`), and nothing is written to the output
- memory: on success the output, the allocator's state, the random source and the stack; on
  failure the allocator's state, the random source and the stack
- final state: again a supported machine state, with `MachineRamUnitStrideDecodable`
- preserved: RBX, RBP, R12 to R15 and the clear direction flag

call needs (`ValidCall`):
- inputs: the slices are the list after `initial`, in order, their count in RSI; the pointer
  table at RDI and the length table at RDX, each at a non-null address, give each slice's address
  and length, and the slice's bytes are in memory there, at a non-null address
  (`ValidCallWithSlices`, for the slices those addresses give)
- arguments: the slices are the bytes of values of the Rust arguments
  (`publicKeyFromSec1Bytes.arguments`): one slice, any bytes
- output: RCX is nonzero; on a call the function accepts (`publicKeyFromSec1Bytes.accepts`), the
  capacity in R8 is at least 8 plus the result's bytes (`outputBytes`) and that many bytes at RCX
  are writable; a rejected call writes nothing there and needs only the nonzero pointer
- heap: `heapBytes` is 0: the call allocates nothing, so the values of R9 and of the heap length,
  the first stack argument, are free
- statics: the entry points' `.bss` is RAM: the allocator's state, 24 bytes at 0x300000
  (`allocatorStateRegion`), and the random source, 16 bytes at 0x300018 (`randomSourceRegion`)
- stack: 4048 bytes below RSP (`publicKeyFromSec1Bytes.minStackBytes`): the extraction gives no
  estimate, so the budget is the deepest returning call path in the disassembly, 3920 bytes, plus
  128 bytes of slack (`Spec/Program/Functions.lean`); constant, since variable-length inputs and
  results live in the caller's buffers and heap and no loop allocates stack; RSP is at least that
  budget, and those bytes and the return address at RSP are RAM
- heap length slot: the first stack argument, 8 bytes above the return address, holds the heap
  length; the stack the call may write (`callStack`) runs from the budget below RSP through that
  slot
- alignment: RSP is 8 more than a multiple of 16
- low 4 GiB: tables, slices, output (on an accepted call), stack through the heap length slot and
  statics each end strictly below `userAddressLimit`; nothing bounds R9, as the heap is empty
- return address: below `userAddressLimit` and outside the program
- program: loaded at its link-time addresses, RIP at the entry, the direction flag clear
- separation: heap, statics and stack through the heap length slot pairwise disjoint, each avoiding
  the tables, every slice, the program and the page tables; on an accepted call the output too,
  apart from all of them
- overlap: the tables and slices may overlap one another
- machine: a supported machine state, with `MachineRamUnitStrideDecodable`: no SMRR range blocks
  memory, memory below `userAddressLimit` is write-back, string instructions step one element at a
  time, and the processor answers the decoder's leading-zero-count query
-/
def p256_public_key_from_sec1_bytes_writes_public_key_or_rejects_encoding : Prop :=
  ∀ [bindings : Machine.Bindings] {initial : Machine.RamState}
    {bytes : ByteArray}
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hMachine : SupportedIntegerMachineState bindings.processor initial)
    (hCall : ValidCall publicKeyFromSec1Bytes initial [bytes]),
    ∃ (fuel : Nat) (final : Machine.RamState),
      UniqueExecution initial fuel final ∧
      SupportedIntegerMachineState bindings.processor final ∧
      MachineRamUnitStrideDecodable bindings final ∧
      CalleeSavedRegistersUnchanged initial final ∧
      DirectionFlagUnset final ∧
      match Keys.publicKeyFromSec1 #[bytes] with
      | some result =>
        SuccessfulStatus final ∧
        MemoryWriteFrame initial final
          #v[outputRegion publicKeyFromSec1Bytes initial [bytes], allocatorStateRegion,
            randomSourceRegion, callStack publicKeyFromSec1Bytes initial] ∧
        readOutput publicKeyFromSec1Bytes initial final = .ok result
      | none =>
        FailureStatus final invalidPublicKeyStatus ∧
        MemoryWriteFrame initial final
          #v[allocatorStateRegion, randomSourceRegion,
            callStack publicKeyFromSec1Bytes initial]

/--
specifies: `PublicKey::to_sec1_bytes`, `elliptic-curve-0.14.3/src/public_key.rs:142-149`

Rust:
purpose: encode the point of `self` in SEC 1, compressed or not as p256's `PointCompression` says,
  which is not: the uncompressed encoding `04 || x || y` (65 bytes)
why: a program hands its public key to others as SEC 1 bytes
input:
- `self: &PublicKey`: a public key: a curve point other than the identity
output:
- `return: Box<[u8]>`: the uncompressed encoding of `self`, after an eight-byte length
- nothing else is written, but the caller's heap, which the call allocates from (SEC 1 v2.0 §2.3.3;
  model `Keys.uncompressedKey`; standard `Standards.SECG.ECC.Points.encodePoint`)
example: `self` = `03 1C … CF 7F` (33 bytes) gives `04 1C … 8E 0F` (65 bytes)
family: keys and their encodings
type: key handling, part of cryptography
source:
- docs: https://docs.rs/elliptic-curve/0.14.3/elliptic_curve/struct.PublicKey.html#method.to_sec1_bytes
- code: https://docs.rs/crate/elliptic-curve/0.14.3/source/src/public_key.rs#142
- standard: https://www.secg.org/sec1-v2.pdf#page=16

Lean:

code and model:
- wrapper: `p256_public_key_to_sec1_bytes` (`publicKeyToSec1Bytes`), which calls
  `PublicKey::to_sec1_bytes`
- model: `Keys.uncompressedKey`, applied to the one slice `publicKey`, the Rust `self`, its SEC 1
  bytes

theorem says:
- run: it returns, and the run is unique: the minimum fuel and final state are determined
- result: the output holds the result's length, 8 bytes little-endian, then the result: the bytes of
  `Keys.uncompressedKey`
- memory: the output, the heap, the allocator's state, the random source and the stack
- final state: again a supported machine state, with `MachineRamUnitStrideDecodable`
- preserved: RBX, RBP, R12 to R15 and the clear direction flag

call needs (`ValidCall`):
- inputs: the slices are the list after `initial`, in order, their count in RSI; the pointer
  table at RDI and the length table at RDX, each at a non-null address, give each slice's address
  and length, and the slice's bytes are in memory there, at a non-null address
  (`ValidCallWithSlices`, for the slices those addresses give)
- arguments: the slices are the bytes of values of the Rust arguments
  (`publicKeyToSec1Bytes.arguments`): one slice, a SEC 1 encoding of a curve point other than the
  identity the crate decodes (`02`/`03 || x`, `04 || x || y` or `05 || x`)
- output: RCX is nonzero, the capacity in R8 is at least 8 plus the result's bytes (`outputBytes`),
  and that many bytes at RCX are writable
- heap: the heap length, the first stack argument, is at least `heapBytes` = 4096 bytes; R9, the
  heap's start, is nonzero and a multiple of 8 (`heapAlignment`); the whole heap, that length from
  R9, ends strictly below `userAddressLimit`; and the `heapBytes` bytes at R9 are RAM
- statics: the entry points' `.bss` is RAM: the allocator's state, 24 bytes at 0x300000
  (`allocatorStateRegion`), and the random source, 16 bytes at 0x300018 (`randomSourceRegion`)
- stack: 4000 bytes below RSP (`publicKeyToSec1Bytes.minStackBytes`): the extraction gives no
  estimate, so the budget is the deepest returning call path in the disassembly, 3872 bytes, plus
  128 bytes of slack (`Spec/Program/Functions.lean`); constant, since variable-length inputs and
  results live in the caller's buffers and heap and no loop allocates stack; RSP is at least that
  budget, and those bytes and the return address at RSP are RAM
- heap length slot: the first stack argument, 8 bytes above the return address, holds the heap
  length; the stack the call may write (`callStack`) runs from the budget below RSP through that
  slot
- alignment: RSP is 8 more than a multiple of 16
- low 4 GiB: tables, slices, output, stack through the heap length slot, statics and heap each end
  strictly below `userAddressLimit`
- return address: below `userAddressLimit` and outside the program
- program: loaded at its link-time addresses, RIP at the entry, the direction flag clear
- separation: output, heap, statics and stack through the heap length slot pairwise disjoint, each
  avoiding the tables, every slice, the program and the page tables
- overlap: the tables and slices may overlap one another
- machine: a supported machine state, with `MachineRamUnitStrideDecodable`: no SMRR range blocks
  memory, memory below `userAddressLimit` is write-back, string instructions step one element at a
  time, and the processor answers the decoder's leading-zero-count query
-/
def p256_public_key_to_sec1_bytes_writes_uncompressed_encoding : Prop :=
  ∀ [bindings : Machine.Bindings] {initial : Machine.RamState}
    {publicKey : ByteArray}
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hMachine : SupportedIntegerMachineState bindings.processor initial)
    (hCall : ValidCall publicKeyToSec1Bytes initial [publicKey]),
    ∃ (fuel : Nat) (final : Machine.RamState),
      UniqueExecution initial fuel final ∧
      SupportedIntegerMachineState bindings.processor final ∧
      MachineRamUnitStrideDecodable bindings final ∧
      CalleeSavedRegistersUnchanged initial final ∧
      DirectionFlagUnset final ∧
      MemoryWriteFrame initial final
        #v[outputRegion publicKeyToSec1Bytes initial [publicKey],
          heapRegion publicKeyToSec1Bytes initial, allocatorStateRegion, randomSourceRegion,
          callStack publicKeyToSec1Bytes initial] ∧
      readOutput publicKeyToSec1Bytes initial final = .ok (Keys.uncompressedKey #[publicKey])

/--
specifies: `DecodePublicKey::from_public_key_der` for `VerifyingKey`, `spki-0.8.1/src/traits.rs:77-79`

Rust:
purpose: decode the DER `SubjectPublicKeyInfo` `bytes`, check that it is an EC key on `secp256r1`,
  and decode its point as `from_sec1_bytes` does, which takes the compact form `05 || x` too,
  RustCrypto's addition to SEC 1, though RFC 5480 §2 allows only `02`, `03` and `04`; the docs do
  not disclose it
why: public keys are typically exchanged inside certificates and protocols as this DER structure
input:
- `bytes: &[u8]`: the DER document, any length
output:
- `status: u32`: 0 if `bytes` is one DER `SubjectPublicKeyInfo` (RFC 5480 §2) and nothing after it,
  with the algorithm `id-ecPublicKey` and the curve `secp256r1`, whose `subjectPublicKey` is whole
  bytes holding a SEC 1 encoding of a curve point other than the identity: `02`, `03`, `04`, or the
  compact `05`; 1 otherwise, the crate's error
- `return: Result<VerifyingKey>`: on 0, the decoded point, written out as its uncompressed SEC 1
  encoding `04 || x || y` (65 bytes) after an eight-byte length, since the value cannot leave the
  machine code; on 1, nothing
- nothing else is written (RFC 5480 §2; model `Keys.publicKeyFromDer`; standard
  `Standards.RFC.X509.SubjectPublicKeyInfo.decode?`)
example: the crate's own `to_public_key_der` of `04 1C … 8E 0F` (65 bytes), `30 59 … 8E 0F` (91
  bytes), gives status 0 and `04 1C … 8E 0F` (65 bytes); `69 62 … 18 8D` (32 bytes), not DER, gives
  status 1
family: keys and their encodings
type: key handling, part of cryptography
source:
- docs: https://docs.rs/ecdsa/0.17.0/ecdsa/struct.VerifyingKey.html#impl-DecodePublicKey-for-T
- code: https://docs.rs/crate/spki/0.8.1/source/src/traits.rs#77
- standard: https://www.rfc-editor.org/rfc/rfc5480#section-2

Lean:

code and model:
- wrapper: `p256_verifying_key_from_public_key_der` (`verifyingKeyFromPublicKeyDer`), which calls
  `DecodePublicKey::from_public_key_der` for `VerifyingKey`
- model: `Keys.publicKeyFromDer`, applied to the one slice `bytes`, any length

theorem says:
- run: it returns, and the run is unique: the minimum fuel and final state are determined
- accepted: EAX is 0 and the output holds the result's length, 8 bytes little-endian, then the
  result: the bytes of `Keys.publicKeyFromDer`
- rejected: EAX is 1 (`invalidPublicKeyDerStatus`), the model's failure (`Keys.publicKeyFromDer`
  gives `none`), and nothing is written to the output
- memory: on success the output, the allocator's state, the random source and the stack; on
  failure the allocator's state, the random source and the stack
- final state: again a supported machine state, with `MachineRamUnitStrideDecodable`
- preserved: RBX, RBP, R12 to R15 and the clear direction flag

call needs (`ValidCall`):
- inputs: the slices are the list after `initial`, in order, their count in RSI; the pointer
  table at RDI and the length table at RDX, each at a non-null address, give each slice's address
  and length, and the slice's bytes are in memory there, at a non-null address
  (`ValidCallWithSlices`, for the slices those addresses give)
- arguments: the slices are the bytes of values of the Rust arguments
  (`verifyingKeyFromPublicKeyDer.arguments`): one slice, any bytes
- output: RCX is nonzero; on a call the function accepts (`verifyingKeyFromPublicKeyDer.accepts`),
  the capacity in R8 is at least 8 plus the result's bytes (`outputBytes`) and that many bytes at
  RCX are writable; a rejected call writes nothing there and needs only the nonzero pointer
- heap: `heapBytes` is 0: the call allocates nothing, so the values of R9 and of the heap length,
  the first stack argument, are free
- statics: the entry points' `.bss` is RAM: the allocator's state, 24 bytes at 0x300000
  (`allocatorStateRegion`), and the random source, 16 bytes at 0x300018 (`randomSourceRegion`)
- stack: 4368 bytes below RSP (`verifyingKeyFromPublicKeyDer.minStackBytes`): the extraction gives
  no estimate, so the budget is the deepest returning call path in the disassembly, 4240 bytes, plus
  128 bytes of slack (`Spec/Program/Functions.lean`); constant, since variable-length inputs and
  results live in the caller's buffers and heap and no loop allocates stack; RSP is at least that
  budget, and those bytes and the return address at RSP are RAM
- heap length slot: the first stack argument, 8 bytes above the return address, holds the heap
  length; the stack the call may write (`callStack`) runs from the budget below RSP through that
  slot
- alignment: RSP is 8 more than a multiple of 16
- low 4 GiB: tables, slices, output (on an accepted call), stack through the heap length slot and
  statics each end strictly below `userAddressLimit`; nothing bounds R9, as the heap is empty
- return address: below `userAddressLimit` and outside the program
- program: loaded at its link-time addresses, RIP at the entry, the direction flag clear
- separation: heap, statics and stack through the heap length slot pairwise disjoint, each avoiding
  the tables, every slice, the program and the page tables; on an accepted call the output too,
  apart from all of them
- overlap: the tables and slices may overlap one another
- machine: a supported machine state, with `MachineRamUnitStrideDecodable`: no SMRR range blocks
  memory, memory below `userAddressLimit` is write-back, string instructions step one element at a
  time, and the processor answers the decoder's leading-zero-count query
-/
def p256_verifying_key_from_public_key_der_writes_verifying_key_or_rejects_der : Prop :=
  ∀ [bindings : Machine.Bindings] {initial : Machine.RamState}
    {bytes : ByteArray}
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hMachine : SupportedIntegerMachineState bindings.processor initial)
    (hCall : ValidCall verifyingKeyFromPublicKeyDer initial [bytes]),
    ∃ (fuel : Nat) (final : Machine.RamState),
      UniqueExecution initial fuel final ∧
      SupportedIntegerMachineState bindings.processor final ∧
      MachineRamUnitStrideDecodable bindings final ∧
      CalleeSavedRegistersUnchanged initial final ∧
      DirectionFlagUnset final ∧
      match Keys.publicKeyFromDer #[bytes] with
      | some result =>
        SuccessfulStatus final ∧
        MemoryWriteFrame initial final
          #v[outputRegion verifyingKeyFromPublicKeyDer initial [bytes], allocatorStateRegion,
            randomSourceRegion, callStack verifyingKeyFromPublicKeyDer initial] ∧
        readOutput verifyingKeyFromPublicKeyDer initial final = .ok result
      | none =>
        FailureStatus final invalidPublicKeyDerStatus ∧
        MemoryWriteFrame initial final
          #v[allocatorStateRegion, randomSourceRegion,
            callStack verifyingKeyFromPublicKeyDer initial]

/--
specifies: `ProjectivePoint::add`, `primeorder-0.14.0/src/projective.rs:101-105`

Rust:
purpose: add `other` to `self` on the curve, `self + other`, by Algorithm 4 of Renes, Costello and
  Batina's "Complete addition formulas for prime order elliptic curves" (2015), the version for
  curves with `a = −3` such as P-256: one fixed sequence of 12 multiplications, 2 multiplications by
  the curve constant `b`, and additions on the `x`, `y`, `z` of both points; "complete" means the
  same steps give the right sum for every pair of points, so doubling a point or adding the
  identity needs no separate case
why: every point computation, such as ECDSA verification's `u₁·G + u₂·Q`, is built from additions
input:
- `self: &ProjectivePoint`: a curve point: a struct of `x`, `y` and `z`, base-field elements,
  standing for the affine point `(x/z, y/z)`, or for the identity when `z` is 0; here `z = 1`, or
  the identity `(0, 1, 0)`, as the public API builds a `ProjectivePoint` from bytes only through
  an affine point
- `other: &ProjectivePoint`: a curve point of the same form as `self`, also with `z = 1` or the
  identity `(0, 1, 0)`
output:
- `return: ProjectivePoint`: `self + other`, normalized to affine coordinates (`to_affine`) and
  written out as its SEC 1 uncompressed bytes, `04`, `x`, `y` (65 bytes), or `00` for the identity,
  after an eight-byte length, since the value cannot leave the machine code
- nothing else is written (SEC 1 v2.0 §2.2.1; model `Points.pointAdd`; standard
  `Standards.SECG.ECC.Curve.add`)
example: `self` = `04 6B … 51 F5` (65 bytes) and `other` = `04 7C … 73 D1` (65 bytes) give `04 5E …
  50 32` (65 bytes)
family: P-256 points and their encodings
type: elliptic-curve group arithmetic, cryptography
source:
- docs: https://docs.rs/primeorder/0.14.0/primeorder/struct.ProjectivePoint.html#method.add
- code: https://docs.rs/crate/primeorder/0.14.0/source/src/projective.rs#101
- standard: https://www.secg.org/sec1-v2.pdf#page=12

Lean:

code and model:
- wrapper: `p256_projective_point_add` (`projectivePointAdd`), which calls `ProjectivePoint::add`
- model: `Points.pointAdd`, applied to the slices `point`, the Rust `self`, then `other`, each its
  SEC 1 or compact bytes

theorem says:
- run: it returns, and the run is unique: the minimum fuel and final state are determined
- result: the output holds the result's length, 8 bytes little-endian, then the result: the bytes of
  `Points.pointAdd`
- memory: the output, the allocator's state, the random source and the stack
- final state: again a supported machine state, with `MachineRamUnitStrideDecodable`
- preserved: RBX, RBP, R12 to R15 and the clear direction flag

call needs (`ValidCall`):
- inputs: the slices are the list after `initial`, in order, their count in RSI; the pointer
  table at RDI and the length table at RDX, each at a non-null address, give each slice's address
  and length, and the slice's bytes are in memory there, at a non-null address
  (`ValidCallWithSlices`, for the slices those addresses give)
- arguments: the slices are the bytes of values of the Rust arguments
  (`projectivePointAdd.arguments`): 2 slices, each a SEC 1 encoding of a curve point or the identity
  the crate decodes (`00`, `02`/`03 || x`, `04 || x || y` or `05 || x`)
- output: RCX is nonzero, the capacity in R8 is at least 8 plus the result's bytes (`outputBytes`),
  and that many bytes at RCX are writable
- heap: `heapBytes` is 0: the call allocates nothing, so the values of R9 and of the heap length,
  the first stack argument, are free
- statics: the entry points' `.bss` is RAM: the allocator's state, 24 bytes at 0x300000
  (`allocatorStateRegion`), and the random source, 16 bytes at 0x300018 (`randomSourceRegion`)
- stack: 4704 bytes below RSP (`projectivePointAdd.minStackBytes`): the extraction gives no
  estimate, so the budget is the deepest returning call path in the disassembly, 4576 bytes, plus
  128 bytes of slack (`Spec/Program/Functions.lean`); constant, since variable-length inputs and
  results live in the caller's buffers and heap and no loop allocates stack; RSP is at least that
  budget, and those bytes and the return address at RSP are RAM
- heap length slot: the first stack argument, 8 bytes above the return address, holds the heap
  length; the stack the call may write (`callStack`) runs from the budget below RSP through that
  slot
- alignment: RSP is 8 more than a multiple of 16
- low 4 GiB: tables, slices, output, stack through the heap length slot and statics each end
  strictly below `userAddressLimit`; nothing bounds R9, as the heap is empty
- return address: below `userAddressLimit` and outside the program
- program: loaded at its link-time addresses, RIP at the entry, the direction flag clear
- separation: output, heap, statics and stack through the heap length slot pairwise disjoint, each
  avoiding the tables, every slice, the program and the page tables
- overlap: the tables and slices may overlap one another
- machine: a supported machine state, with `MachineRamUnitStrideDecodable`: no SMRR range blocks
  memory, memory below `userAddressLimit` is write-back, string instructions step one element at a
  time, and the processor answers the decoder's leading-zero-count query

special:
- the operands have `z = 1` or are the identity `(0, 1, 0)`: the public API builds a
  `ProjectivePoint` from bytes only through affine points (`ProjectivePoint::from(AffinePoint)`);
  general-`z` operands arise only from earlier arithmetic and are not covered, so an `add` right
  only for these operands would meet this theorem
-/
def p256_projective_point_add_writes_sum : Prop :=
  ∀ [bindings : Machine.Bindings] {initial : Machine.RamState}
    {point other : ByteArray}
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hMachine : SupportedIntegerMachineState bindings.processor initial)
    (hCall : ValidCall projectivePointAdd initial [point, other]),
    ∃ (fuel : Nat) (final : Machine.RamState),
      UniqueExecution initial fuel final ∧
      SupportedIntegerMachineState bindings.processor final ∧
      MachineRamUnitStrideDecodable bindings final ∧
      CalleeSavedRegistersUnchanged initial final ∧
      DirectionFlagUnset final ∧
      MemoryWriteFrame initial final
        #v[outputRegion projectivePointAdd initial [point, other], allocatorStateRegion,
          randomSourceRegion, callStack projectivePointAdd initial] ∧
      readOutput projectivePointAdd initial final = .ok (Points.pointAdd #[point, other])

open Classical in
/--
specifies: `Signer::try_sign` for `SigningKey` at `Signature`, `ecdsa-0.17.0/src/signing.rs:185-187`

Rust:
purpose: hash `msg` with SHA-256, then sign the 32-byte digest `e` with ECDSA under the secret `d`
  of `self`: the nonce `k` is RFC 6979's, from HMAC-SHA-256 of `d` and `e`, taking the next
  candidate until `r = x(kG) mod n` and `s = k⁻¹(e + r·d) mod n` are both nonzero
why: generic code over the `signature` crate's `Signer` trait signs a message through it
input:
- `self: &SigningKey`: an ECDSA signing key: a secret scalar `d` in `1..n` and its public point
- `msg: &[u8]`: the message, any length
output:
- `return: Result<Signature>`: when an RFC 6979 candidate nonce gives a signature, `r` and `s` both
  nonzero, `r` then `s` (not made low), each 32 bytes big-endian, written out after an eight-byte
  length; if no candidate ever gives one, the call never returns
- nothing else is written (SEC 1 v2.0 §4.1.3; RFC 6979 §3.2, standard
  `Standards.RFC.DeterministicSigning.Signing.signWithin`; model `Ecdsa.signMessage`, which takes
  §3.2 through §3.6's form `AdditionalData.signWithin` with empty `k'`, its equivalent)
example: `self` = `C9 AF … 67 21` (32 bytes) and `msg` = `sample` give `EF D4 … CD A8` (64 bytes)
family: ECDSA signing and verification
type: signature generation, cryptography
source:
- docs: https://docs.rs/ecdsa/0.17.0/ecdsa/struct.SigningKey.html#impl-Signer%3CSignature%3CC%3E%3E-for-SigningKey%3CC%3E
- code: https://docs.rs/crate/ecdsa/0.17.0/source/src/signing.rs#185
- standard: https://www.secg.org/sec1-v2.pdf#page=50

Lean:

code and model:
- wrapper: `p256_signing_key_try_sign` (`signingKeyTrySign`), which calls `Signer::try_sign` for
  `SigningKey` at `Signature`
- model: `Ecdsa.signMessage`, applied to the slices `signingKey`, the Rust `self`, 32 bytes
  big-endian (`SigningKey::from_bytes`), then `msg`

theorem says:
- run: it never returns when no RFC 6979 candidate ever gives a signature (`Ecdsa.NeverSigns`,
  `NeverReturns`); otherwise it returns, and the run is unique: the minimum fuel and final state are
  determined
- result: the output holds the result's length, 8 bytes little-endian, then the result: the bytes of
  `Ecdsa.signMessage`, the signature the search ends with
- memory: the output, the allocator's state, the random source and the stack
- final state: again a supported machine state, with `MachineRamUnitStrideDecodable`
- preserved: RBX, RBP, R12 to R15 and the clear direction flag

call needs (`ValidCall`):
- inputs: the slices are the list after `initial`, in order, their count in RSI; the pointer
  table at RDI and the length table at RDX, each at a non-null address, give each slice's address
  and length, and the slice's bytes are in memory there, at a non-null address
  (`ValidCallWithSlices`, for the slices those addresses give)
- arguments: the slices are the bytes of values of the Rust arguments
  (`signingKeyTrySign.arguments`): 2 slices: 32 big-endian bytes in `1..n`, then any bytes
- output: RCX is nonzero, the capacity in R8 is at least 8 plus the result's bytes (`outputBytes`),
  and that many bytes at RCX are writable
- heap: `heapBytes` is 0: the call allocates nothing, so the values of R9 and of the heap length,
  the first stack argument, are free
- statics: the entry points' `.bss` is RAM: the allocator's state, 24 bytes at 0x300000
  (`allocatorStateRegion`), and the random source, 16 bytes at 0x300018 (`randomSourceRegion`)
- stack: 5112 bytes below RSP (`signingKeyTrySign.minStackBytes`): the extraction gives no estimate,
  so the budget is the deepest returning call path in the disassembly, 4984 bytes, plus 128 bytes of
  slack (`Spec/Program/Functions.lean`); constant, since variable-length inputs and results live in
  the caller's buffers and heap and no loop allocates stack; RSP is at least that budget, and those
  bytes and the return address at RSP are RAM
- heap length slot: the first stack argument, 8 bytes above the return address, holds the heap
  length; the stack the call may write (`callStack`) runs from the budget below RSP through that
  slot
- alignment: RSP is 8 more than a multiple of 16
- low 4 GiB: tables, slices, output, stack through the heap length slot and statics each end
  strictly below `userAddressLimit`; nothing bounds R9, as the heap is empty
- return address: below `userAddressLimit` and outside the program
- program: loaded at its link-time addresses, RIP at the entry, the direction flag clear
- separation: output, heap, statics and stack through the heap length slot pairwise disjoint, each
  avoiding the tables, every slice, the program and the page tables
- overlap: the tables and slices may overlap one another
- machine: a supported machine state, with `MachineRamUnitStrideDecodable`: no SMRR range blocks
  memory, memory below `userAddressLimit` is write-back, string instructions step one element at a
  time, and the processor answers the decoder's leading-zero-count query

special:
- whether the RFC 6979 search ends (`Ecdsa.NeverSigns`) is not decidable, so the `if` on it is
  decided classically, and the signature it ends with (`Ecdsa.signMessage`) is chosen classically
-/
def p256_signing_key_try_sign_writes_signature_or_never_returns : Prop :=
  ∀ [bindings : Machine.Bindings] {initial : Machine.RamState}
    {signingKey msg : ByteArray}
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hMachine : SupportedIntegerMachineState bindings.processor initial)
    (hCall : ValidCall signingKeyTrySign initial [signingKey, msg]),
    if Ecdsa.NeverSigns #[signingKey, msg] then NeverReturns initial else
    ∃ (fuel : Nat) (final : Machine.RamState),
      UniqueExecution initial fuel final ∧
      SupportedIntegerMachineState bindings.processor final ∧
      MachineRamUnitStrideDecodable bindings final ∧
      CalleeSavedRegistersUnchanged initial final ∧
      DirectionFlagUnset final ∧
      MemoryWriteFrame initial final
        #v[outputRegion signingKeyTrySign initial [signingKey, msg], allocatorStateRegion,
          randomSourceRegion, callStack signingKeyTrySign initial] ∧
      readOutput signingKeyTrySign initial final = .ok (Ecdsa.signMessage #[signingKey, msg])

/--
specifies: `Verifier<Signature>::verify` for `VerifyingKey`, `ecdsa-0.17.0/src/verifying.rs:170-172`

Rust:
purpose: check `signature` `(r, s)` under the public point `Q` of `self` by ECDSA, with `e` the
  SHA-256 of `msg`: with `w = s⁻¹ mod n`, the point `(e·w)G + (r·w)Q` is not the identity and its
  `x` mod `n` is `r`; a high `s` is accepted
why: generic code over the `signature` crate's `Verifier` trait checks a signature on a message
  through it
input:
- `self: &VerifyingKey`: an ECDSA verifying key: a curve point other than the identity
- `msg: &[u8]`: the message, any length
- `signature: &Signature`: an ECDSA signature: `r` and `s`, each in `1..n`
output:
- `status: u32`: 0 if `signature` is a valid ECDSA signature of the SHA-256 of `msg` under `self`; 1
  if it is not, the crate's error
- `return: Result<()>`: on 0 (a valid signature), `Ok(())`, which holds no bytes, so the wrapper
  writes only the eight-byte length 0; on 1 (an invalid one), nothing
- nothing else is written (SEC 1 v2.0 §4.1.4; model `Ecdsa.verifyMessage`; standard
  `Standards.SECG.ECC.ECDSA.verify`)
example: `self` = `04 60 … 22 99` (65 bytes), `signature` = `EF D4 … CD A8` (64 bytes) and `msg` =
  `sample` give status 0 and no bytes; `self` = `04 60 … 22 99` (65 bytes), `signature` = `EF D4 …
  CD A8` (64 bytes) and `msg` = `wrong` give status 1
family: ECDSA signing and verification
type: signature verification, cryptography
source:
- docs: https://docs.rs/ecdsa/0.17.0/ecdsa/struct.VerifyingKey.html#impl-Verifier%3CSignature%3CC%3E%3E-for-VerifyingKey%3CC%3E
- code: https://docs.rs/crate/ecdsa/0.17.0/source/src/verifying.rs#170
- standard: https://www.secg.org/sec1-v2.pdf#page=52

Lean:

code and model:
- wrapper: `p256_verifying_key_verify` (`verifyingKeyVerify`), which calls
  `Verifier<Signature>::verify` for `VerifyingKey`
- model: `Ecdsa.verifyMessage`, applied to the slices `verifyingKey`, the Rust `self`, 65 bytes,
  uncompressed SEC 1 (`VerifyingKey::from_sec1_bytes`), then `signature`, `r` then `s`, 64 bytes
  (`Signature::from_slice`), then `msg`

theorem says:
- run: it returns, and the run is unique: the minimum fuel and final state are determined
- accepted: EAX is 0 and the output holds the result's length, 8 bytes little-endian, then the
  result: the bytes of `Ecdsa.verifyMessage`
- rejected: EAX is 1 (`invalidSignatureStatus`), the model's failure (`Ecdsa.verifyMessage` gives
  `none`), and nothing is written to the output
- memory: on success the output, the allocator's state, the random source and the stack; on
  failure the allocator's state, the random source and the stack
- final state: again a supported machine state, with `MachineRamUnitStrideDecodable`
- preserved: RBX, RBP, R12 to R15 and the clear direction flag

call needs (`ValidCall`):
- inputs: the slices are the list after `initial`, in order, their count in RSI; the pointer
  table at RDI and the length table at RDX, each at a non-null address, give each slice's address
  and length, and the slice's bytes are in memory there, at a non-null address
  (`ValidCallWithSlices`, for the slices those addresses give)
- arguments: the slices are the bytes of values of the Rust arguments
  (`verifyingKeyVerify.arguments`): 3 slices: a 65-byte uncompressed SEC 1 encoding `04 || x || y`
  of a curve point, then 64 bytes, `r` then `s`, each big-endian in `1..n`, then any bytes
- output: RCX is nonzero; on a call the function accepts (`verifyingKeyVerify.accepts`), the
  capacity in R8 is at least 8 plus the result's bytes (`outputBytes`) and that many bytes at RCX
  are writable; a rejected call writes nothing there and needs only the nonzero pointer
- heap: `heapBytes` is 0: the call allocates nothing, so the values of R9 and of the heap length,
  the first stack argument, are free
- statics: the entry points' `.bss` is RAM: the allocator's state, 24 bytes at 0x300000
  (`allocatorStateRegion`), and the random source, 16 bytes at 0x300018 (`randomSourceRegion`)
- stack: 10280 bytes below RSP (`verifyingKeyVerify.minStackBytes`): the extraction gives no
  estimate, so the budget is the deepest returning call path in the disassembly, 10152 bytes, plus
  128 bytes of slack (`Spec/Program/Functions.lean`); constant, since variable-length inputs and
  results live in the caller's buffers and heap and no loop allocates stack; RSP is at least that
  budget, and those bytes and the return address at RSP are RAM
- heap length slot: the first stack argument, 8 bytes above the return address, holds the heap
  length; the stack the call may write (`callStack`) runs from the budget below RSP through that
  slot
- alignment: RSP is 8 more than a multiple of 16
- low 4 GiB: tables, slices, output (on an accepted call), stack through the heap length slot and
  statics each end strictly below `userAddressLimit`; nothing bounds R9, as the heap is empty
- return address: below `userAddressLimit` and outside the program
- program: loaded at its link-time addresses, RIP at the entry, the direction flag clear
- separation: heap, statics and stack through the heap length slot pairwise disjoint, each avoiding
  the tables, every slice, the program and the page tables; on an accepted call the output too,
  apart from all of them
- overlap: the tables and slices may overlap one another
- machine: a supported machine state, with `MachineRamUnitStrideDecodable`: no SMRR range blocks
  memory, memory below `userAddressLimit` is write-back, string instructions step one element at a
  time, and the processor answers the decoder's leading-zero-count query
-/
def p256_verifying_key_verify_accepts_signature_or_rejects_signature : Prop :=
  ∀ [bindings : Machine.Bindings] {initial : Machine.RamState}
    {verifyingKey signature msg : ByteArray}
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hMachine : SupportedIntegerMachineState bindings.processor initial)
    (hCall : ValidCall verifyingKeyVerify initial [verifyingKey, signature, msg]),
    ∃ (fuel : Nat) (final : Machine.RamState),
      UniqueExecution initial fuel final ∧
      SupportedIntegerMachineState bindings.processor final ∧
      MachineRamUnitStrideDecodable bindings final ∧
      CalleeSavedRegistersUnchanged initial final ∧
      DirectionFlagUnset final ∧
      match Ecdsa.verifyMessage #[verifyingKey, signature, msg] with
      | some result =>
        SuccessfulStatus final ∧
        MemoryWriteFrame initial final
          #v[outputRegion verifyingKeyVerify initial [verifyingKey, signature, msg],
            allocatorStateRegion, randomSourceRegion, callStack verifyingKeyVerify initial] ∧
        readOutput verifyingKeyVerify initial final = .ok result
      | none =>
        FailureStatus final invalidSignatureStatus ∧
        MemoryWriteFrame initial final
          #v[allocatorStateRegion, randomSourceRegion, callStack verifyingKeyVerify initial]

/--
specifies: `VerifyingKey::recover_from_msg`, `ecdsa-0.17.0/src/recovery.rs:320-329`

Rust:
purpose: recover the signer's public key from `signature` `(r, s)` and `recovery_id`, with `e` the
  SHA-256 of `msg`: `R` is the point whose `x` is `r`, plus `n` when `recovery_id` says `x` was
  reduced, and whose `y` has the parity `recovery_id` gives; the key is `Q = r⁻¹(s·R − e·G)`, the
  one candidate of SEC 1's recovery that `recovery_id` names; SEC 1 keeps a candidate only once it
  is authenticated by other means, such as a certificate, which the crate leaves to the caller;
  `Q` always verifies `signature` on `msg`
why: a protocol that sends a message and its signature with a recovery ID instead of the public key,
  as Ethereum typically does, gets the signer's key from them
input:
- `msg: &[u8]`: the message, any length
- `signature: &Signature`: an ECDSA signature: `r` and `s`, each in `1..n`
- `recovery_id: RecoveryId`: a recovery ID: two bits, whether `y` of `R` is odd and whether `x` of
  `R` was reduced mod `n`
output:
- `status: u32`: 0 if that `x` is below `p`, a point `R` with it and that parity is on the curve,
  and `Q` is not the identity; 1 otherwise, the crate's error
- `return: Result<VerifyingKey>`: on 0, `Q` uncompressed: `04`, then `x` and `y`, each 32 bytes
  big-endian, 65 bytes, written out after an eight-byte length; on 1, nothing
- nothing else is written (SEC 1 v2.0 §4.1.6; model `Ecdsa.recoverFromMessage`, which takes the
  crate's steps; standard `Standards.SECG.ECC.PublicKeyRecovery.recoveryCandidate`, which the tests
  compare with it)
example: `signature` = `EF D4 … CD A8` (64 bytes), `recovery_id` = `00` and `msg` = `sample` give
  status 0 and `04 60 … 22 99` (65 bytes); `signature` = `EF D4 … CD A8` (64 bytes), `recovery_id` =
  `02` and `msg` = `sample` give status 1
family: ECDSA signing and verification
type: public-key recovery, cryptography
source:
- docs: https://docs.rs/ecdsa/0.17.0/ecdsa/struct.VerifyingKey.html#method.recover_from_msg
- code: https://docs.rs/crate/ecdsa/0.17.0/source/src/recovery.rs#320
- standard: https://www.secg.org/sec1-v2.pdf#page=53

Lean:

code and model:
- wrapper: `p256_verifying_key_recover_from_msg` (`verifyingKeyRecoverFromMsg`), which calls
  `VerifyingKey::recover_from_msg`
- model: `Ecdsa.recoverFromMessage`, applied to the slices `signature`, `r` then `s`, 64 bytes
  (`Signature::from_slice`), then `recoveryId`, the Rust `recovery_id`, one byte
  (`RecoveryId::from_byte`), then `msg`

theorem says:
- run: it returns, and the run is unique: the minimum fuel and final state are determined
- accepted: EAX is 0 and the output holds the result's length, 8 bytes little-endian, then the
  result: the bytes of `Ecdsa.recoverFromMessage`
- rejected: EAX is 1 (`recoveryErrorStatus`), the model's failure (`Ecdsa.recoverFromMessage` gives
  `none`), and nothing is written to the output
- memory: on success the output, the allocator's state, the random source and the stack; on
  failure the allocator's state, the random source and the stack
- final state: again a supported machine state, with `MachineRamUnitStrideDecodable`
- preserved: RBX, RBP, R12 to R15 and the clear direction flag

call needs (`ValidCall`):
- inputs: the slices are the list after `initial`, in order, their count in RSI; the pointer
  table at RDI and the length table at RDX, each at a non-null address, give each slice's address
  and length, and the slice's bytes are in memory there, at a non-null address
  (`ValidCallWithSlices`, for the slices those addresses give)
- arguments: the slices are the bytes of values of the Rust arguments
  (`verifyingKeyRecoverFromMsg.arguments`): 3 slices: 64 bytes, `r` then `s`, each big-endian in
  `1..n`, then one byte 0 to 3, then any bytes
- output: RCX is nonzero; on a call the function accepts (`verifyingKeyRecoverFromMsg.accepts`), the
  capacity in R8 is at least 8 plus the result's bytes (`outputBytes`) and that many bytes at RCX
  are writable; a rejected call writes nothing there and needs only the nonzero pointer
- heap: `heapBytes` is 0: the call allocates nothing, so the values of R9 and of the heap length,
  the first stack argument, are free
- statics: the entry points' `.bss` is RAM: the allocator's state, 24 bytes at 0x300000
  (`allocatorStateRegion`), and the random source, 16 bytes at 0x300018 (`randomSourceRegion`)
- stack: 10504 bytes below RSP (`verifyingKeyRecoverFromMsg.minStackBytes`): the extraction gives
  no estimate, so the budget is the deepest returning call path in the disassembly, 10376 bytes, plus
  128 bytes of slack (`Spec/Program/Functions.lean`); constant, since variable-length inputs and
  results live in the caller's buffers and heap and no loop allocates stack; RSP is at least that
  budget, and those bytes and the return address at RSP are RAM
- heap length slot: the first stack argument, 8 bytes above the return address, holds the heap
  length; the stack the call may write (`callStack`) runs from the budget below RSP through that
  slot
- alignment: RSP is 8 more than a multiple of 16
- low 4 GiB: tables, slices, output (on an accepted call), stack through the heap length slot and
  statics each end strictly below `userAddressLimit`; nothing bounds R9, as the heap is empty
- return address: below `userAddressLimit` and outside the program
- program: loaded at its link-time addresses, RIP at the entry, the direction flag clear
- separation: heap, statics and stack through the heap length slot pairwise disjoint, each avoiding
  the tables, every slice, the program and the page tables; on an accepted call the output too,
  apart from all of them
- overlap: the tables and slices may overlap one another
- machine: a supported machine state, with `MachineRamUnitStrideDecodable`: no SMRR range blocks
  memory, memory below `userAddressLimit` is write-back, string instructions step one element at a
  time, and the processor answers the decoder's leading-zero-count query
-/
def p256_verifying_key_recover_from_msg_writes_recovered_key_or_rejects_signature : Prop :=
  ∀ [bindings : Machine.Bindings] {initial : Machine.RamState}
    {signature recoveryId msg : ByteArray}
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hMachine : SupportedIntegerMachineState bindings.processor initial)
    (hCall : ValidCall verifyingKeyRecoverFromMsg initial [signature, recoveryId, msg]),
    ∃ (fuel : Nat) (final : Machine.RamState),
      UniqueExecution initial fuel final ∧
      SupportedIntegerMachineState bindings.processor final ∧
      MachineRamUnitStrideDecodable bindings final ∧
      CalleeSavedRegistersUnchanged initial final ∧
      DirectionFlagUnset final ∧
      match Ecdsa.recoverFromMessage #[signature, recoveryId, msg] with
      | some result =>
        SuccessfulStatus final ∧
        MemoryWriteFrame initial final
          #v[outputRegion verifyingKeyRecoverFromMsg initial [signature, recoveryId, msg],
            allocatorStateRegion, randomSourceRegion,
            callStack verifyingKeyRecoverFromMsg initial] ∧
        readOutput verifyingKeyRecoverFromMsg initial final = .ok result
      | none =>
        FailureStatus final recoveryErrorStatus ∧
        MemoryWriteFrame initial final
          #v[allocatorStateRegion, randomSourceRegion,
            callStack verifyingKeyRecoverFromMsg initial]

/--
specifies: `Signature::from_der`, `ecdsa-0.17.0/src/lib.rs:223-229`

Rust:
purpose: decode `bytes` as the DER `SEQUENCE` of two `INTEGER`s `r` and `s`, and accept them only if
  both are in `1..n`
why: X.509 certificates, TLS and CMS carry ECDSA signatures as DER, which a verifier turns into the
  fixed type
input:
- `bytes: &[u8]`: the DER encoding, any length
output:
- `status: u32`: 0 if `bytes` is exactly the DER `SEQUENCE` of two `INTEGER`s `r` and `s`, both in
  `1..n`; 1 otherwise, the crate's error
- `return: Result<Signature>`: on 0, `r` then `s`, each 32 bytes big-endian, written out after an
  eight-byte length; on 1, nothing
- nothing else is written (RFC 5912 §6, `ECDSA-Sig-Value`, in X.690 DER; model
  `Ecdsa.signatureFromDer`; standard `Standards.ITU.X690.decodeOctets?`)
example: `bytes` = `30 46 … CD A8` (72 bytes) gives status 0 and `EF D4 … CD A8` (64 bytes); `bytes`
  = `30 06 02 01 00 02 01 01` (8 bytes, `r = 0`) gives status 1
family: ECDSA signature types
type: parsing helper, no cryptography
source:
- docs: https://docs.rs/ecdsa/0.17.0/ecdsa/struct.Signature.html#method.from_der
- code: https://docs.rs/crate/ecdsa/0.17.0/source/src/lib.rs#223
- standard: https://www.rfc-editor.org/rfc/rfc5912#section-6

Lean:

code and model:
- wrapper: `p256_signature_from_der` (`signatureFromDer`), which calls `Signature::from_der`
- model: `Ecdsa.signatureFromDer`, applied to the one slice `bytes`, any length

theorem says:
- run: it returns, and the run is unique: the minimum fuel and final state are determined
- accepted: EAX is 0 and the output holds the result's length, 8 bytes little-endian, then the
  result: the bytes of `Ecdsa.signatureFromDer`
- rejected: EAX is 1 (`invalidDerSignatureStatus`), the model's failure (`Ecdsa.signatureFromDer`
  gives `none`), and nothing is written to the output
- memory: on success the output, the allocator's state, the random source and the stack; on
  failure the allocator's state, the random source and the stack
- final state: again a supported machine state, with `MachineRamUnitStrideDecodable`
- preserved: RBX, RBP, R12 to R15 and the clear direction flag

call needs (`ValidCall`):
- inputs: the slices are the list after `initial`, in order, their count in RSI; the pointer
  table at RDI and the length table at RDX, each at a non-null address, give each slice's address
  and length, and the slice's bytes are in memory there, at a non-null address
  (`ValidCallWithSlices`, for the slices those addresses give)
- arguments: the slices are the bytes of values of the Rust arguments
  (`signatureFromDer.arguments`): one slice, any bytes
- output: RCX is nonzero; on a call the function accepts (`signatureFromDer.accepts`), the capacity
  in R8 is at least 8 plus the result's bytes (`outputBytes`) and that many bytes at RCX are
  writable; a rejected call writes nothing there and needs only the nonzero pointer
- heap: `heapBytes` is 0: the call allocates nothing, so the values of R9 and of the heap length,
  the first stack argument, are free
- statics: the entry points' `.bss` is RAM: the allocator's state, 24 bytes at 0x300000
  (`allocatorStateRegion`), and the random source, 16 bytes at 0x300018 (`randomSourceRegion`)
- stack: 1648 bytes below RSP (`signatureFromDer.minStackBytes`): the extraction gives no estimate,
  so the budget is the deepest returning call path in the disassembly, 1520 bytes, plus 128 bytes of
  slack (`Spec/Program/Functions.lean`); constant, since variable-length inputs and results live in
  the caller's buffers and heap and no loop allocates stack; RSP is at least that budget, and those
  bytes and the return address at RSP are RAM
- heap length slot: the first stack argument, 8 bytes above the return address, holds the heap
  length; the stack the call may write (`callStack`) runs from the budget below RSP through that
  slot
- alignment: RSP is 8 more than a multiple of 16
- low 4 GiB: tables, slices, output (on an accepted call), stack through the heap length slot and
  statics each end strictly below `userAddressLimit`; nothing bounds R9, as the heap is empty
- return address: below `userAddressLimit` and outside the program
- program: loaded at its link-time addresses, RIP at the entry, the direction flag clear
- separation: heap, statics and stack through the heap length slot pairwise disjoint, each avoiding
  the tables, every slice, the program and the page tables; on an accepted call the output too,
  apart from all of them
- overlap: the tables and slices may overlap one another
- machine: a supported machine state, with `MachineRamUnitStrideDecodable`: no SMRR range blocks
  memory, memory below `userAddressLimit` is write-back, string instructions step one element at a
  time, and the processor answers the decoder's leading-zero-count query
-/
def p256_signature_from_der_writes_signature_or_rejects_der : Prop :=
  ∀ [bindings : Machine.Bindings] {initial : Machine.RamState}
    {bytes : ByteArray}
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hMachine : SupportedIntegerMachineState bindings.processor initial)
    (hCall : ValidCall signatureFromDer initial [bytes]),
    ∃ (fuel : Nat) (final : Machine.RamState),
      UniqueExecution initial fuel final ∧
      SupportedIntegerMachineState bindings.processor final ∧
      MachineRamUnitStrideDecodable bindings final ∧
      CalleeSavedRegistersUnchanged initial final ∧
      DirectionFlagUnset final ∧
      match Ecdsa.signatureFromDer #[bytes] with
      | some result =>
        SuccessfulStatus final ∧
        MemoryWriteFrame initial final
          #v[outputRegion signatureFromDer initial [bytes], allocatorStateRegion,
            randomSourceRegion, callStack signatureFromDer initial] ∧
        readOutput signatureFromDer initial final = .ok result
      | none =>
        FailureStatus final invalidDerSignatureStatus ∧
        MemoryWriteFrame initial final
          #v[allocatorStateRegion, randomSourceRegion, callStack signatureFromDer initial]

/--
specifies: `Signature::from_slice`, `ecdsa-0.17.0/src/lib.rs:212-216`

Rust:
purpose: check that `slice` is 64 bytes, split it into `r`, the first 32, and `s`, the last 32,
  read each big-endian, and accept them only if both are in `1..n`
why: a signature typically arrives as raw bytes, `r` then `s`, which a verifier turns into the
  fixed type before checking it with `verify`
input:
- `slice: &[u8]`: the signature, `r` (32 bytes) then `s` (32 bytes), each big-endian
output:
- `status: u32`: 0 if `slice` is 64 bytes and its halves `r` and `s`, read big-endian, are both in
  `1..n`; 1 otherwise (another length, `r` or `s` zero, or `r` or `s` at least `n`), the crate's
  error
- `return: Result<Signature>`: on 0, `r` then `s`, each 32 bytes big-endian, written out after an
  eight-byte length, which gives `slice` back unchanged; on 1, nothing
- nothing else is written (SEC 1 v2.0 §2.3.8 to read `r` and `s`, §4.1.4 step 1 for their range;
  model `Ecdsa.signatureFromSlice`; standard `Standards.SECG.ECC.Keys.decodeSecret`)
example: `slice` = `EF D4 … 37 16 F7 CB … CD A8` (64 bytes, RFC 6979 A.2.5) gives status 0 and
  `EF D4 … 37 16 F7 CB … CD A8` (64 bytes); `EF D4 … 37 16 00 … 00` (64 bytes, `s = 0`) gives
  status 1, and so does `EF D4 … CD` (63 bytes)
family: ECDSA signature types
type: parsing helper, no cryptography
source:
- docs: https://docs.rs/ecdsa/0.17.0/ecdsa/struct.Signature.html#method.from_slice
- code: https://docs.rs/crate/ecdsa/0.17.0/source/src/lib.rs#212
- standard: https://www.secg.org/sec1-v2.pdf#page=52

Lean:

code and model:
- wrapper: `p256_signature_from_slice` (`signatureFromSlice`), which calls `Signature::from_slice`
- model: `Ecdsa.signatureFromSlice`, applied to the one slice `bytes`, the Rust `slice`, any
  length; it reads `r || s` with `Ecdsa.decodeSignature`, the same model as every signature
  argument of the other entry points

theorem says:
- run: it returns, and the run is unique: the minimum fuel and final state are determined
- accepted: EAX is 0 and the output holds the result's length, 8 bytes little-endian, then the
  result: the bytes of `Ecdsa.signatureFromSlice`
- rejected: EAX is 1 (`invalidSignatureBytesStatus`), the model's failure
  (`Ecdsa.signatureFromSlice` gives `none`), and nothing is written to the output
- memory: on success the output, the allocator's state, the random source and the stack; on
  failure the allocator's state, the random source and the stack
- final state: again a supported machine state, with `MachineRamUnitStrideDecodable`
- preserved: RBX, RBP, R12 to R15 and the clear direction flag

call needs (`ValidCall`):
- inputs: the slices are the list after `initial`, in order, their count in RSI; the pointer
  table at RDI and the length table at RDX, each at a non-null address, give each slice's address
  and length, and the slice's bytes are in memory there, at a non-null address
  (`ValidCallWithSlices`, for the slices those addresses give)
- arguments: the slices are the bytes of values of the Rust arguments
  (`signatureFromSlice.arguments`): one slice, any bytes
- output: RCX is nonzero; on a call the function accepts (`signatureFromSlice.accepts`), the
  capacity in R8 is at least 8 plus the result's bytes (`outputBytes`) and that many bytes at RCX
  are writable; a rejected call writes nothing there and needs only the nonzero pointer
- heap: `heapBytes` is 0: the call allocates nothing, so the values of R9 and of the heap length,
  the first stack argument, are free
- statics: the entry points' `.bss` is RAM: the allocator's state, 24 bytes at 0x300000
  (`allocatorStateRegion`), and the random source, 16 bytes at 0x300018 (`randomSourceRegion`)
- stack: 656 bytes below RSP (`signatureFromSlice.minStackBytes`): the extraction gives no
  estimate, so the budget is the deepest returning call path in the disassembly, 528 bytes, plus
  128 bytes of slack (`Spec/Program/Functions.lean`); constant, since variable-length inputs and
  results live in the caller's buffers and heap and no loop allocates stack; RSP is at least that
  budget, and those bytes and the return address at RSP are RAM
- heap length slot: the first stack argument, 8 bytes above the return address, holds the heap
  length; the stack the call may write (`callStack`) runs from the budget below RSP through that
  slot
- alignment: RSP is 8 more than a multiple of 16
- low 4 GiB: tables, slices, output (on an accepted call), stack through the heap length slot and
  statics each end strictly below `userAddressLimit`; nothing bounds R9, as the heap is empty
- return address: below `userAddressLimit` and outside the program
- program: loaded at its link-time addresses, RIP at the entry, the direction flag clear
- separation: heap, statics and stack through the heap length slot pairwise disjoint, each avoiding
  the tables, every slice, the program and the page tables; on an accepted call the output too,
  apart from all of them
- overlap: the tables and slices may overlap one another
- machine: a supported machine state, with `MachineRamUnitStrideDecodable`: no SMRR range blocks
  memory, memory below `userAddressLimit` is write-back, string instructions step one element at a
  time, and the processor answers the decoder's leading-zero-count query
-/
def p256_signature_from_slice_writes_signature_or_rejects_bytes : Prop :=
  ∀ [bindings : Machine.Bindings] {initial : Machine.RamState}
    {bytes : ByteArray}
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hMachine : SupportedIntegerMachineState bindings.processor initial)
    (hCall : ValidCall signatureFromSlice initial [bytes]),
    ∃ (fuel : Nat) (final : Machine.RamState),
      UniqueExecution initial fuel final ∧
      SupportedIntegerMachineState bindings.processor final ∧
      MachineRamUnitStrideDecodable bindings final ∧
      CalleeSavedRegistersUnchanged initial final ∧
      DirectionFlagUnset final ∧
      match Ecdsa.signatureFromSlice #[bytes] with
      | some result =>
        SuccessfulStatus final ∧
        MemoryWriteFrame initial final
          #v[outputRegion signatureFromSlice initial [bytes], allocatorStateRegion,
            randomSourceRegion, callStack signatureFromSlice initial] ∧
        readOutput signatureFromSlice initial final = .ok result
      | none =>
        FailureStatus final invalidSignatureBytesStatus ∧
        MemoryWriteFrame initial final
          #v[allocatorStateRegion, randomSourceRegion, callStack signatureFromSlice initial]

/--
specifies: `Generate::generate_from_rng` for `SigningKey`, `crypto-common-0.2.2/src/generate.rs:17-20`,
  calling `try_generate_from_rng`, `ecdsa-0.17.0/src/signing.rs:134-138`

Rust:
purpose: draw an ECDSA signing key from `rng`, as `try_generate_from_rng` does for a generator that
  cannot fail: read 32 bytes at a time as a big-endian integer, keep the first `d` in `1..n` as the
  secret scalar, and compute its verifying key, the public point `dG`, the base point `G`
  multiplied by `d`
why: an ECDSA key pair is created by drawing its secret scalar at random, from the caller's own
  generator
input:
- `rng: &mut R`: the caller's random generator, which cannot fail: the wrapper serves it the
  caller's random bytes in order through `UnwrapErr`, which panics if they run out
output:
- `return: SigningKey`: a struct of two fields, the secret scalar `d`, the first 32-byte block that,
  read big-endian, is in `1..n`, and the verifying key `dG`; written out, since the value cannot
  leave the machine code, as `d`'s same 32 bytes (`to_bytes`), then `dG` uncompressed,
  `04 || x || y` (65 bytes, `verifying_key().to_sec1_point(false)`), after an eight-byte length
- nothing else is written (SEC 1 v2.0 §3.2.1; model `Generate.generatedSigningKey`; standard
  `Standards.SECG.ECC.Keys.decodeSecret` for `d`, `Standards.SECG.ECC.Curve.scalarMul` for `dG`)
example: `rng` = 32 zero bytes then `00 … 01` (32 bytes) gives `00 … 01` (32 bytes) then
  `04 6B 17 … 51 F5` (65 bytes), the base point `G`; `rng` = 32 zero bytes then `C9 AF … 67 21` (32
  bytes, RFC 6979 §A.2.5's key) gives `C9 AF … 67 21` then `04 60 FE … 22 99` (65 bytes), that
  key's public key
family: random generation
type: random generation, cryptography
source:
- docs: https://docs.rs/ecdsa/0.17.0/ecdsa/struct.SigningKey.html#method.generate_from_rng
- code: https://docs.rs/crate/crypto-common/0.2.2/source/src/generate.rs#17
- standard: https://www.secg.org/sec1-v2.pdf#page=29

Lean:

code and model:
- wrapper: `p256_signing_key_generate_from_rng` (`signingKeyGenerateFromRng`), which calls
  `SigningKey::generate_from_rng` with a generator serving the caller's bytes (`ByteRng`, through
  `UnwrapErr`) and writes the key's `to_bytes`, then its `verifying_key().to_sec1_point(false)`
- model: `Generate.generatedSigningKey`, applied to the one slice `randomBytes`, the random bytes
  `rng` serves, any length: the scalar `Generate.generatedNonZeroScalar` draws, then its public key
  `Keys.publicKeyOfSecret`, the model of `SecretKey::public_key`

theorem says:
- run: it returns, and the run is unique: the minimum fuel and final state are determined
- result: the output holds the result's length, 8 bytes little-endian, then the result: the bytes of
  `Generate.generatedSigningKey`, 97 in all
- memory: the output, the allocator's state, the random source and the stack
- final state: again a supported machine state, with `MachineRamUnitStrideDecodable`
- preserved: RBX, RBP, R12 to R15 and the clear direction flag

call needs (`ValidCall`):
- inputs: the slices are the list after `initial`, in order, their count in RSI; the pointer
  table at RDI and the length table at RDX, each at a non-null address, give each slice's address
  and length, and the slice's bytes are in memory there, at a non-null address
  (`ValidCallWithSlices`, for the slices those addresses give)
- arguments: the slices are the bytes of values of the Rust arguments
  (`signingKeyGenerateFromRng.arguments`): one slice, the random bytes, which reach a 32-byte block
  that, read big-endian, is in `1..n` (`Ecdh.hasRandomNonZeroScalar`), so the generator never runs
  out
- output: RCX is nonzero, the capacity in R8 is at least 8 plus the result's bytes (`outputBytes`),
  and that many bytes at RCX are writable
- heap: `heapBytes` is 0: the call allocates nothing, so the values of R9 and of the heap length,
  the first stack argument, are free
- statics: the entry points' `.bss` is RAM: the allocator's state, 24 bytes at 0x300000
  (`allocatorStateRegion`), and the random source, 16 bytes at 0x300018 (`randomSourceRegion`)
- stack: 4024 bytes below RSP (`signingKeyGenerateFromRng.minStackBytes`): the extraction gives no
  estimate, so the budget is the deepest returning call path in the disassembly, 3896 bytes, plus
  128 bytes of slack (`Spec/Program/Functions.lean`); constant, since variable-length inputs and
  results live in the caller's buffers and heap and no loop allocates stack; RSP is at least that
  budget, and those bytes and the return address at RSP are RAM
- heap length slot: the first stack argument, 8 bytes above the return address, holds the heap
  length; the stack the call may write (`callStack`) runs from the budget below RSP through that
  slot
- alignment: RSP is 8 more than a multiple of 16
- low 4 GiB: tables, slices, output, stack through the heap length slot and statics each end
  strictly below `userAddressLimit`; nothing bounds R9, as the heap is empty
- return address: below `userAddressLimit` and outside the program
- program: loaded at its link-time addresses, RIP at the entry, the direction flag clear
- separation: output, heap, statics and stack through the heap length slot pairwise disjoint, each
  avoiding the tables, every slice, the program and the page tables
- overlap: the tables and slices may overlap one another
- machine: a supported machine state, with `MachineRamUnitStrideDecodable`: no SMRR range blocks
  memory, memory below `userAddressLimit` is write-back, string instructions step one element at a
  time, and the processor answers the decoder's leading-zero-count query

special:
- the caller's random bytes stand for a generator that never runs out, so a call whose bytes would
  run out is outside `ValidCall` (`signingKeyGenerateFromRng.arguments`)
- the whole `SigningKey` is claimed: a call that stored a wrong verifying key beside the right
  scalar would contradict the theorem
- `SigningKey::random`, deprecated since ecdsa 0.17.0, only forwards to this function and has no
  theorem of its own
-/
def p256_signing_key_generate_from_rng_writes_signing_key : Prop :=
  ∀ [bindings : Machine.Bindings] {initial : Machine.RamState}
    {randomBytes : ByteArray}
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hMachine : SupportedIntegerMachineState bindings.processor initial)
    (hCall : ValidCall signingKeyGenerateFromRng initial [randomBytes]),
    ∃ (fuel : Nat) (final : Machine.RamState),
      UniqueExecution initial fuel final ∧
      SupportedIntegerMachineState bindings.processor final ∧
      MachineRamUnitStrideDecodable bindings final ∧
      CalleeSavedRegistersUnchanged initial final ∧
      DirectionFlagUnset final ∧
      MemoryWriteFrame initial final
        #v[outputRegion signingKeyGenerateFromRng initial [randomBytes], allocatorStateRegion,
          randomSourceRegion, callStack signingKeyGenerateFromRng initial] ∧
      readOutput signingKeyGenerateFromRng initial final =
        .ok (Generate.generatedSigningKey #[randomBytes])

/--
specifies: `ecdh::diffie_hellman`, `elliptic-curve-0.14.3/src/ecdh.rs:61-71`

Rust:
purpose: multiply the point `public_key` by the scalar `secret_key` and return the x-coordinate of
  the product: raw ECDH, with no key derivation. For the identity as `public_key` it returns 32 zero
  bytes, the x-coordinate p256 stores for the identity, where SEC 1 §3.3.1 outputs "invalid"; its
  docs do not say so
why: a protocol that needs a static secret scalar in an ECDH exchange computes the shared secret
  from it; the crate recommends `EphemeralSecret` otherwise
input:
- `secret_key: NonZeroScalar`: the secret scalar `d`, in `1..n`, passed by value or by reference
  (any `impl Borrow<NonZeroScalar>`)
- `public_key: AffinePoint`: the other party's point, any curve point, the identity included, passed
  by value or by reference (any `impl Borrow<AffinePoint>`)
output:
- `return: SharedSecret`: the x-coordinate of `secret_key · public_key`, 32 bytes big-endian
  (`raw_secret_bytes`), or 32 zero bytes when `public_key` is the identity, after an
  eight-byte length
- nothing else is written (SEC 1 v2.0 §3.3.1; model `Ecdh.diffieHellman`, through `Ecdh.sharedX`;
  standard `Standards.SECG.ECC.Curve.scalarMul`; SEC 1's `Keys.sharedSecret`, which the model does
  not call, gives `none`, "invalid", where the model gives zeros for the identity)
example: `secret_key` = `00 … 01` (32 bytes) and `public_key` = `04 6B 17 … 51 F5` (65 bytes), the
  base point `G`, give `6B 17 … C2 96` (32 bytes), the `x` of `G`; `public_key` = `00` gives 32 zero
  bytes
family: ECDH key agreement
type: key agreement, cryptography
source:
- docs: https://docs.rs/elliptic-curve/0.14.3/elliptic_curve/ecdh/fn.diffie_hellman.html
- code: https://docs.rs/crate/elliptic-curve/0.14.3/source/src/ecdh.rs#61
- standard: https://www.secg.org/sec1-v2.pdf#page=33

Lean:

code and model:
- wrapper: `p256_ecdh_diffie_hellman` (`ecdhDiffieHellman`), which calls `ecdh::diffie_hellman` at
  `NistP256`
- model: `Ecdh.diffieHellman`, applied to the slices `secretKey`, the Rust `secret_key`, 32 bytes
  big-endian, then `publicKey`, the Rust `public_key`, its SEC 1 or compact bytes, decoded by
  `Sec1Point::from_bytes` and `AffinePoint::from_sec1_point`

theorem says:
- run: it returns, and the run is unique: the minimum fuel and final state are determined
- result: the output holds the result's length, 8 bytes little-endian, then the result: the bytes of
  `Ecdh.diffieHellman`
- memory: the output, the allocator's state, the random source and the stack
- final state: again a supported machine state, with `MachineRamUnitStrideDecodable`
- preserved: RBX, RBP, R12 to R15 and the clear direction flag

call needs (`ValidCall`):
- inputs: the slices are the list after `initial`, in order, their count in RSI; the pointer
  table at RDI and the length table at RDX, each at a non-null address, give each slice's address
  and length, and the slice's bytes are in memory there, at a non-null address
  (`ValidCallWithSlices`, for the slices those addresses give)
- arguments: the slices are the bytes of values of the Rust arguments
  (`ecdhDiffieHellman.arguments`): 2 slices: 32 big-endian bytes in `1..n`, then a SEC 1 encoding of
  a curve point or the identity the crate decodes (`00`, `02`/`03 || x`, `04 || x || y` or `05 ||
  x`)
- output: RCX is nonzero, the capacity in R8 is at least 8 plus the result's bytes (`outputBytes`),
  and that many bytes at RCX are writable
- heap: `heapBytes` is 0: the call allocates nothing, so the values of R9 and of the heap length,
  the first stack argument, are free
- statics: the entry points' `.bss` is RAM: the allocator's state, 24 bytes at 0x300000
  (`allocatorStateRegion`), and the random source, 16 bytes at 0x300018 (`randomSourceRegion`)
- stack: 4104 bytes below RSP (`ecdhDiffieHellman.minStackBytes`): the extraction gives no estimate,
  so the budget is the deepest returning call path in the disassembly, 3976 bytes, plus 128 bytes of
  slack (`Spec/Program/Functions.lean`); constant, since variable-length inputs and results live in
  the caller's buffers and heap and no loop allocates stack; RSP is at least that budget, and those
  bytes and the return address at RSP are RAM
- heap length slot: the first stack argument, 8 bytes above the return address, holds the heap
  length; the stack the call may write (`callStack`) runs from the budget below RSP through that
  slot
- alignment: RSP is 8 more than a multiple of 16
- low 4 GiB: tables, slices, output, stack through the heap length slot and statics each end
  strictly below `userAddressLimit`; nothing bounds R9, as the heap is empty
- return address: below `userAddressLimit` and outside the program
- program: loaded at its link-time addresses, RIP at the entry, the direction flag clear
- separation: output, heap, statics and stack through the heap length slot pairwise disjoint, each
  avoiding the tables, every slice, the program and the page tables
- overlap: the tables and slices may overlap one another
- machine: a supported machine state, with `MachineRamUnitStrideDecodable`: no SMRR range blocks
  memory, memory below `userAddressLimit` is write-back, string instructions step one element at a
  time, and the processor answers the decoder's leading-zero-count query
-/
def p256_ecdh_diffie_hellman_writes_shared_secret : Prop :=
  ∀ [bindings : Machine.Bindings] {initial : Machine.RamState}
    {secretKey publicKey : ByteArray}
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hMachine : SupportedIntegerMachineState bindings.processor initial)
    (hCall : ValidCall ecdhDiffieHellman initial [secretKey, publicKey]),
    ∃ (fuel : Nat) (final : Machine.RamState),
      UniqueExecution initial fuel final ∧
      SupportedIntegerMachineState bindings.processor final ∧
      MachineRamUnitStrideDecodable bindings final ∧
      CalleeSavedRegistersUnchanged initial final ∧
      DirectionFlagUnset final ∧
      MemoryWriteFrame initial final
        #v[outputRegion ecdhDiffieHellman initial [secretKey, publicKey], allocatorStateRegion,
          randomSourceRegion, callStack ecdhDiffieHellman initial] ∧
      readOutput ecdhDiffieHellman initial final =
        .ok (Ecdh.diffieHellman #[secretKey, publicKey])

end P256.Statements
