import P256.Spec.Arith
import P256.Spec.Points
import Standards.RFC.DeterministicSigning.AdditionalData
import Standards.ITU.X690

/-!
# ECDSA/P-256: signing, verification, key recovery, and DER and raw signatures

The models of the ECDSA entry points (`program/src/signatures.rs`): ECDSA over P-256 with SHA-256
(ecdsa 0.17.0 at `NistP256`), built on SEC 1 v2.0 §4.1 (`Standards.SECG.ECC`), RFC 6979 §3.2
nonces (`Standards.RFC.DeterministicSigning.Signing.signWithin`'s procedure, taken through the
§3.6 form `AdditionalData.signWithin` with empty additional data, which is equivalent), the DER
encoding of `ECDSA-Sig-Value` (RFC 5912 §6; SEC 1 v2.0 Appendix C.5) through the X.690 model, and
the raw `r || s` form of a signature (`decodeSignature`), which `Signature::from_slice` reads and
every signature argument uses.

Each model takes the call's input slices in order and gives the result bytes, or `none` for the
crate's error or a signature that does not verify. Arguments: a secret key is its 32-byte scalar
`d` with `1 ≤ d < n` (SEC 1's `decodeSecret`); a verifying key is its 65-byte uncompressed SEC 1
encoding (`isVerifyingKey`); a signature is `r || s` (32 bytes each, big-endian, `1 ≤ r, s < n`,
`isSignature`); a recovery ID is one byte, 0 to 3 (`isRecoveryId`); a message is one slice. The
wrapper checks none of the arguments: what a slice must hold to be a value of its Rust type, or a
key or signature the wrapper builds with another crate function, is a premise of the call
(`Spec/Program.lean`, `ValidCall`), stated per entry point with the checks below; the value
decoders (`secretValue`, `keyValue`, `signatureValue`, `recoveryIdValue`) read any bytes, and on
the slices a call admits they give the argument's value. Results: `r || s`; a public key
uncompressed; no bytes for a valid signature. The signer cannot fail: its only outcomes are a
signature or the endless search.

The signer's RFC 6979 search loops until a candidate signs (§3.2 h.3), so the call never returns
when no number of candidates gives a signature (`NeverSigns`), and otherwise returns the signature
the search ends with (`signMessage`), the one every large enough number of candidates gives. Both
rest on the search bounded by its number of candidates (`signMessageWithin`), which the tests run.

Source: https://www.secg.org/sec1-v2.pdf
-/

set_option autoImplicit false

namespace P256.Spec.Ecdsa

open Standards.SECG.ECC Standards.RFC.DeterministicSigning Standards.ITU Standards.ITU.X690
open P256.Spec.Operations
open P256.Spec.Arith (argument)

/-- The subgroup order `n` of P-256 (SP 800-186, §3.2.1.3) -/
def order : Nat := domain.n

/-! ## Arguments and encodings -/

/--
A secret key argument: its scalar `d` (SEC 1's `decodeSecret`, which `Arith.isNonZeroScalar`
admits), 0 for bytes it rejects
-/
def secretValue (bytes : ByteArray) : Nat := (Keys.decodeSecret domain bytes).getD 0

/--
The public point of a 65-byte uncompressed SEC 1 key on the curve, not the identity (SEC 1 v2.0,
§§2.3.4 and 3.2.2.1), else `none`; the 65-byte length is the wrapper's choice of form
-/
def decodePublicKey (bytes : ByteArray) : Option Curve.Point :=
  if bytes.size = 65 then P256.Spec.Points.decodePublicKey bytes else none

/--
A verifying key: 65 bytes that `VerifyingKey::from_sec1_bytes` accepts, an uncompressed SEC 1
point on the curve (SEC 1 v2.0, §§2.3.4 and 3.2.2.1); the wrapper builds the key with that
function, whose errors belong to its own theorem
-/
def isVerifyingKey (bytes : ByteArray) : Bool := (decodePublicKey bytes).isSome

/-- A verifying key argument: its point (`isVerifyingKey` admits it), the identity otherwise -/
def keyValue (bytes : ByteArray) : Curve.Point := (decodePublicKey bytes).getD .infinity

/--
`(r, s)` of a 64-byte `r || s`, 32 octets big-endian each, with `1 ≤ r, s < n`, else `none`: the
range SEC 1 v2.0 §4.1.4 step 1 requires of `r` and `s` (both in `[1, n − 1]`), which
`Signature::from_slice` checks. Each half is read with `Keys.decodeSecret` only because that
definition states the same range, `1 ≤ x < n`, at the same 32-octet width (SEC 1 v2.0 §3.2.1):
`r` and `s` are not secret keys, and this is not a key decoder applied to a signature.
This is the one model of the `r || s` form: the model of `Signature::from_slice`
(`signatureFromSlice`) and the check and value of every signature argument (`isSignature`,
`signatureValue`) are built on it
-/
def decodeSignature (bytes : ByteArray) : Option (Nat × Nat) :=
  if bytes.size = 64 then do
    let r ← Keys.decodeSecret domain (bytes.extract 0 32)
    let s ← Keys.decodeSecret domain (bytes.extract 32 64)
    some (r, s)
  else none

/--
A signature: what `Signature::from_slice` accepts, 64 bytes `r || s` with `1 ≤ r, s < n`; the
wrapper builds the signature with that function, whose errors belong to its own theorem
-/
def isSignature (bytes : ByteArray) : Bool := (decodeSignature bytes).isSome

/-- A signature argument: its `(r, s)` (`isSignature` admits it), `(0, 0)` otherwise -/
def signatureValue (bytes : ByteArray) : Nat × Nat := (decodeSignature bytes).getD (0, 0)

/-- The integers `(r, s)` as one string of two 32-byte big-endian halves -/
def encodeFixed (signature : Nat × Nat) : ByteArray := encodeSignature signature

/--
The X.690 encoding of `ECDSA-Sig-Value ::= SEQUENCE { r INTEGER, s INTEGER }` (RFC 5912, §6, which
ecdsa 0.17.0 `src/der.rs` cites; SEC 1 v2.0 Appendix C.5 gives the same type two further optional
components, `a` and `y`, which this form leaves out)
-/
def derEncoding (signature : Nat × Nat) : X690.Encoding :=
  X690.Encoding.ofComponents X680.Tag.sequence
    [integer (signature.1 : Int), integer (signature.2 : Int)]

/--
`(r, s)` of octets that are exactly the DER encoding of an `ECDSA-Sig-Value` whose integers are in
`[0, 2^256)`, else `none`: the DER signature type of the crate (`ecdsa::der::Signature`) holds at
most 32 octets of each integer's magnitude and checks no other range; DER (X.690 §§8.3, 8.9, 10.1)
excludes every other encoding, including non-minimal lengths and integers, which the crate rejects
-/
def decodeDer (bytes : ByteArray) : Option (Nat × Nat) :=
  decodeOctets? (fun encoding => do
    let [first, second] ← constructedComponents? X680.Tag.sequence encoding | none
    let r ← naturalOf? first
    let s ← naturalOf? second
    checked derEncoding (fun signature => signature.1 < 2 ^ 256 ∧ signature.2 < 2 ^ 256)
      encoding (r, s)) bytes

/--
Integers `(r, s)` that are a `Signature`: `1 ≤ r, s < n`, else `none`, checked as
`decodeSignature` checks `r || s` (SEC 1's scalar range on each 32-octet half); an integer of more
than 32 octets is out of range. What `Signature::from_der` requires of the decoded integers
-/
def checkedSignature (signature : Nat × Nat) : Option (Nat × Nat) :=
  if signature.1 < 2 ^ 256 ∧ signature.2 < 2 ^ 256 then decodeSignature (encodeFixed signature)
  else none

/-- A recovery ID: the one byte 0 to 3 that `RecoveryId::from_byte` accepts -/
def isRecoveryId (bytes : ByteArray) : Bool := bytes.size == 1 && decide (bytes[0]! ≤ 3)

/-- A recovery ID argument: its byte's value (`isRecoveryId` admits 0 to 3) -/
def recoveryIdValue (bytes : ByteArray) : Nat := bytes[0]!.toNat

/-- The bytes of a `Signature`, `r || s`: 64 -/
def signatureBytes : Nat := 64

/-! ## Signing -/

/--
ECDSA signing with the nonce `k` (SEC 1 v2.0, §4.1.3, `ECDSA.signWithNonce`): `(r, s)`, or `none`
when `kG` is the identity or `r` or `s` is zero. The digest is the prehash, of any length, of which
the leftmost 256 bits are used (§4.1.3, step 5). No low-`s` normalization: `NistP256`'s
`NORMALIZE_S` is false (p256 `src/ecdsa.rs`)
-/
def signWithNonce (secret nonce : Nat) (prehash : ByteArray) : Option (Nat × Nat) :=
  ECDSA.signWithNonce domain secret nonce prehash

/--
The first signature of at most `attempts` RFC 6979 nonce candidates for the secret `d`, the
prehash `h1` and the additional data `k'` (RFC 6979, §§3.2 and 3.6, with HMAC-SHA-256, as
`NistP256`'s `DigestAlgorithm` is SHA-256), or `none` if none of them gives one. RFC 6979 takes
`bits2octets(h1)` from the leftmost 256 bits of a prehash of any length (§2.3.4). The signer of
this specification passes the 32-byte SHA-256 digest of the message; a prehash of 2^29 bytes or
more, on which the crate panics (rfc6979 0.6.0 `bits2int`), never reaches it.
-/
def rfc6979Within (attempts secret : Nat) (prehash extra : ByteArray) : Option (Nat × Nat) :=
  AdditionalData.signWithin hash hashBlockBytes hashDigestBytes order
    (fun nonce => signWithNonce secret nonce prehash) secret prehash extra attempts

/--
The signer's result within at most `attempts` RFC 6979 candidates: `some (some bytes)`, the
signature `r || s`, or `none` while no candidate so far gives one
-/
def signedWithin (attempts secret : Nat) (prehash extra : ByteArray) :
    Option (Option ByteArray) :=
  (rfc6979Within attempts secret prehash extra).map fun signed => some (encodeFixed signed)

/--
`Signer::try_sign` for `SigningKey` at `Signature`, within `attempts` candidates: the secret key,
then the message, whose SHA-256 is signed with RFC 6979 and no additional data
-/
def signMessageWithin (attempts : Nat) (inputs : Array ByteArray) : Option (Option ByteArray) :=
  signedWithin attempts (secretValue (argument inputs 0)) (hash (argument inputs 1)) .empty

/--
No number of RFC 6979 candidates gives the message signer a signature, so its search never ends
(RFC 6979 §3.2 h.3) and the call never returns
-/
def NeverSigns (inputs : Array ByteArray) : Prop :=
  ∀ attempts, signMessageWithin attempts inputs = none

open Classical in
/--
The bytes the message signer returns when its search ends (`NeverSigns` fails): the signature
`r || s` that some number of candidates gives. Every number that gives one gives the same, since a
search that has found a result keeps it (`Signing.signingAttempts`), so the choice is the signature
the search ends with; no bytes when no number gives one
-/
noncomputable def signMessage (inputs : Array ByteArray) : ByteArray :=
  if found : ∃ attempts bytes, signMessageWithin attempts inputs = some (some bytes) then
    Classical.choose (Classical.choose_spec found)
  else .empty

/-! ## Verification -/

/--
ECDSA verification of `(r, s)` on a prehash of any length under the point `Q` (SEC 1 v2.0, §4.1.4,
`ECDSA.verifyDigest`): high and low `s` are both accepted, as `NORMALIZE_S` is false
-/
def verifies (key : Curve.Point) (prehash : ByteArray) (signature : Nat × Nat) : Bool :=
  ECDSA.verifyDigest domain key prehash signature

/--
The verifier's result on the key argument `key`, the `Signature` argument `encoded` (`r || s`) and
the prehash: no bytes for a valid signature, `none` for one that does not verify
-/
def verifyWith (key encoded prehash : ByteArray) : Option ByteArray :=
  if verifies (keyValue key) prehash (signatureValue encoded) then some .empty else none

/--
`Verifier<Signature>::verify` for `VerifyingKey`: the key, the signature, then the message, whose
SHA-256 is verified (`verifyWith`)
-/
def verifyMessage (inputs : Array ByteArray) : Option ByteArray :=
  verifyWith (argument inputs 0) (argument inputs 1) (hash (argument inputs 2))

/-! ## Key recovery -/

/--
Public-key recovery (SEC 1 v2.0, §4.1.6) from a prehash, `(r, s)` and the recovery ID, in the
crate's steps: `x(R)` is `r`, plus `n` when bit 1 of the ID is set, and must be a field element;
`R` is the point with that `x` and the parity of `y` in bit 0 of the ID, which must exist; then
`Q = u₁G + u₂R` with `u₁ = −e r⁻¹` and `u₂ = s r⁻¹`, `e` the leftmost 256 bits of the prehash,
and `Q` must not be the identity.

This is the candidate of §4.1.6 (`Standards.SECG.ECC.PublicKeyRecovery.recoveryCandidate`) of the
iteration `j` given by bit 1, with `−R` in place of `R` when bit 0 is set: §4.1.6 decodes `R` from
`02 ‖ X`, so `y` even, and step 1.6.3 negates it, so `y` odd (no point of P-256 has `y = 0`, which
would have order 2); and `u₁G + u₂R` is `r⁻¹(sR − eG)`. It leaves out step 1.4's check `nR = O`,
which every point of P-256 passes, its group having prime order `n` (cofactor 1, SP 800-186
§3.2.1.3). The model takes the crate's steps rather than calling `recoveryCandidate` because the
crate makes no such check, which a proof would otherwise have to discharge from the order of the
group; `Tests/Signatures.lean` checks that the two agree on every recovery case. Where SEC 1 keeps
a candidate only once it is authenticated by outside means (step 1.6.2, such as a certificate) and
otherwise tries the next, the crate returns the one candidate the ID names and leaves that to the
caller; that `Q` always verifies `(r, s)` (§4.1.4 recomputes `R` from it).

When `u₁G + u₂R` is the identity the crate fails (`VerifyingKey::from_affine`, ecdsa 0.17.0
`src/recovery.rs:392`), and so does this model; `Tests/Signatures.lean` checks that branch on a
signature built for it (`recover-identity-signature`, from `R = 7G` and `s = e/7`), against the
independent Python values and the native run.
-/
def recoverKey (prehash : ByteArray) (signature : Nat × Nat) (id : Nat) : Option Curve.Point := do
  let (r, s) := signature
  let x := if id / 2 % 2 = 1 then r + order else r
  -- `x` must fit the 32 octets of SEC 1's encoding; the decoding rejects `x ≥ p` (§2.3.4, 3a)
  if x ≥ 2 ^ 256 then failure
  let point ← Standards.SECG.ECC.Points.decodePoint domain sqrtMod
    (⟨#[UInt8.ofNat (2 + id % 2)]⟩ ++ Encoding.natToOctets 32 x)
  let reciprocal := Curve.inverse order r
  let e := ECDSA.digestToInt order prehash % order
  let u₁ := (order - e * reciprocal % order) % order
  let u₂ := s * reciprocal % order
  match Curve.add domain (Curve.scalarMul domain u₁ domain.G) (Curve.scalarMul domain u₂ point) with
  | .infinity => none
  | key => some key

/--
The key recovered from the prehash with the signature and recovery ID arguments (slices 0 and 1,
`recoverKey`), uncompressed, or the crate's error
-/
def recoverWith (prehash : ByteArray) (inputs : Array ByteArray) : Option ByteArray :=
  let signature := signatureValue (argument inputs 0)
  (recoverKey prehash signature (recoveryIdValue (argument inputs 1))).map
    (Points.encodePoint domain false)

/-- `VerifyingKey::recover_from_msg`: the signature, the recovery ID, then the message's SHA-256 -/
def recoverFromMessage (inputs : Array ByteArray) : Option ByteArray :=
  recoverWith (hash (argument inputs 2)) inputs

/-! ## The signature types -/

/--
`Signature::from_der`: a DER signature (`decodeDer`) whose integers are in `1..n`, as `r || s`,
else the error
-/
def signatureFromDer (inputs : Array ByteArray) : Option ByteArray :=
  ((decodeDer (argument inputs 0)).bind checkedSignature).map encodeFixed

/--
`Signature::from_slice`: the one slice read as `r || s` by `decodeSignature`, and on success the
signature written back as `r || s`, which gives the same 64 bytes; else the crate's error. The
crate's steps (ecdsa 0.17.0 `src/lib.rs:200-246`), each a check of `decodeSignature`:

1. length: the slice must be exactly 64 bytes, twice the 32 bytes of `FieldBytes`
   (`<&SignatureBytes>::try_from` in `from_slice`), else the error;
2. split: its first 32 bytes are `r` and its last 32 bytes `s` (`from_bytes`);
3. range: each is read big-endian (SEC 1 v2.0 §2.3.8) and must be below `n`
   (`ScalarValue::from_slice` in `from_scalars`), else the error;
4. nonzero: neither may be 0 (`from_scalars`), else the error.

Steps 3 and 4 together are the range `1 ≤ r, s < n` of SEC 1 v2.0 §4.1.4 step 1. Every failure
is the same `signature::Error`, so the model has one failure, `none`
-/
def signatureFromSlice (inputs : Array ByteArray) : Option ByteArray :=
  (decodeSignature (argument inputs 0)).map encodeFixed

end P256.Spec.Ecdsa
