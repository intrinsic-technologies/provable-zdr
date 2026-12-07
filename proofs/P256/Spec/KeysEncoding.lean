import P256.Spec.Points
import Standards.RFC.EllipticCurveSubjectPublicKeyInfo

/-!
# P-256 key encodings

The encodings p256's keys are read and written in, as RustCrypto's crates implement them for
P-256 (`elliptic-curve` 0.14.3, `ecdsa` 0.17.0, `sec1` 0.8.1, `spki` 0.8.1, `der` 0.8.3), on the
shared models:

* secret scalars: the 32-octet big-endian `d` with `1 ≤ d < n` (SEC 1 v2.0 §2.3.8 to read it,
  §2.3.7 to write it, §3.2.1 for its range);
* SEC 1 points (SEC 1 v2.0 §§2.3.3–2.3.4): `00`, `02`/`03`, `04`, and the compact form
  `05 ‖ x`, RustCrypto's own, decoded as `Points.decodePoint` and `Points.decodePublicKey` state;
* `SubjectPublicKeyInfo` (RFC 5480) in DER (X.690).

Source: https://www.secg.org/sec1-v2.pdf
-/

set_option autoImplicit false

namespace P256.Spec.Keys

open Standards.SECG.ECC Standards.ITU X680 X690 Standards.RFC
open EllipticCurveSubjectPublicKeyInfo

/-! ## Scalars and points -/

/-- The 32 big-endian octets of a scalar or field element (SEC 1 v2.0 §2.3.7) -/
def octets32 (value : Nat) : ByteArray := Encoding.natToOctets 32 value

/--
The secret scalar of `SecretKey::from_bytes`: 32 octets, big-endian, with `1 ≤ d < n` (SEC 1 v2.0
§2.3.8 and §3.2.1, `Keys.decodeSecret`)
-/
def secretOfBytes (input : ByteArray) : Option Nat :=
  Standards.SECG.ECC.Keys.decodeSecret Operations.domain input

/-- The public point `dG` of the secret scalar `d` (SEC 1 v2.0 §3.2.1) -/
def publicPoint (d : Nat) : Curve.Point := Curve.scalarMul Operations.domain d Operations.domain.G

/-- The SEC 1 encoding of `point`, compressed or not; the identity is `00` (SEC 1 v2.0 §2.3.3) -/
def encodePoint (compressed : Bool) (point : Curve.Point) : ByteArray :=
  Points.encodePoint Operations.domain compressed point

/-! ## DER -/

/-- `secp256r1`, P-256's named curve (RFC 5480 §2.1.1.1) -/
def curve : ObjectIdentifier := secp256r1

/--
`DecodePublicKey::from_public_key_der`, through `TryFrom<SubjectPublicKeyInfoRef>` for `PublicKey`
(elliptic-curve 0.14.3 `src/public_key.rs:417-450`), which `VerifyingKey`'s uses: the DER
`SubjectPublicKeyInfo` that `input` consists of, with
`id-ecPublicKey` and the curve `secp256r1` (RFC 5480 §2.1.1, `keyOf?`), whose `subjectPublicKey`
is whole octets holding a public key (`Points.decodePublicKey`). RFC 5480 §2.2 lets only `02`,
`03` and `04` start the point; the crate also reads its compact form `05 ‖ x`
(`Points.decompact`).
-/
def publicKeyOfSpkiDer (input : ByteArray) : Option Curve.Point := do
  let info ← decodeOctets? X509.SubjectPublicKeyInfo.decode? input
  let (keyCurve, point) ← keyOf? idEcPublicKey info
  if keyCurve ≠ curve then none
  P256.Spec.Points.decodePublicKey point

end P256.Spec.Keys
