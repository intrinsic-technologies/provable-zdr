import P256.Spec.KeysEncoding
import P256.Spec.Arith

/-!
# P-256 key functions

The models of p256's key functions in this specification: `SecretKey::from_bytes`,
`SecretKey::public_key`, `PublicKey::from_sec1_bytes` and `to_sec1_bytes`, and `VerifyingKey`'s
SPKI decoder. Each model takes the slices of its entry point, `inputs`, in order, and gives the
bytes its result is written as: a `ByteArray` for a function that cannot fail, an
`Option ByteArray` for one that can, `none` being the crate's own error.

Arguments and results are as `program/src/keys.rs` passes them: a secret key is 32 octets
big-endian (`octets32`), a public key an SEC 1 encoding, read by the crate's decoder
(`Points.decodePublicKey`) and written uncompressed. That a slice is the bytes of a value of its
Rust argument (a valid secret key, a public key) is a premise of the call, stated per entry point
with `Arith.slices` and the checks of each argument's family; the argument decoders read any
bytes, so every model is total. A function's own checks are not premises: its decoders keep their
errors.

Source: https://www.secg.org/sec1-v2.pdf
-/

set_option autoImplicit false

namespace P256.Spec.Keys

open Standards.SECG.ECC Standards.RFC

/-! ## Arguments -/

/--
A secret key argument: its 32 octets read big-endian, the `d` of SEC 1 v2.0 §3.2.1
(`Arith.isNonZeroScalar` admits exactly `1 ≤ d < n`)
-/
def secretArgument (bytes : ByteArray) : Nat := Arith.uint bytes

/--
A public key argument: the point of its SEC 1 encoding as `PublicKey::from_sec1_bytes` decodes it
(`Points.decodePublicKey`), the identity for bytes that encode no public key
-/
def publicKeyArgument (bytes : ByteArray) : Curve.Point :=
  (P256.Spec.Points.decodePublicKey bytes).getD .infinity

/-! ## Results -/

/-- The uncompressed SEC 1 encoding of `point`, as the wrappers write a public key -/
def uncompressed (point : Curve.Point) : ByteArray := encodePoint false point

/-! ## Secret keys -/

/--
`SecretKey::from_bytes`: the secret key of 32 octets with `1 ≤ d < n` (`secretOfBytes`, SEC 1 v2.0
§2.3.8 and §3.2.1), as its 32 octets; `none`, the crate's error, otherwise
-/
def secretFromBytes (inputs : Array ByteArray) : Option ByteArray :=
  (secretOfBytes (Arith.argument inputs 0)).map octets32

/-- `SecretKey::public_key`: the public key `dG` of the secret key `d` (SEC 1 v2.0 §3.2.1) -/
def publicKeyOfSecret (inputs : Array ByteArray) : ByteArray :=
  uncompressed (publicPoint (secretArgument (Arith.argument inputs 0)))

/-! ## Public keys -/

/--
`PublicKey::from_sec1_bytes`: the public key of an SEC 1 encoding (`Points.decodePublicKey`: a point
other than the identity, the compact form included), uncompressed; `none` otherwise
-/
def publicKeyFromSec1 (inputs : Array ByteArray) : Option ByteArray :=
  (P256.Spec.Points.decodePublicKey (Arith.argument inputs 0)).map uncompressed

/-- `PublicKey::to_sec1_bytes`: the public key, uncompressed -/
def uncompressedKey (inputs : Array ByteArray) : ByteArray :=
  uncompressed (publicKeyArgument (Arith.argument inputs 0))

/-! ## DER -/

/--
`DecodePublicKey::from_public_key_der` for `VerifyingKey`: the public key of a DER
`SubjectPublicKeyInfo` (`publicKeyOfSpkiDer`), uncompressed; `none` otherwise
-/
def publicKeyFromDer (inputs : Array ByteArray) : Option ByteArray :=
  (publicKeyOfSpkiDer (Arith.argument inputs 0)).map uncompressed

end P256.Spec.Keys
