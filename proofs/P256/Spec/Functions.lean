import P256.Spec.Keys
import P256.Spec.Ecdsa
import P256.Spec.Ecdh
import P256.Spec.Generate

/-!
# What the slices of each entry point must hold

For each of the 13 one-function entry points, the premise of its call that its slices are the
bytes of values of its Rust arguments (`Arith.slices` and the checks of each argument's family),
and for `SigningKey::generate_from_rng` that its random bytes reach an accepted block.
The wrappers check none of it; the tests import this module, which needs no program image.
-/

set_option autoImplicit false

namespace P256.Spec.Functions

/--
What the slices of `p256_secret_key_from_bytes` must hold to be the arguments of
`SecretKey::from_bytes`: a premise of its call, which the wrapper does not check
-/
def secretKeyFromBytesArguments : Array ByteArray → Bool := Arith.slices [Arith.hasSize 32]

/--
What the slices of `p256_secret_key_public_key` must hold to be the arguments of
`SecretKey::public_key`: a premise of its call, which the wrapper does not check
-/
def secretKeyPublicKeyArguments : Array ByteArray → Bool := Arith.slices [Arith.isNonZeroScalar]

/--
What the slices of `p256_public_key_from_sec1_bytes` must hold to be the arguments of
`PublicKey::from_sec1_bytes`: a premise of its call, which the wrapper does not check
-/
def publicKeyFromSec1BytesArguments : Array ByteArray → Bool := Arith.slices [Arith.anyBytes]

/--
What the slices of `p256_public_key_to_sec1_bytes` must hold to be the arguments of
`PublicKey::to_sec1_bytes`: a premise of its call, which the wrapper does not check
-/
def publicKeyToSec1BytesArguments : Array ByteArray → Bool :=
  Arith.slices [Points.isPublicKeyEncoding]

/--
What the slices of `p256_verifying_key_from_public_key_der` must hold to be the arguments of
`DecodePublicKey::from_public_key_der` for `VerifyingKey`: a premise of its call, which the wrapper
does not check
-/
def verifyingKeyFromPublicKeyDerArguments : Array ByteArray → Bool := Arith.slices [Arith.anyBytes]

/--
What the slices of `p256_projective_point_add` must hold to be the arguments of
`ProjectivePoint::add`: a premise of its call, which the wrapper does not check. Each is decoded to
an affine point and made projective (`ProjectivePoint::from`), so the operands have `z = 1` or are
the identity `(0, 1, 0)`; operands with any other `z` are not covered
-/
def projectivePointAddArguments : Array ByteArray → Bool :=
  Arith.slices [Points.isAffineEncoding, Points.isAffineEncoding]

/--
What the slices of `p256_signing_key_try_sign` must hold to be the arguments of `Signer::try_sign`
for `SigningKey` at `Signature`: a premise of its call, which the wrapper does not check
-/
def signingKeyTrySignArguments : Array ByteArray → Bool :=
  Arith.slices [Arith.isNonZeroScalar, Arith.anyBytes]

/--
What the slices of `p256_verifying_key_verify` must hold to be the arguments of
`Verifier<Signature>::verify` for `VerifyingKey`: a premise of its call, which the wrapper does not
check
-/
def verifyingKeyVerifyArguments : Array ByteArray → Bool :=
  Arith.slices [Ecdsa.isVerifyingKey, Ecdsa.isSignature, Arith.anyBytes]

/--
What the slices of `p256_verifying_key_recover_from_msg` must hold to be the arguments of
`VerifyingKey::recover_from_msg`: a premise of its call, which the wrapper does not check
-/
def verifyingKeyRecoverFromMsgArguments : Array ByteArray → Bool :=
  Arith.slices [Ecdsa.isSignature, Ecdsa.isRecoveryId, Arith.anyBytes]

/--
What the slices of `p256_signature_from_der` must hold to be the arguments of `Signature::from_der`:
a premise of its call, which the wrapper does not check
-/
def signatureFromDerArguments : Array ByteArray → Bool := Arith.slices [Arith.anyBytes]

/--
What the slices of `p256_signature_from_slice` must hold to be the arguments of
`Signature::from_slice`: a premise of its call, which the wrapper does not check
-/
def signatureFromSliceArguments : Array ByteArray → Bool := Arith.slices [Arith.anyBytes]

/--
What the slices of `p256_signing_key_generate_from_rng` must hold to be the arguments of
`Generate::generate_from_rng` for `SigningKey`: one slice, the random bytes, which hold a 32-byte
block the draw accepts before they run out (`Ecdh.hasRandomNonZeroScalar`), so that the generator
never fails; a premise of its call, which the wrapper does not check
-/
def signingKeyGenerateFromRngArguments (inputs : Array ByteArray) : Bool :=
  Arith.slices [Arith.anyBytes] inputs && Ecdh.hasRandomNonZeroScalar inputs

/--
What the slices of `p256_ecdh_diffie_hellman` must hold to be the arguments of
`ecdh::diffie_hellman`: a premise of its call, which the wrapper does not check
-/
def ecdhDiffieHellmanArguments : Array ByteArray → Bool :=
  Arith.slices [Arith.isNonZeroScalar, Points.isAffineEncoding]

end P256.Spec.Functions
