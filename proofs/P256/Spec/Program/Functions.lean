import P256.Spec.Program
import P256.Spec.Functions

/-!
# The entry points

Each one-function entry point's routine under `P256.Spec.Program.Routines`, the namespace of their
one contract (`Spec/Program.lean`): its address, its stack budget, its argument premise, which
arguments its function accepts, its output register (RCX in every wrapper), its result's size and
its heap bound. The stack budget is the extraction's estimate where it has one; otherwise it is the
deepest returning call path in the disassembly of `.text`, plus the same 128 bytes of slack as the
extraction's estimates, which `Spec/Program.lean` (stack budgets) says how to derive; each doc
names the functions with the largest frames on that path. A heap bound is 0 for a function that
allocates nothing; the others are bounds on what the call allocates, which a one-off host run of
the extracted image checked (`Spec/Program.lean`, allocation), its largest figure given at each.
-/

set_option autoImplicit false

namespace P256.Spec.Program.Routines

open P256.Spec

/--
The wrapper `p256_secret_key_from_bytes`, calling `SecretKey::from_bytes`, which writes the secret
key's 32 bytes after their length. Its stack budget is the extraction's estimate
(`Extracted.secretKeyFromBytesStackBytes`), 560 bytes, which includes 128 bytes of slack because the
target disables the red zone; the deepest returning call path in the disassembly is 304 bytes,
through the wrapper, into which `SecretKey::from_bytes` is inlined, and
`fill_limbs_from_be_slice_truncated`. It allocates nothing.
-/
def secretKeyFromBytes : Routine where
  entryAddress := Extracted.secretKeyFromBytesAddress
  minStackBytes := Extracted.secretKeyFromBytesStackBytes.get (by decide)
  arguments := Functions.secretKeyFromBytesArguments
  accepts := fun inputs => (Keys.secretFromBytes inputs).isSome
  outputPointer := .rcx
  outputBytes := fun inputs => resultBytes (Keys.secretFromBytes inputs)
  heapBytes := fun _ => 0

/--
The wrapper `p256_secret_key_public_key`, calling `SecretKey::public_key`, which writes the public
key's 65 uncompressed bytes after their length. The extraction gives no stack estimate
(`Extracted/Symbols.lean`); the budget is the deepest returning call path in the disassembly, 3,704
bytes below entry RSP, through `PublicKey::from_secret_scalar` (a 1,944-byte frame, the scalar
multiplication `ProjectivePoint * &Scalar` inlined), `lincomb`, a point doubling and a field
squaring, plus 128 bytes of slack, 3,832 bytes. It allocates nothing.
-/
def secretKeyPublicKey : Routine where
  entryAddress := Extracted.secretKeyPublicKeyAddress
  minStackBytes := 3832
  arguments := Functions.secretKeyPublicKeyArguments
  accepts := fun _ => true
  outputPointer := .rcx
  outputBytes := fun inputs => (Keys.publicKeyOfSecret inputs).size
  heapBytes := fun _ => 0

/--
The wrapper `p256_public_key_from_sec1_bytes`, calling `PublicKey::from_sec1_bytes`, which writes
the public key's 65 uncompressed bytes after their length. The extraction gives no stack estimate
(`Extracted/Symbols.lean`); the budget is the deepest returning call path in the disassembly, 3,920
bytes below entry RSP, through `PublicKey::from_sec1_bytes`, the point decompression,
`FieldElement::sqrt` and `pow_montgomery_form` (a 1,416-byte frame), plus 128 bytes of slack, 4,048
bytes. It allocates nothing.
-/
def publicKeyFromSec1Bytes : Routine where
  entryAddress := Extracted.publicKeyFromSec1BytesAddress
  minStackBytes := 4048
  arguments := Functions.publicKeyFromSec1BytesArguments
  accepts := fun inputs => (Keys.publicKeyFromSec1 inputs).isSome
  outputPointer := .rcx
  outputBytes := fun inputs => resultBytes (Keys.publicKeyFromSec1 inputs)
  heapBytes := fun _ => 0

/--
The wrapper `p256_public_key_to_sec1_bytes`, calling `PublicKey::to_sec1_bytes`, which writes the 65
uncompressed bytes after their length. The extraction gives no stack estimate
(`Extracted/Symbols.lean`); the budget is the deepest returning call path in the disassembly, 3,872
bytes below entry RSP, through `PublicKey::from_sec1_bytes`, which builds the key, the point
decompression, `FieldElement::sqrt` and `pow_montgomery_form` (a 1,416-byte frame), plus 128 bytes
of slack, 4,000 bytes. Its heap bound is 4096 bytes, a bound on what it allocates; the host run
measured 65 bytes on every call.
-/
def publicKeyToSec1Bytes : Routine where
  entryAddress := Extracted.publicKeyToSec1BytesAddress
  minStackBytes := 4000
  arguments := Functions.publicKeyToSec1BytesArguments
  accepts := fun _ => true
  outputPointer := .rcx
  outputBytes := fun inputs => (Keys.uncompressedKey inputs).size
  heapBytes := fun _ => 4096

/--
The wrapper `p256_verifying_key_from_public_key_der`, calling `DecodePublicKey::from_public_key_der`
for `VerifyingKey`, which writes the public key's 65 uncompressed bytes after their length. The
extraction gives no stack estimate (`Extracted/Symbols.lean`); the budget is the deepest returning
call path in the disassembly, 4,240 bytes below entry RSP, through `VerifyingKey`'s
`from_public_key_der`, into which `PublicKey`'s `TryFrom<&SubjectPublicKeyInfo>` is inlined,
`PublicKey::from_sec1_bytes`, the SEC 1 point decoding, the point decompression,
`FieldElement::sqrt` and `pow_montgomery_form` (a 1,416-byte frame), plus 128 bytes of slack, 4,368
bytes. It allocates nothing.
-/
def verifyingKeyFromPublicKeyDer : Routine where
  entryAddress := Extracted.verifyingKeyFromPublicKeyDerAddress
  minStackBytes := 4368
  arguments := Functions.verifyingKeyFromPublicKeyDerArguments
  accepts := fun inputs => (Keys.publicKeyFromDer inputs).isSome
  outputPointer := .rcx
  outputBytes := fun inputs => resultBytes (Keys.publicKeyFromDer inputs)
  heapBytes := fun _ => 0

/--
The wrapper `p256_projective_point_add`, calling `ProjectivePoint::add`, which writes the sum's SEC
1 encoding, 65 bytes or the identity's 1, after its length. The extraction gives no stack estimate
(`Extracted/Symbols.lean`); the budget is the deepest returning call path in the disassembly, 4,576
bytes below entry RSP, through the wrapper's operand decoding, the point decompression,
`FieldElement::sqrt` and `pow_montgomery_form` (a 1,416-byte frame), plus 128 bytes of slack, 4,704
bytes. It allocates nothing.
-/
def projectivePointAdd : Routine where
  entryAddress := Extracted.projectivePointAddAddress
  minStackBytes := 4704
  arguments := Functions.projectivePointAddArguments
  accepts := fun _ => true
  outputPointer := .rcx
  outputBytes := fun inputs => (Points.pointAdd inputs).size
  heapBytes := fun _ => 0

/--
The wrapper `p256_signing_key_try_sign`, calling `Signer::try_sign` for `SigningKey` at `Signature`,
which writes the signature `r || s`, 64 bytes, after its length. The extraction gives no stack
estimate (`Extracted/Symbols.lean`); the budget is the deepest returning call path in the
disassembly, 4,984 bytes below entry RSP, through `sign_prehashed_rfc6979` (a 2,296-byte frame), RFC
6979's `KGenerator::fill_next_k`, `HmacDrbg::fill_bytes`, `update` and `update_v`, HMAC's
finalization (`SimpleHmac`'s `finalize_into`) and `compress256`, plus 128 bytes of slack, 5,112
bytes. It allocates nothing.
-/
def signingKeyTrySign : Routine where
  entryAddress := Extracted.signingKeyTrySignAddress
  minStackBytes := 5112
  arguments := Functions.signingKeyTrySignArguments
  accepts := fun _ => true
  outputPointer := .rcx
  outputBytes := fun _ => Ecdsa.signatureBytes
  heapBytes := fun _ => 0

/--
The wrapper `p256_verifying_key_verify`, calling `Verifier<Signature>::verify` for `VerifyingKey`,
which writes only the length 0 for a valid signature. The extraction gives no stack estimate
(`Extracted/Symbols.lean`); the budget is the deepest returning call path in the disassembly,
10,152 bytes below entry RSP, through `DigestVerifier::verify_digest`, into which
`verify_prehashed` is inlined, and `ProjectivePoint`'s linear combination (a 6,552-byte frame), its
point table, a point doubling and a field squaring, plus 128 bytes of slack, 10,280 bytes. It
allocates nothing.
-/
def verifyingKeyVerify : Routine where
  entryAddress := Extracted.verifyingKeyVerifyAddress
  minStackBytes := 10280
  arguments := Functions.verifyingKeyVerifyArguments
  accepts := fun inputs => (Ecdsa.verifyMessage inputs).isSome
  outputPointer := .rcx
  outputBytes := fun inputs => resultBytes (Ecdsa.verifyMessage inputs)
  heapBytes := fun _ => 0

/--
The wrapper `p256_verifying_key_recover_from_msg`, calling `VerifyingKey::recover_from_msg`, which
writes the recovered key's 65 uncompressed bytes after their length. The extraction gives no stack
estimate (`Extracted/Symbols.lean`); the budget is the deepest returning call path in the
disassembly, 10,376 bytes below entry RSP, through `recover_from_digest` and `ProjectivePoint`'s
linear combination (a 6,552-byte frame), its point table, a point doubling and a field squaring,
plus 128 bytes of slack, 10,504 bytes. It allocates nothing.
-/
def verifyingKeyRecoverFromMsg : Routine where
  entryAddress := Extracted.verifyingKeyRecoverFromMsgAddress
  minStackBytes := 10504
  arguments := Functions.verifyingKeyRecoverFromMsgArguments
  accepts := fun inputs => (Ecdsa.recoverFromMessage inputs).isSome
  outputPointer := .rcx
  outputBytes := fun inputs => resultBytes (Ecdsa.recoverFromMessage inputs)
  heapBytes := fun _ => 0

/--
The wrapper `p256_signature_from_der`, calling `Signature::from_der`, which writes the signature `r
|| s`, 64 bytes, after its length. The extraction gives no stack estimate
(`Extracted/Symbols.lean`); the budget is the deepest returning call path in the disassembly, 1,520
bytes below entry RSP, through `Signature::from_der`, `der::Signature::from_bytes`, der's
`read_value`, `SignatureRef`'s `decode_value` and der's tag decoder (`Tag`'s
`decode_with_constructed_bit` and `parse_parts`), plus 128 bytes of slack, 1,648 bytes. It
allocates nothing.
-/
def signatureFromDer : Routine where
  entryAddress := Extracted.signatureFromDerAddress
  minStackBytes := 1648
  arguments := Functions.signatureFromDerArguments
  accepts := fun inputs => (Ecdsa.signatureFromDer inputs).isSome
  outputPointer := .rcx
  outputBytes := fun inputs => resultBytes (Ecdsa.signatureFromDer inputs)
  heapBytes := fun _ => 0

/--
The wrapper `p256_signature_from_slice`, calling `Signature::from_slice`, which writes the signature
`r || s`, 64 bytes, after its length. The extraction gives no stack estimate
(`Extracted/Symbols.lean`); the budget is the deepest returning call path in the disassembly, 528
bytes below entry RSP, through `Signature::from_slice`, `ScalarValue::from_slice` and
`fill_limbs_from_be_slice_truncated`, plus 128 bytes of slack, 656 bytes. It allocates nothing.
-/
def signatureFromSlice : Routine where
  entryAddress := Extracted.signatureFromSliceAddress
  minStackBytes := 656
  arguments := Functions.signatureFromSliceArguments
  accepts := fun inputs => (Ecdsa.signatureFromSlice inputs).isSome
  outputPointer := .rcx
  outputBytes := fun inputs => resultBytes (Ecdsa.signatureFromSlice inputs)
  heapBytes := fun _ => 0

/--
The wrapper `p256_signing_key_generate_from_rng`, calling `Generate::generate_from_rng` for
`SigningKey`, which writes the key's secret scalar, 32 bytes, then its verifying key, 65
uncompressed bytes, after their length. The extraction gives no stack estimate
(`Extracted/Symbols.lean`); the budget is the deepest returning call path in the disassembly, 3,896
bytes below entry RSP, through `SigningKey`'s `try_generate_from_rng`,
`PublicKey::from_secret_scalar`, which makes the key's public point (a 1,944-byte frame, the scalar
multiplication `ProjectivePoint * &Scalar` inlined), `lincomb`, a point doubling and a field
squaring, plus 128 bytes of slack, 4,024 bytes.
It allocates nothing.
-/
def signingKeyGenerateFromRng : Routine where
  entryAddress := Extracted.signingKeyGenerateFromRngAddress
  minStackBytes := 4024
  arguments := Functions.signingKeyGenerateFromRngArguments
  accepts := fun _ => true
  outputPointer := .rcx
  outputBytes := fun inputs => (Generate.generatedSigningKey inputs).size
  heapBytes := fun _ => 0

/--
The wrapper `p256_ecdh_diffie_hellman`, calling `ecdh::diffie_hellman`, which writes the shared
secret's 32 bytes after their length. The extraction gives no stack estimate
(`Extracted/Symbols.lean`); the budget is the deepest returning call path in the disassembly, 3,976
bytes below entry RSP, through `diffie_hellman` (a 2,056-byte frame, the scalar multiplication
`ProjectivePoint * &Scalar` inlined), `lincomb`, a point doubling and a field squaring, plus 128
bytes of slack, 4,104 bytes. It allocates nothing.
-/
def ecdhDiffieHellman : Routine where
  entryAddress := Extracted.ecdhDiffieHellmanAddress
  minStackBytes := 4104
  arguments := Functions.ecdhDiffieHellmanArguments
  accepts := fun _ => true
  outputPointer := .rcx
  outputBytes := fun inputs => (Ecdh.diffieHellman inputs).size
  heapBytes := fun _ => 0

end P256.Spec.Program.Routines
