import P256.Proofs.PublicPoint.Encoding
import P256.Proofs.SecretKeyFromBytes.Model

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper

open P256.Spec

theorem arguments_iff (input : ByteArray) :
    Program.Routines.secretKeyPublicKey.arguments #[input] = true ↔
      input.size = 32 ∧ 0 < Arith.uint input ∧ Arith.uint input < Operations.domain.n := by
  have args : Program.Routines.secretKeyPublicKey.arguments #[input] =
      Arith.isNonZeroScalar input := by
    simp [Program.Routines.secretKeyPublicKey, Functions.secretKeyPublicKeyArguments,
      Arith.slices]
  rw [args]
  change (Keys.secretOfBytes input).isSome = true ↔ _
  rw [SecretKeyFromBytes.secretOfBytes_eq]
  split <;> simp_all

theorem output_tag (input : ByteArray)
    (positive : 0 < Arith.uint input) (bound : Arith.uint input < Operations.domain.n) :
    (Keys.publicKeyOfSecret #[input]).data[0]? = some 4 := by
  have nonzero := PublicPoint.publicPoint_ne_infinity (Arith.uint input) positive bound
  change (Keys.uncompressed (Points.mul (Arith.uint input) Operations.domain.G)).data[0]? = _
  cases hpoint : Points.mul (Arith.uint input) Operations.domain.G with
  | infinity => exact (nonzero hpoint).elim
  | affine x y =>
    simp [Keys.uncompressed, Keys.encodePoint, Standards.SECG.ECC.Points.encodePoint,
      ByteArray.data_append, Array.getElem?_append]

end P256.Proofs.PublicKeyWrapper
