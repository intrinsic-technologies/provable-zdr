import P256.Proofs.Projective.Multiply.Group.Laws

namespace P256.Proofs.Projective.Multiply.Group

open Standards.SECG.ECC
open P256.Spec.Operations (domain)
open Algebra

theorem p256_add_comm (p q : Curve.Point)
    (hp : Curve.onCurve domain p = true) (hq : Curve.onCurve domain q = true) :
    Curve.add domain p q = Curve.add domain q p := by
  have he : encodePoint (Curve.add domain p q) = encodePoint (Curve.add domain q p) := by
    rw [encode_add p q hp hq, encode_add q p hq hp]
    exact Affine.add_comm _ _ _ _ (encode_onCurve p hp) (encode_onCurve q hq)
  simpa only [decode_encode _ (p256_add_closed p q hp hq),
    decode_encode _ (p256_add_closed q p hq hp)] using congrArg decodePoint he

end P256.Proofs.Projective.Multiply.Group
