import P256.Proofs.Projective.Multiply.Group.Laws

namespace P256.Proofs.PublicPoint.Order

open Standards.SECG.ECC
open P256.Spec.Operations (domain)
open P256.Proofs.Projective P256.Proofs.Projective.Multiply.Group
open Algebra Lean.Grind Fin.NatCast Fin.IntCast

private theorem twice_ne {F : Type} [Field F] (y : F) (h : 2 * y ≠ 0) : y + y ≠ 0 := by grind

theorem double_ne_infinity (x y : Nat) (hp : Curve.onCurve domain (.affine x y) = true) :
    Curve.add domain (.affine x y) (.affine x y) ≠ .infinity := by
  have hd := Affine.affine_double_den _ _ (x : Fp) (y : Fp) p256_two_ne_zero
    p256_cubic_ne_zero (encode_onCurve _ hp)
  have hn := twice_ne _ hd
  intro hz
  have he := encode_add _ _ hp hp
  rw [hz] at he
  simp [encodePoint, Affine.add, hn] at he

end P256.Proofs.PublicPoint.Order
