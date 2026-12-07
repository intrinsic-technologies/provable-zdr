import P256.Proofs.PublicPoint.Order.Annihilator
import P256.Proofs.PublicPoint.Order.Enumeration
import P256.Proofs.PublicPoint.Order.Doubling
import P256.Proofs.PublicPoint.Order.Nonidentity
import P256.Proofs.PublicPoint.Order.Generator
import P256.Proofs.Scalar.Primality

namespace P256.Proofs.PublicPoint.Order

open Standards.SECG.ECC
open P256.Spec.Operations (domain)
open P256.Proofs.Projective.Multiply.Group

private theorem full_multiple (q : Curve.Point) (hq : Curve.onCurve domain q = true) :
    multiple domain q points.length = .infinity := by
  let p : Carrier := ⟨q, hq⟩
  exact (times_val p _).symm.trans (congrArg Subtype.val (list_length_kills points points_nodup mem_points p))

theorem order_dvd_length : domain.n ∣ points.length := by
  let f := multiple domain domain.G
  have hs := scalarMul_eq_multiple domain p256_add_laws domain.G generator_onCurve
  have hg : f domain.n = .infinity := (hs _).symm.trans scalarMul_order
  have hp (k) : f (domain.n + k) = f k := by
    change multiple domain domain.G (domain.n + k) = _
    rw [multiple_add domain p256_add_laws _ generator_onCurve]
    change Curve.add domain (f domain.n) (f k) = _
    rw [hg]
    rfl
  have hn : 0 < domain.n := by decide
  have hr := (periodic_eq_mod f domain.n hn hp points.length).symm.trans
    (full_multiple domain.G generator_onCurve)
  apply Nat.dvd_of_mod_eq_zero
  apply Classical.byContradiction
  intro hz
  exact scalarMul_ne_infinity_of_prime_order domain p256_add_laws domain.G generator_onCurve
    (by decide) P256.Proofs.Scalar.prime_order scalarMul_order _
    (Nat.pos_of_ne_zero hz) (Nat.mod_lt _ hn) ((hs _).trans hr)

theorem length_cases : points.length = domain.n ∨ points.length = domain.n + domain.n := by
  obtain ⟨k, hk⟩ := order_dvd_length
  have ht : 2 * domain.p + 1 < domain.n * 3 := by decide +kernel
  have hb := points_bound
  have hlt : k < 3 := by
    apply Classical.byContradiction
    intro h
    have := Nat.mul_le_mul_left domain.n (Nat.le_of_not_gt h)
    omega
  have hn : points ≠ [] := fun h => by simpa [h] using mem_points zero
  have hp := List.length_pos_iff.mpr hn
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · simp_all
  · exact Or.inl (by simpa using hk)
  · exact Or.inr (by simpa only [Nat.mul_two] using hk)

theorem p256_order_kills (q : Curve.Point) (hq : Curve.onCurve domain q = true) :
    Curve.scalarMul domain domain.n q = .infinity := by
  rw [scalarMul_eq_multiple domain p256_add_laws _ hq]
  have hk := full_multiple q hq
  rcases length_cases with h | h
  · rwa [h] at hk
  · rw [h, multiple_add domain p256_add_laws q hq] at hk
    have hc := multiple_onCurve domain p256_add_laws q hq domain.n
    cases he : multiple domain q domain.n with
    | infinity => rfl
    | affine x y =>
      rw [he] at hc hk
      exact False.elim (double_ne_infinity x y hc hk)

end P256.Proofs.PublicPoint.Order
