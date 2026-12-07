import P256.Proofs.PublicPoint.Order.Cardinality
import Standards.SECG.ECC.Points

namespace P256.Proofs.PublicPoint.Order

open Standards.SECG.ECC
open P256.Spec.Operations (domain)
open P256.Proofs.Projective.Multiply.Group

private theorem raw_onCurve {domain : Curve.Domain} (hp : 0 < domain.p) {sqrt : Nat → Option Nat} {pk : ByteArray} {q : Curve.Point}
    (h : Points.decodePoint domain sqrt pk = some q) : Curve.onCurve domain q = true := by
  unfold Points.decodePoint at h
  dsimp only at h
  split at h
  · cases h
    rfl
  · split at h
    · split at h
      · injection h with he
        subst q
        assumption
      · contradiction
    · split at h
      · split at h
        · contradiction
        · rename_i hx
          obtain ⟨r, _, hr⟩ := Option.bind_eq_some_iff.mp h
          split at hr <;> split at hr
          all_goals first | contradiction | {
            rename_i test
            injection hr with he
            subst q
            simp only [Bool.and_eq_true, beq_iff_eq] at test
            simp only [Curve.onCurve, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
            exact ⟨⟨Nat.lt_of_not_ge hx, Nat.mod_lt _ hp⟩, test.1⟩ }
      · contradiction

theorem decoded_valid {sqrt : Nat → Option Nat} {pk : ByteArray} {q : Curve.Point}
    (h : Points.decodePublicKey domain sqrt pk = some q) :
    Curve.onCurve domain q = true ∧ q ≠ .infinity := by
  unfold Points.decodePublicKey at h
  obtain ⟨p, hp, ht⟩ := Option.bind_eq_some_iff.mp h
  cases p with
  | infinity => contradiction
  | affine x y =>
    change (if _ then some (.affine x y) else none) = some q at ht
    split at ht
    · cases ht
      exact ⟨raw_onCurve (by decide) hp, by intro h; contradiction⟩
    · contradiction

theorem decoded_scalarMul_ne_infinity {sqrt : Nat → Option Nat} {pk : ByteArray}
    {q : Curve.Point} (decoded : Points.decodePublicKey domain sqrt pk = some q)
    {d : Nat} (hd : 1 ≤ d) (hlt : d < domain.n) : Curve.scalarMul domain d q ≠ .infinity := by
  obtain ⟨hc, hn⟩ := decoded_valid decoded
  exact scalarMul_ne_infinity_of_prime_order domain p256_add_laws q hc hn
    P256.Proofs.Scalar.prime_order (p256_order_kills q hc) d hd hlt

end P256.Proofs.PublicPoint.Order
