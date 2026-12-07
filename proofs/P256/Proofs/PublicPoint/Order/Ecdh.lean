import P256.Proofs.PublicPoint.Order.Decoded
import ProvableZdr.Spec.Gate.Hpke

namespace P256.Proofs.PublicPoint.Order

open Standards.SECG.ECC
open P256.Spec.Operations (domain)
open ProvableZdr.Spec.Gate

private theorem uncompressed_shape {pk : ByteArray} {q : Curve.Point}
    (decoded : Points.decodePublicKey domain (fun _ => none) pk = some q) :
    pk.size = 65 ∧ pk.data[0]? = some 4 := by
  unfold Points.decodePublicKey at decoded
  obtain ⟨p, raw, accepted⟩ := Option.bind_eq_some_iff.mp decoded
  unfold Points.decodePoint at raw
  dsimp only at raw
  split at raw
  · cases raw
    contradiction
  · split at raw
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      refine ⟨h.1.trans (by decide +kernel), ?_⟩
      obtain ⟨_, tag⟩ := h
      cases he : pk.data[0]? with
      | none => simp [he] at tag
      | some t => simpa only [he, Option.getD_some, Option.some.injEq] using congrArg some tag
    · split at raw
      · split at raw <;> contradiction
      · contradiction

theorem dh_isSome {sk pk : ByteArray} {d : Nat} {q : Curve.Point}
    (hs : Keys.decodeSecret domain sk = some d)
    (decoded : Points.decodePublicKey domain (fun _ => none) pk = some q) :
    (Hpke.dh sk pk).isSome = true := by
  obtain ⟨size, tag⟩ := uncompressed_shape decoded
  have hb : 0 < d ∧ d < domain.n := by
    simp only [Keys.decodeSecret] at hs
    split at hs
    · rename_i h
      cases hs
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      exact ⟨h.1.2, h.2⟩
    · contradiction
  have hn := decoded_scalarMul_ne_infinity decoded hb.1 hb.2
  cases he : Curve.scalarMul domain d q with
  | infinity => exact False.elim (hn he)
  | affine x y =>
    have ok : (pk.size == 65 && pk.data[0]? == some 4) = true := by rw [size, tag]; rfl
    simp only [Hpke.dh, ok, guard, pure, bind, Option.bind, decoded, Keys.sharedSecret, hs, he]
    rfl

end P256.Proofs.PublicPoint.Order
