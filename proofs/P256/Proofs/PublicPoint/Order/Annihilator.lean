import P256.Proofs.PublicPoint.Order.Counting

namespace P256.Proofs.PublicPoint.Order

open Standards.SECG.ECC
open P256.Spec.Operations (domain)
open P256.Proofs.Projective P256.Proofs.Projective.Multiply.Group
open Algebra Lean.Grind Fin.NatCast Fin.IntCast

private theorem encode_decode (p : Affine.Point Fp) : encodePoint (decodePoint p) = p := by
  cases p with
  | infinity => rfl
  | affine x y =>
    change Affine.Point.affine (x.val : Fp) (y.val : Fp) = _
    congr 1
    · exact Fin.ext (Nat.mod_eq_of_lt x.isLt)
    · exact Fin.ext (Nat.mod_eq_of_lt y.isLt)

private def inversePoint (q : Carrier) : Carrier :=
  ⟨decodePoint (Affine.neg (encodePoint q.val)), decode_onCurve _
    (Affine.neg_onCurve _ _ _ (encode_onCurve _ q.property))⟩

private theorem plus_inverse (q : Carrier) : plus q (inversePoint q) = zero := by
  apply Subtype.ext
  have h := encode_add q.val (inversePoint q).val q.property (inversePoint q).property
  change encodePoint _ = Affine.add _ _ (encodePoint (decodePoint _)) at h
  rw [encode_decode, Affine.add_neg_cancel] at h
  have he := congrArg decodePoint h
  rw [decode_encode _ (p256_add_closed _ _ q.property (inversePoint q).property)] at he
  exact he

private theorem undo (q a : Carrier) : plus (inversePoint q) (plus q a) = a := by
  rw [← plus_assoc, plus_comm (inversePoint q) q, plus_inverse]
  rfl

theorem list_length_kills (points : List Carrier) (points_nodup : points.Nodup)
    (mem_points : ∀ q, q ∈ points) (q : Carrier) : times q points.length = zero := by
  have hn : (points.map (plus q)).Nodup := by
    apply List.pairwise_map.mpr
    apply points_nodup.imp
    intro a b hab he
    exact hab (by simpa only [undo] using congrArg (plus (inversePoint q)) he)
  have perm : (points.map (plus q)).Perm points := by
    apply (List.perm_ext_iff_of_nodup hn points_nodup).mpr
    intro a
    refine ⟨fun _ => mem_points _, fun _ => List.mem_map.mpr ?_⟩
    refine ⟨plus (inversePoint q) a, mem_points _, ?_⟩
    rw [← plus_assoc, plus_inverse]
    rfl
  have ht := total_perm perm
  rw [total_translate] at ht
  have he := congrArg (fun b => plus b (inversePoint (total points))) ht
  simpa only [plus_assoc, plus_inverse, plus_zero] using he

end P256.Proofs.PublicPoint.Order
