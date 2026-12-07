import ProvableZdr.Spec.Gate.Hpke
import P256.Proofs.SecretKeyFromBytes.Model
import P256.Spec.Ecdh

namespace ProvableZdr.Gate.Proof.Crypto
open ProvableZdr.Spec.Gate Standards.SECG.ECC

theorem secretModel (seed : ByteArray) :
    P256.Spec.Keys.secretFromBytes #[seed] =
      (Keys.decodeSecret Hpke.domain seed).map (fun _ => seed) := by
  rw [P256.Proofs.SecretKeyFromBytes.secretFromBytes_eq_input]
  change _ = (P256.Spec.Keys.secretOfBytes seed).map _
  rw [P256.Proofs.SecretKeyFromBytes.secretOfBytes_eq]
  split <;> rfl

private theorem decodedScalar {sk : ByteArray} {d : Nat}
    (accepted : Keys.decodeSecret Hpke.domain sk = some d) : Hpke.fromBE sk = d := by
  simp only [Keys.decodeSecret] at accepted
  split at accepted <;> simp_all

theorem publicModel {sk result : ByteArray} (accepted : Hpke.publicKey sk = some result) :
    P256.Spec.Keys.publicKeyOfSecret #[sk] = result := by
  cases h : Keys.decodeSecret Hpke.domain sk with
  | none => simp [Hpke.publicKey, Keys.publicKey, h] at accepted
  | some d =>
    have eq := decodedScalar h
    change Points.encodePoint Hpke.domain false (Curve.scalarMul Hpke.domain (Hpke.fromBE sk) _) = _
    simpa [Hpke.publicKey, Keys.publicKey, h, eq] using accepted

private theorem uncompressedPoint (enc : ByteArray) (size : enc.size = 65) :
    P256.Spec.Points.decodePoint enc = Points.decodePoint Hpke.domain (fun _ => none) enc := by
  have width : (Hpke.domain.p.log2 + 8) / 8 = 32 := by decide +kernel
  simp only [P256.Spec.Points.decodePoint, size, Nat.reduceEqDiff, false_and, ite_false]
  unfold Points.decodePoint
  change (if enc == _ then _ else _) = (if enc == _ then _ else _)
  split <;> simp [size, show (P256.Spec.Operations.domain.p.log2 + 8) / 8 = 32 from width, width]

private theorem uncompressedPublic (enc : ByteArray) (size : enc.size = 65) :
    P256.Spec.Points.decodePublicKey enc =
      Points.decodePublicKey Hpke.domain (fun _ => none) enc := by
  unfold P256.Spec.Points.decodePublicKey Points.decodePublicKey
  rw [uncompressedPoint enc size]
  cases Points.decodePoint Hpke.domain (fun _ => none) enc with
  | none => rfl
  | some p => cases p <;> rfl

theorem sec1Model (enc : ByteArray) (size : enc.size = 65) :
    P256.Spec.Keys.publicKeyFromSec1 #[enc] =
      (Points.decodePublicKey Hpke.domain (fun _ => none) enc).map
        (Points.encodePoint Hpke.domain false) := by
  change (P256.Spec.Points.decodePublicKey enc).map _ = _
  rw [uncompressedPublic enc size]
  rfl

theorem ecdhModel {sk enc result : ByteArray} (accepted : Hpke.dh sk enc = some result) :
    P256.Spec.Ecdh.diffieHellman #[sk, enc] = result := by
  by_cases size : enc.size = 65
  · by_cases tag : enc.data[0]? = some 4
    · have hx : (Points.decodePublicKey Hpke.domain (fun _ => none) enc).bind
            (Keys.sharedSecret Hpke.domain sk) = some result := by
        simpa only [Hpke.dh, size, tag, BEq.rfl, Bool.and_self, guard, if_true, pure, bind, Option.bind, pure, Pure.pure] using accepted
      rw [← uncompressedPublic enc size] at hx
      change (match P256.Spec.Points.decodePoint enc with
        | some .infinity => none | p => p).bind _ = _ at hx
      change P256.Spec.Points.xBytes (Curve.scalarMul Hpke.domain (Hpke.fromBE sk)
        ((P256.Spec.Points.decodePoint enc).getD .infinity)) = _
      cases hp : P256.Spec.Points.decodePoint enc with
      | none => simp [hp] at hx
      | some p =>
        cases p with
        | infinity => simp [hp] at hx
        | affine x y =>
          simp [hp, Keys.sharedSecret] at hx
          cases hd : Keys.decodeSecret Hpke.domain sk with
          | none => simp [hd] at hx
          | some d =>
            rw [decodedScalar hd]
            simp [hd] at hx
            cases hm : Curve.scalarMul Hpke.domain d (.affine x y) with
            | infinity => simp [hm] at hx
            | affine px py => simpa [hm, P256.Spec.Points.xBytes, show Hpke.domain.p.log2 / 8 + 1 = 32 by decide +kernel] using hx
    · simp only [Hpke.dh, size, BEq.rfl, Bool.true_and, beq_iff_eq, tag, guard, ↓reduceIte, failure, bind, Option.bind] at accepted
      cases accepted
  · simp [Hpke.dh, size, guard, failure] at accepted

end ProvableZdr.Gate.Proof.Crypto
