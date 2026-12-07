import ProvableZdr.Spec.Gate.Hpke
import AesGcm.Spec.GCM

namespace ProvableZdr.Gate.Proof.Crypto.GcmModel
open ProvableZdr.Spec.Gate Standards.NIST
private abbrev raw {n : Nat} (v : Vector UInt8 n) : ByteArray := ⟨v.toArray⟩

private theorem ivRoundTrip {α : Type} {n : Nat} (v : Vector UInt8 n)
    (f : (m : Nat) → Vector UInt8 m → α) : f _ v.toArray.toVector = f n v := by
  cases v with
  | mk a size => subst n; rfl

private theorem lengths (a p : Nat) :
    (GCM.SupportedLengths.maximum.A (8*a) && GCM.SupportedLengths.maximum.P (8*p)) =
      AesGcm.Spec.GCM.lengthsSupported a p := by
  apply Bool.eq_iff_iff.mpr
  change (decide (8*a ≤ 18446744073709551615) && decide (8*p ≤ 549755813632)) = true ↔
    (decide (8*p ≤ 549755813632) && decide (8*a ≤ 18446744073709551608)) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

private def cipherFor (key : ByteArray) : Option (Vector Bool 128 → Vector Bool 128) :=
  if h : key.data.size = 16 then
    some (AesGcm.Spec.GCM.forwardCipher .aes128 ⟨key.data, h⟩)
  else none

private theorem cipherFor_raw (k : Vector UInt8 16) :
    cipherFor (raw k) = some (AesGcm.Spec.GCM.forwardCipher .aes128 k) := by
  unfold cipherFor
  simp only [dite_eq_left k.size_toArray]
  rfl

private def encrypt {n : Nat} (enc : Vector Bool 128 → Vector Bool 128) (iv : Vector UInt8 n)
    (aad plain : ByteArray) : ByteArray :=
  let (c,t) := GCM.GCM_AE enc 128 (GCM.bitsOfBytes iv)
    (AesGcm.Spec.GCM.bitsOfByteArray plain) (AesGcm.Spec.GCM.bitsOfByteArray aad)
  ⟨(GCM.bytesOfBits c).toArray ++ (GCM.bytesOfBits (k := 16) t).toArray⟩

theorem sealMessage (k : Vector UInt8 16) (iv : Vector UInt8 12) (aad plain : ByteArray) :
    Hpke.gcmSeal (raw k) (raw iv) aad plain =
      (AesGcm.Spec.GCM.ciphertextAndTag .aes128 k iv aad plain).map
        (fun ct => ct.1 ++ raw ct.2) := by
  change (do
    guard ((raw iv).size == 12 && GCM.SupportedLengths.maximum.A (8*aad.size) &&
      GCM.SupportedLengths.maximum.P (8*plain.size))
    let enc ← cipherFor (raw k)
    return encrypt enc iv.toArray.toVector aad plain) = _
  simp only [show ((raw iv).size == 12) = true from beq_iff_eq.mpr iv.size_toArray,
    Bool.true_and, lengths, cipherFor_raw]
  have ivEq := ivRoundTrip iv (fun _ v => encrypt (AesGcm.Spec.GCM.forwardCipher .aes128 k) v aad plain)
  unfold AesGcm.Spec.GCM.ciphertextAndTag
  split <;> rename_i good
  · simp only [good, guard, ite_true, pure, bind, Option.bind, Option.map_some]
    rw [ivEq]
    apply congrArg some
    apply ByteArray.ext
    rw [ByteArray.data_append]
    rfl
  · simp [good, guard, failure]

private def decrypt {n m : Nat} (enc : Vector Bool 128 → Vector Bool 128)
    (limits : GCM.SupportedLengths) (iv : Vector UInt8 n) (aad c : ByteArray) (tag : Vector UInt8 m) :
    Option ByteArray :=
  (GCM.GCM_AD enc 128 limits (GCM.bitsOfBytes iv) (AesGcm.Spec.GCM.bitsOfByteArray c)
    (AesGcm.Spec.GCM.bitsOfByteArray aad) (GCM.bitsOfBytes tag)).map AesGcm.Spec.GCM.byteArrayOfBits

private theorem decrypt_lengths (k : Vector UInt8 16) (iv : Vector UInt8 12)
    (aad c : ByteArray) (tag : Vector UInt8 16) :
    decrypt (AesGcm.Spec.GCM.forwardCipher .aes128 k) .maximum iv aad c tag =
      AesGcm.Spec.GCM.authenticPlaintext .aes128 k iv aad c tag := by
  unfold decrypt AesGcm.Spec.GCM.authenticPlaintext GCM.GCM_AD
  have same : (GCM.SupportedLengths.maximum.IV 96 ∧ GCM.SupportedLengths.maximum.A (8*aad.size) ∧
      GCM.SupportedLengths.maximum.P (8*c.size) ∧ 128 = (128 : Fin 129).val) ↔
      (AesGcm.Spec.GCM.supportedLengths.IV 96 ∧ AesGcm.Spec.GCM.supportedLengths.A (8*aad.size) ∧
      AesGcm.Spec.GCM.supportedLengths.P (8*c.size) ∧ 128 = (128 : Fin 129).val) := by
    change (true = true ∧ decide (8*aad.size ≤ 18446744073709551615) = true ∧
      decide (8*c.size ≤ 549755813632) = true ∧ _) ↔ (true = true ∧
      decide (8*aad.size ≤ 18446744073709551608) = true ∧
      decide (8*c.size ≤ 549755813632) = true ∧ _)
    simp only [true_and, decide_eq_true_eq]
    omega
  by_cases ok : GCM.SupportedLengths.maximum.IV 96 ∧ GCM.SupportedLengths.maximum.A (8*aad.size) ∧
      GCM.SupportedLengths.maximum.P (8*c.size) ∧ 128 = (128 : Fin 129).val
  · rw [dif_pos ok, dif_pos (same.mp ok)]
  · rw [dif_neg ok, dif_neg (fun h => ok (same.mpr h))]

theorem openMessage (k : Vector UInt8 16) (iv : Vector UInt8 12) (aad sealed : ByteArray) :
    Hpke.gcmOpen (raw k) (raw iv) aad sealed =
      AesGcm.Spec.GCM.authenticPlaintextOfCiphertextWithTag .aes128 k iv aad sealed := by
  let c := sealed.extract 0 (sealed.size-16)
  let suffix := sealed.extract (sealed.size-16) sealed.size
  change (do
    guard ((raw iv).size == 12 && sealed.size ≥ 16)
    let enc ← cipherFor (raw k)
    let p ← GCM.GCM_AD enc 128 .maximum (GCM.bitsOfBytes iv.toArray.toVector)
      (AesGcm.Spec.GCM.bitsOfByteArray c) (AesGcm.Spec.GCM.bitsOfByteArray aad)
      (GCM.bitsOfBytes suffix.data.toVector)
    return AesGcm.Spec.GCM.byteArrayOfBits p) = _
  unfold AesGcm.Spec.GCM.authenticPlaintextOfCiphertextWithTag
  simp only [cipherFor_raw, show ((raw iv).size == 12) = true from beq_iff_eq.mpr iv.size_toArray,
    Bool.true_and]
  by_cases enough : 16 ≤ sealed.size
  · simp only [decide_eq_true enough, guard, ite_true, pure, bind, Option.bind, dite_eq_left enough]
    let tag : Vector UInt8 16 := Vector.ofFn fun i => sealed[sealed.size - 16 + i.val]'(by omega)
    have eq : suffix = raw tag := by
      apply ByteArray.ext_getElem
      · change (sealed.extract _ _).size = tag.toArray.size
        rw [ByteArray.size_extract, tag.size_toArray, Nat.min_self]
        omega
      · intro i h1 h2
        simp [suffix, raw, tag, ByteArray.getElem_extract, ByteArray.getElem_eq_getElem_data]
    let enc := AesGcm.Spec.GCM.forwardCipher .aes128 k
    refine Eq.trans (b := decrypt enc .maximum iv.toArray.toVector aad c suffix.data.toVector) ?_ ?_
    · unfold decrypt
      cases h : GCM.GCM_AD enc 128 .maximum (GCM.bitsOfBytes iv.toArray.toVector)
        (AesGcm.Spec.GCM.bitsOfByteArray c) (AesGcm.Spec.GCM.bitsOfByteArray aad)
        (GCM.bitsOfBytes suffix.data.toVector) <;> simp_all only [enc, Option.map_none, Option.map_some]
    · rw [eq, ivRoundTrip iv (fun _ v => decrypt enc .maximum v aad c (raw tag).data.toVector),
      ivRoundTrip tag (fun _ v => decrypt enc .maximum iv aad c v)]
      exact decrypt_lengths k iv aad c tag
  · simp [enough, guard, failure]

end ProvableZdr.Gate.Proof.Crypto.GcmModel
