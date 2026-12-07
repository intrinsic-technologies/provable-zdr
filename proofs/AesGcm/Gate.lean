import AesGcm.Contracts

/-! The System V calls made by the gate's AES-128-GCM adapters (SPEC §4.5).
The status and frames describe the extracted entry up to its return to the caller.
The Rust caller handles a short input before calling open and wipes the buffer after rejection. -/

namespace AesGcm.Gate

open AesGcm.Spec AesGcm.Spec.Program Prelude X86

/-- At the decrypt entry, the caller's `rc == 0` agrees with GCM authentication. -/
def GcmOpen : Prop :=
  ∀ [bindings : Machine.Bindings] {initial : Machine.RamState} {key : Vector UInt8 16}
    {nonce : Vector UInt8 12} {aad sealed : ByteArray},
    MachineRamUnitStrideDecodable bindings initial →
    SupportedIntegerMachineState bindings.processor initial →
    InPlace.ValidCall aes128gcmDecryptInPlace initial key nonce aad sealed
      sealed.size sealed.size →
    ∃ fuel final, UniqueExecution initial fuel final ∧
      SupportedIntegerMachineState bindings.processor final ∧
      MachineRamUnitStrideDecodable bindings final ∧ CalleeSavedRegistersUnchanged initial final ∧
      DirectionFlagUnset final ∧
      (((final.regValue .rax).setWidth 32 == 0) =
        (GCM.authenticPlaintextOfCiphertextWithTag .aes128 key nonce aad sealed).isSome) ∧
      match GCM.authenticPlaintextOfCiphertextWithTag .aes128 key nonce aad sealed with
      | some plaintext =>
        MemoryWriteFrame initial final
          #v[InPlace.outputRegion initial (sealed.size - 16), Stack.region initial 2976] ∧
        InPlace.readOutput initial final (sealed.size - 16) = .ok plaintext
      | none => FailureStatus final 1 ∧ MemoryWriteFrame initial final #v[Stack.region initial 2976]

theorem gcm_open_of_contract
    (decrypt : Contracts.aes128gcm_decrypt_in_place_writes_plaintext_or_rejects) : GcmOpen := by
  intro bindings initial key nonce aad sealed hb hm call
  obtain ⟨fuel, final, run, machine, stride, saved, df, result⟩ := decrypt hb hm call
  refine ⟨fuel, final, run, machine, stride, saved, df, ?_⟩
  cases h : GCM.authenticPlaintextOfCiphertextWithTag .aes128 key nonce aad sealed with
  | none =>
    rw [h] at result
    have status : (final.regValue .rax).setWidth 32 = 1 := result.1
    exact ⟨by rw [status]; decide, result⟩
  | some plaintext =>
    rw [h] at result
    have status : (final.regValue .rax).setWidth 32 = 0 := result.1
    exact ⟨by simp [status], result.2⟩

/-- The seal caller passes exactly the plaintext length plus 16 as capacity.
The validity bounds imply the standard model accepts both input lengths. -/
def GcmSeal : Prop :=
  ∀ [bindings : Machine.Bindings] {initial : Machine.RamState} {key : Vector UInt8 16}
    {nonce : Vector UInt8 12} {aad plaintext : ByteArray},
    MachineRamUnitStrideDecodable bindings initial →
    SupportedIntegerMachineState bindings.processor initial →
    InPlace.ValidCapacityCall aes128gcmEncryptInPlace initial key nonce aad plaintext
      (plaintext.size + 16) →
    ∃ fuel final ciphertext tag, UniqueExecution initial fuel final ∧
      SupportedIntegerMachineState bindings.processor final ∧
      MachineRamUnitStrideDecodable bindings final ∧ CalleeSavedRegistersUnchanged initial final ∧
      DirectionFlagUnset final ∧ SuccessfulStatus final ∧
      GCM.ciphertextAndTag .aes128 key nonce aad plaintext = some (ciphertext, tag) ∧
      InPlace.readOutput initial final (plaintext.size + 16) = .ok (ciphertext ++ ⟨tag.toArray⟩) ∧
      MemoryWriteFrame initial final
        #v[InPlace.outputRegion initial (plaintext.size + 16), Stack.region initial 2976 16]

theorem gcm_seal_of_contract
    (encrypt : Contracts.aes128gcm_encrypt_in_place_writes_ciphertext_and_tag_or_fails_without_room) :
    GcmSeal := by
  intro bindings initial key nonce aad plaintext hb hm call
  obtain ⟨fuel, final, run, machine, stride, saved, df, result⟩ := encrypt hb hm call
  cases model : GCM.ciphertextAndTag .aes128 key nonce aad plaintext with
  | none =>
    have ha : (initial.regValue .rdx).toNat + aad.size < 2^32 := call.associatedDataInMemory.2.1
    have hp : (initial.regValue .r8).toNat + (plaintext.size + 16) < 2^32 :=
      call.outputInMemory.1.2.1
    have ok : GCM.lengthsSupported aad.size plaintext.size = true := by
      have plen : 8 * plaintext.size ≤ 8 * GCM.maxMessageBytes := by
        unfold GCM.maxMessageBytes
        omega
      have alen : 8 * aad.size ≤ 8 * GCM.maxAssociatedDataBytes := by
        unfold GCM.maxAssociatedDataBytes
        omega
      simp [GCM.lengthsSupported, GCM.supportedLengths, plen, alen]
    simp [GCM.ciphertextAndTag, ok] at model
  | some pair =>
    obtain ⟨ciphertext, tag⟩ := pair
    rw [model] at result
    simp only [Nat.le_refl, ite_true] at result
    exact ⟨fuel, final, ciphertext, tag, run, machine, stride, saved, df, result.1,
      rfl, result.2.2, result.2.1⟩

end AesGcm.Gate
