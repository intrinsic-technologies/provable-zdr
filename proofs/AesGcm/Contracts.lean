import AesGcm.Spec

namespace AesGcm.Contracts

open AesGcm.Spec AesGcm.Spec.Program Prelude X86

/-- Statement of `AesGcm.Statements.aes128gcm_encrypt_in_place_writes_ciphertext_and_tag_or_fails_without_room` (vendored; see gateway/crypto/). -/
def aes128gcm_encrypt_in_place_writes_ciphertext_and_tag_or_fails_without_room : Prop :=
  ∀ [bindings : Machine.Bindings]
    {initial : Machine.RamState} {key : Vector UInt8 16} {nonce : Vector UInt8 12}
    {associatedData plaintext : ByteArray} {capacity : Nat}
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hMachine : SupportedIntegerMachineState bindings.processor initial)
    (hCall : InPlace.ValidCapacityCall aes128gcmEncryptInPlace initial key nonce
      associatedData plaintext capacity),
    ∃ (fuel : Nat) (final : Machine.RamState),
      UniqueExecution initial fuel final ∧
      SupportedIntegerMachineState bindings.processor final ∧
      MachineRamUnitStrideDecodable bindings final ∧
      CalleeSavedRegistersUnchanged initial final ∧
      DirectionFlagUnset final ∧
      match GCM.ciphertextAndTag .aes128 key nonce associatedData plaintext with
      | some (ciphertext, tag) =>
        if plaintext.size + 16 ≤ capacity then
          SuccessfulStatus final ∧
          MemoryWriteFrame initial final
            #v[InPlace.outputRegion initial (plaintext.size + 16),
              Stack.region initial aes128gcmEncryptInPlace.minStackBytes 16] ∧
          InPlace.readOutput initial final (plaintext.size + 16) =
            .ok (ciphertext ++ ⟨tag.toArray⟩)
        else
          FailureStatus final 1 ∧
          MemoryWriteFrame initial final
            #v[InPlace.outputRegion initial plaintext.size,
              Stack.region initial aes128gcmEncryptInPlace.minStackBytes 16] ∧
          InPlace.readOutput initial final plaintext.size = .ok ciphertext
      | none =>
        FailureStatus final 1 ∧
        MemoryWriteFrame initial final
          #v[Stack.region initial aes128gcmEncryptInPlace.minStackBytes 16]

/-- Statement of `AesGcm.Statements.aes128gcm_decrypt_in_place_writes_plaintext_or_rejects` (vendored; see gateway/crypto/). -/
def aes128gcm_decrypt_in_place_writes_plaintext_or_rejects : Prop :=
  ∀ [bindings : Machine.Bindings]
    {initial : Machine.RamState} {key : Vector UInt8 16} {nonce : Vector UInt8 12}
    {associatedData sealed : ByteArray}
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hMachine : SupportedIntegerMachineState bindings.processor initial)
    (hCall : InPlace.ValidCall aes128gcmDecryptInPlace initial key nonce
      associatedData sealed sealed.size sealed.size),
    ∃ (fuel : Nat) (final : Machine.RamState),
      UniqueExecution initial fuel final ∧
      SupportedIntegerMachineState bindings.processor final ∧
      MachineRamUnitStrideDecodable bindings final ∧
      CalleeSavedRegistersUnchanged initial final ∧
      DirectionFlagUnset final ∧
      match GCM.authenticPlaintextOfCiphertextWithTag .aes128 key nonce associatedData
          sealed with
      | some plaintext =>
        SuccessfulStatus final ∧
        MemoryWriteFrame initial final
          #v[InPlace.outputRegion initial (sealed.size - 16),
            Stack.region initial aes128gcmDecryptInPlace.minStackBytes] ∧
        InPlace.readOutput initial final (sealed.size - 16) = .ok plaintext
      | none =>
        FailureStatus final 1 ∧
        MemoryWriteFrame initial final
          #v[Stack.region initial aes128gcmDecryptInPlace.minStackBytes]

end AesGcm.Contracts
