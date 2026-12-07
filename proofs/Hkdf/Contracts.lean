import Hkdf.Spec

namespace Hkdf.Contracts

open Hkdf.Spec Hkdf.Spec.Program Prelude X86

/-- Statement of `Hkdf.Statements.hkdf_sha256_extract_writes_prk_of_salt_and_ikm` (vendored; see gateway/crypto/). -/
def hkdf_sha256_extract_writes_prk_of_salt_and_ikm : Prop :=
  ∀ [bindings : Machine.Bindings]
    {initial : Machine.RamState} {salt : Option ByteArray} {ikm : Array Input}
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hMachine : SupportedIntegerMachineState bindings.processor initial)
    (hCall : ValidExtractCall hkdfSha256Extract initial salt ikm),
    ∃ (fuel : Nat) (final : Machine.RamState),
      UniqueExecution initial fuel final ∧
      SupportedIntegerMachineState bindings.processor final ∧
      MachineRamUnitStrideDecodable bindings final ∧
      CalleeSavedRegistersUnchanged initial final ∧
      DirectionFlagUnset final ∧
      MemoryWriteFrame initial final
        #v[outputRegion initial hkdfSha256Extract,
          Stack.region initial hkdfSha256Extract.minStackBytes] ∧
      readOutput (outputRegion initial hkdfSha256Extract) final.external =
        .ok (RFC5869.extract .sha256 salt (concatenation ikm))

/-- Statement of `Hkdf.Statements.hkdf_sha256_expand_writes_okm_or_rejects_lengths` (vendored; see gateway/crypto/). -/
def ExpandFromPrk : Prop :=
  ∀ [bindings : Machine.Bindings]
    {initial : Machine.RamState} {prk : ByteArray} {info : Array Input} {okmLength : Nat}
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hMachine : SupportedIntegerMachineState bindings.processor initial)
    (hCall :
      ValidExpandCall Extracted.hkdfSha256ExpandAddress
        hkdfSha256ExpandMinStackBytes initial prk info okmLength),
    ∃ (fuel : Nat) (final : Machine.RamState),
      UniqueExecution initial fuel final ∧
      SupportedIntegerMachineState bindings.processor final ∧
      MachineRamUnitStrideDecodable bindings final ∧
      CalleeSavedRegistersUnchanged initial final ∧
      DirectionFlagUnset final ∧
      match RFC5869.expandFromPrk .sha256 prk (concatenation info) okmLength with
      | .ok okm =>
        SuccessfulStatus final ∧
        MemoryWriteFrame initial final
          #v[expandOutputRegion initial okmLength,
            Stack.region initial hkdfSha256ExpandMinStackBytes] ∧
        readOutput (expandOutputRegion initial okmLength) final.external = .ok okm
      | .error .invalidPrkLength =>
        FailureStatus final invalidPrkLengthStatus ∧
        MemoryWriteFrame initial final #v[Stack.region initial hkdfSha256ExpandMinStackBytes]
      | .error .invalidLength =>
        FailureStatus final invalidLengthStatus ∧
        MemoryWriteFrame initial final #v[Stack.region initial hkdfSha256ExpandMinStackBytes]

end Hkdf.Contracts
