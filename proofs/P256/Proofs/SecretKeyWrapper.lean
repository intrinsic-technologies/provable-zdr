import P256.Proofs.SecretKeyWrapper.Entry
import P256.Proofs.SecretKeyWrapper.Accepted
import P256.Proofs.SecretKeyFromBytes.Correct

set_option autoImplicit false

namespace P256.Proofs.SecretKeyWrapper

open P256.Spec P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem correct [bindings : Bindings] {initial : RamState} {input : ByteArray}
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hMachine : SupportedIntegerMachineState bindings.processor initial)
    (hCall : ValidCall secretKeyFromBytes initial [input]) : InlineResult initial input := by
  obtain ⟨s, entry⟩ := inline_entry_correct (bindings := bindings) initial input hBindings hMachine hCall
  obtain ⟨t, decoded⟩ := SecretKeyFromBytes.inline_decode_correct bindings initial s input
    hBindings hMachine hCall entry
  exact inline_finish_correct bindings initial t input hBindings hMachine hCall decoded

end P256.Proofs.SecretKeyWrapper
