import P256.Proofs.PublicKeyWrapper.Entry
import P256.Proofs.PublicKeyWrapper.Compute
import P256.Proofs.PublicKeyWrapper.Finish

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs

theorem public_key_correct [bindings : Bindings] {initial : RamState} {input : ByteArray}
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hMachine : SupportedIntegerMachineState bindings.processor initial)
    (hCall : ValidCall secretKeyPublicKey initial [input]) : Result initial input := by
  obtain ⟨slices,call⟩ := hCall
  obtain ⟨s,entry⟩ := entry_correct hBindings hMachine call
  obtain ⟨t,serialized⟩ := compute_correct hBindings hMachine call entry
  exact finish_correct hBindings hMachine call serialized

end P256.Proofs.PublicKeyWrapper
