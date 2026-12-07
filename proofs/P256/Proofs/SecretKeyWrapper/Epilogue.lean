import P256.Proofs.SecretKeyWrapper.Epilogue.Branch
import P256.Proofs.SecretKeyWrapper.Epilogue.Restore
import P256.Proofs.SecretKeyWrapper.Epilogue.Success

set_option autoImplicit false

namespace P256.Proofs.SecretKeyWrapper.Epilogue

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem reject [bindings : Bindings] {initial t : RamState}
    (state : State initial t) (stack : Stack.Valid initial 560)
    (outside : ¬ InProgram (returnBoundary initial).rip)
    (low : (returnBoundary initial).rip.toNat < 2^32)
    (rip : t.RIP = 0x101c08) :
    ∃ u, Returns (returnBoundary initial) 9 t u ∧
      SupportedIntegerMachineState bindings.processor u ∧
      MachineRamUnitStrideDecodable bindings u ∧
      CalleeSavedRegistersUnchanged initial u ∧ DirectionFlagUnset u ∧
      FailureStatus u invalidSecretKeyStatus ∧ u.external = t.external := by
  obtain ⟨b, hb, sb, ipb, axb, mb⟩ := reject_branch state outside rip
  obtain ⟨u, hu, machine, bindingsSupported, saved, direction, memory, ax⟩ :=
    restore stack sb.bindingsSupported sb.machine sb.loaded sb.directionFlag
      sb.allocated sb.rsp sb.saved sb.returnAddress ipb outside low
  refine ⟨u, hb.returns hu, machine, bindingsSupported, saved, direction,
    ?_, memory.trans mb⟩
  have hax := ax.trans axb
  change (u.regValue .rax).setWidth 32 = 1
  rw [hax]
  rfl

end P256.Proofs.SecretKeyWrapper.Epilogue
