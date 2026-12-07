import P256.Proofs.SecretKeyWrapper.Epilogue
import P256.Proofs.SecretKeyWrapper.Pre
import P256.Proofs.SecretKeyFromBytes.Model

set_option autoImplicit false

namespace P256.Proofs.SecretKeyWrapper

open P256.Spec P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem reject_from_entry [bindings : Bindings] {initial s : RamState}
    {input : ByteArray} {slices : Array Input}
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hMachine : SupportedIntegerMachineState bindings.processor initial)
    (hCall : ValidCallWithSlices secretKeyFromBytes initial [input] slices)
    (entry : InlineDecoded initial s input)
    (hmodel : Keys.secretOfBytes input = none) : InlineResult initial input := by
  have hb := initial_boundary hCall hMachine hBindings
  obtain ⟨boundary, he, low, outside⟩ := hCall.returnAddress
  rw [hb] at he
  cases he
  have rip : s.RIP = 0x101c08 := by simpa only [hmodel] using entry.result
  obtain ⟨u,hu,hm,hbind,saved,df,status,memory⟩ :=
    Epilogue.reject (Epilogue.State.of_inline entry.toInlineState)
      hCall.stackAvailable.1 outside low rip
  obtain ⟨n,execution⟩ := entry.execution
  obtain ⟨fuel,unique⟩ := (execution.returns hu).unique_of_boundary hb
  refine ⟨fuel,u,unique,hm,hbind,saved,df,?_⟩
  have model : Keys.secretFromBytes #[input] = none := by
    change (Keys.secretOfBytes input).map Keys.octets32 = none
    rw [hmodel]
    rfl
  rw [model]
  refine ⟨status,?_⟩
  intro address ha
  change u.external[address]? = initial.external[address]?
  rw [memory]
  exact entry.frame address ha

end P256.Proofs.SecretKeyWrapper
