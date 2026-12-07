import P256.Proofs.PublicKeyWrapper.Finish.Tail.ZeroRun
import P256.Proofs.PublicKeyWrapper.Finish.Tail.Store
import P256.Proofs.PublicKeyWrapper.Finish.Tail.Restore
import P256.Proofs.Program.Output

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Finish

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program

theorem tail_correct [bindings : Bindings] {initial s : RamState} {input : ByteArray}
    {slices : Array Input}
    (hb : MachineRamUnitStrideDecodable bindings initial)
    (hm : SupportedIntegerMachineState bindings.processor initial)
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    (copied : Copied initial s input) : Result initial input := by
  have size : (Keys.publicKeyOfSecret #[input]).size = 65 := copied.bytes.1
  have pre := pre_of_call call size
  have boundary := initial_boundary call hm hb
  obtain ⟨ret,eq,low,outside⟩ := call.returnAddress
  rw [boundary] at eq
  cases eq
  obtain ⟨a,sa⟩ := Tail.zero_run pre copied outside
  obtain ⟨d,sd,zero,length⟩ := Tail.finish_store pre sa outside
  obtain ⟨u,run,machine,bindingsSupported,saved,df,memory,rax⟩ := Tail.restore pre sd outside low
  obtain ⟨n,execution⟩ := sd.execution
  obtain ⟨fuel,unique⟩ := (execution.returns run).unique_of_boundary boundary
  refine ⟨fuel,u,unique,machine,bindingsSupported,saved,df,?_,size,?_,?_⟩
  · unfold SuccessfulStatus
    rw [rax, zero]
    rfl
  · intro x hx
    rw [memory]
    exact sd.frame x hx
  · apply readOutput_of_bytes (by rw [size]; decide)
    · change Bytes u.external (initial.regValue .rcx) 8
        (storedByte (BitVec.ofNat 64 (Keys.publicKeyOfSecret #[input]).size))
      rw [memory,size]
      have allocated := (sd.output_writable pre).add 0 (len := 8) (by decide)
      have bytes := Bytes.of_memLoad (n := 64) (by
        intro i hi
        simpa only [BitVec.add_zero] using allocated.mem i hi)
      rw [length] at bytes
      exact bytes
    · intro i hi
      change u.external[initial.regValue .rcx+8+BitVec.ofNat 64 i]? = _
      rw [memory]
      have bytes := sd.bytes.2 ⟨i,hi⟩
      change d.external[BitVec.ofNat 64 ((initial.regValue .rcx+8).toNat+i)]? = _ at bytes
      simp only [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] at bytes
      have hi' : i < (Keys.publicKeyOfSecret #[input]).data.size := hi
      rw [getElem!_pos (Keys.publicKeyOfSecret #[input]).data i hi']
      exact bytes

end P256.Proofs.PublicKeyWrapper.Finish
