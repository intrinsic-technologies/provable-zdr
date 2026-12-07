import P256.Proofs.PublicKeyWrapper.Compute.Tag.Range
import P256.Proofs.PublicKeyWrapper.Compute.Tag.RangeBranch
import P256.Proofs.PublicKeyWrapper.Compute.Tag.ZeroCheck
import P256.Proofs.PublicKeyWrapper.Compute.Tag.ZeroBranch
import P256.Proofs.PublicKeyWrapper.Model

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Compute

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program
open P256.Proofs.SecretKeyFromBytes.Scalar (Nat256At)
open Tag

theorem tag_branch [Bindings] {initial s : RamState} {input : ByteArray}
    {slices : Array Input}
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    (entry : DecoderEntry initial s input) (outside : ¬ InProgram (returnBoundary initial).rip) :
    ∃ t, State initial t 344 ∧ t.RIP = 0x101f60 ∧
      Nat256At t (stackPtr initial-272) (Arith.uint input) := by
  obtain ⟨size,positive,bound⟩ := (arguments_iff input).mp call.argumentsValid
  obtain ⟨a,decoded⟩ := scalar_decode call entry outside
  obtain ⟨b,compared⟩ := scalar_range call decoded outside
  obtain ⟨c,stateC,ripC,raxC,agC⟩ := choice_call call compared.toState outside 0x1ef3 0x17178
    (by decide) (by decide +kernel) (by decide +kernel) compared.rip
  have statusC : (Operand.reg 0 : Operand 8).read c = 1 := by
    have di : b.regValue .rdi = 1 := by simpa only [ite_eq_left bound] using compared.valid
    change (c.regValue .rax).setWidth 8 = _
    rw [raxC]
    change (((b.regValue .rdi).setWidth 8).setWidth 64).setWidth 8 = _
    rw [di]
    rfl
  obtain ⟨d,runD,readyD,ripD,agD⟩ := range_branch
    (readyToStep stateC.machine stateC.bindingsSupported) stateC.loaded ripC statusC outside
  have stateD := stateC.after_effect call runD readyD agD
    (by simp [WritesWithin,Component.Covers])
    ((agD.read (n:=64) (r:=4) (by simp)).trans stateC.rsp) (by simp) (by simp)
  have preserved := agC.trans agD
  obtain ⟨e,prepared⟩ := prepare call stateD outside ripD
    (Nat.lt_trans bound (show Operations.domain.n < 2^256 by decide +kernel))
    ((preserved.read (n:=64) (r:=15) (by simp [choiceClobbers])).trans compared.limb0)
    ((preserved.read (n:=64) (r:=12) (by simp [choiceClobbers])).trans compared.limb1)
    ((preserved.read (n:=64) (r:=13) (by simp [choiceClobbers])).trans compared.limb2)
    ((preserved.read (n:=64) (r:=5) (by simp [choiceClobbers])).trans compared.limb3)
  obtain ⟨f,stateF,ripF,raxF,scalarF⟩ := check_zero call outside prepared positive
  have statusF : (Operand.reg 0 : Operand 8).read f = 0 := by
    change (f.regValue .rax).setWidth 8 = _
    rw [raxF]
    rfl
  obtain ⟨t,runT,readyT,ripT,agT⟩ := zero_branch
    (readyToStep stateF.machine stateF.bindingsSupported) stateF.loaded ripF statusF outside
  have stateT := stateF.after_effect call runT readyT agT
    (by simp [WritesWithin,Component.Covers])
    ((agT.read (n:=64) (r:=4) (by simp)).trans stateF.rsp) (by simp) (by simp)
  have memory := agT.external (by simp [Component.Covers])
  exact ⟨t,stateT,ripT,⟨scalarF.1,fun i hi => by rw [memory]; exact scalarF.2 i hi⟩⟩

end P256.Proofs.PublicKeyWrapper.Compute
