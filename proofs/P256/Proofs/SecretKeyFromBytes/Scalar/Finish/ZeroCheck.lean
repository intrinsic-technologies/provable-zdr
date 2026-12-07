import P256.Proofs.SecretKeyFromBytes.Scalar.Finish.Choice
import P256.Proofs.SecretKeyFromBytes.Scalar.Finish.ZeroCheck.Equality
import P256.Proofs.Common.Instructions.ByteOps.Effects
import P256.Proofs.Common.Instructions.MovzxByte

set_option autoImplicit false

open P256.Proofs.Program (CalleePre boundary_ne_program inProgram_of_textOffset programLoaded_codeIn programText_slice readyToStep)

namespace P256.Proofs.SecretKeyFromBytes.Scalar.Finish

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem check_after_equal [bindings : Bindings] {s t v : RamState} {input : ByteArray} {d : Nat}
    (hc : ValidCall secretKeyFromBytes s [input])
    (hb0 : MachineRamUnitStrideDecodable bindings s)
    (hm0 : SupportedIntegerMachineState bindings.processor s)
    (state : PreparedState s t d) (vst : Stage s v) (vrip : v.RIP = 0x101bfa)
    (value : (v.regValue .rax).setWidth 8 = (if d=0 then 1 else 0))
    (eqframe : AgreesExcept ([.mem (stackPtr s-224) 8,.reg 4] ++ Equal.clobbers) t v) :
    ∃ u, (∃ b, Advances (returnBoundary s) 2 v b ∧ Stage s b ∧ b.RIP = 0x101bff) ∧
      Advances (returnBoundary s) 8 v u ∧ CheckedState s u d := by
  obtain ⟨slices,call⟩ := hc
  have hc : ValidCall secretKeyFromBytes s [input] := ⟨slices,call⟩
  have hout := P256.Proofs.Program.outer_boundary call hm0 hb0
  obtain ⟨a, ha, ra, ea⟩ := (P256.Proofs.Common.Instructions.ByteOps.ByteOps.and_al_imm8_effect_step 0x101bfa 1).advances
    (readyToStep vst.machine vst.bindingsSupported)
    (programText_slice (programLoaded_codeIn vst.loaded) 0x1bfa _ (by decide) (by decide +kernel))
    vrip (boundary_ne_program hout (inProgram_of_textOffset 0x1bfc (by decide)))
  have fa : AgreesExcept [.reg 0, .flags, .rip] v a := ea.agrees
  have memorya := fa.external (by simp [Component.Covers])
  have al : (Operand.reg 0 : Operand 8).read a = if d = 0 then 1 else 0 := by
    have h := ea.writes
    change a.regValue .rax = mergeGPR 8 ((v.regValue .rax).setWidth 8 &&& 1) (v.regValue .rax) at h
    change (a.regValue .rax).setWidth 8 = _
    rw [h, P256.Proofs.Common.Instructions.ByteOps.ByteOps.mergeGPR_low8, value]
    split <;> decide +kernel
  obtain ⟨b, hb, rb, eb⟩ :=
    (P256.Proofs.Common.Instructions.MovzxByte.movzx_r32_r8_effect_step 0x101bfc 0xf8 (by decide) (by decide)).advances ra
      (programText_slice ((programLoaded_codeIn vst.loaded).of_external_eq memorya)
        0x1bfc _ (by decide) (by decide +kernel)) ea.rip
      (boundary_ne_program hout (inProgram_of_textOffset 0x1bff (by decide)))
  have fb : AgreesExcept [.reg 7, .rip] a b := eb.agrees
  have f : AgreesExcept [.reg 0, .reg 7, .flags, .rip] v b :=
    (fa.trans fb).mono (by simp)
  have bst := vst.after_registers hc (ha.trans hb) rb f
    (by simp [Component.Covers]) (by simp) (by simp) (by simp)
  have bdi : b.regValue .rdi = if d = 0 then 1 else 0 := by
    have h : b.regValue .rdi = ((Operand.reg 0 : Operand 8).read a).setWidth 64 := eb.writes
    rw [h, al]
    split <;> decide +kernel
  obtain ⟨u, _, six, ust, urip, uax, uf⟩ := choice_call_exact hc hb0 hm0 bst 0x1bff 0x1746c
    (by decide) (by decide +kernel) (by decide +kernel) eb.rip
  refine ⟨u,⟨b,ha.trans hb,bst,eb.rip⟩,(ha.trans hb).trans six,ust,urip,?_,?_,?_,?_,?_⟩
  · rw [uax]
    change ((b.regValue .rdi).setWidth 8).setWidth 64 = _
    rw [bdi]
    split <;> decide +kernel
  · exact (uf.read (n:=64) (r:=15) (by simp [choiceClobbers])).trans
      ((f.read (n:=64) (r:=15) (by simp)).trans
      ((eqframe.read (n:=64) (r:=15) (by simp [Equal.clobbers])).trans state.limb0))
  · exact (uf.read (n:=64) (r:=12) (by simp [choiceClobbers])).trans
      ((f.read (n:=64) (r:=12) (by simp)).trans
      ((eqframe.read (n:=64) (r:=12) (by simp [Equal.clobbers])).trans state.limb1))
  · exact (uf.read (n:=64) (r:=13) (by simp [choiceClobbers])).trans
      ((f.read (n:=64) (r:=13) (by simp)).trans
      ((eqframe.read (n:=64) (r:=13) (by simp [Equal.clobbers])).trans state.limb2))
  · exact (uf.read (n:=64) (r:=5) (by simp [choiceClobbers])).trans
      ((f.read (n:=64) (r:=5) (by simp)).trans
      ((eqframe.read (n:=64) (r:=5) (by simp [Equal.clobbers])).trans state.limb3))

theorem check_zero [bindings : Bindings] {s t : RamState} {input : ByteArray} {d : Nat}
    (hc : ValidCall secretKeyFromBytes s [input])
    (hb0 : MachineRamUnitStrideDecodable bindings s)
    (hm0 : SupportedIntegerMachineState bindings.processor s)
    (state : PreparedState s t d) : ∃ u, CheckedState s u d := by
  obtain ⟨v,vst,vrip,value,frame⟩ := equal_call hc hb0 hm0 state
  obtain ⟨u,_,_,post⟩ := check_after_equal hc hb0 hm0 state vst vrip value frame
  exact ⟨u,post⟩

end P256.Proofs.SecretKeyFromBytes.Scalar.Finish
