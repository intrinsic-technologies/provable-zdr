import P256.Proofs.PublicKeyWrapper.Compute.Tag.Equality
import P256.Proofs.PublicKeyWrapper.Compute.Tag.Choice
import P256.Proofs.Common.Instructions.ByteOps.Effects
import P256.Proofs.Common.Instructions.MovzxByte

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Compute.Tag

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program
open P256.Proofs.SecretKeyFromBytes.Scalar (Nat256At)
open P256.Proofs.SecretKeyFromBytes.Scalar

theorem after_equal [Bindings] {s t v : RamState} {input : ByteArray} {d : Nat}
    {slices : Array Input} (call : ValidCallWithSlices secretKeyPublicKey s [input] slices)
    (outside : ¬ InProgram (returnBoundary s).rip)
    (state : PreparedState s t d) (positive : 0 < d) (vst : State s v 344) (vrip : v.RIP = 0x101f4e)
    (value : (v.regValue .rax).setWidth 8 = (if d=0 then 1 else 0))
    (eqframe : AgreesExcept ([.mem (stackPtr s-352) 8,.reg 4] ++ Equal.clobbers) t v) :
    ∃ u, (∃ b c, Advances (returnBoundary s) 2 v b ∧ State s b 344 ∧ b.RIP = 0x101f53 ∧
      Advances (returnBoundary s) 1 b c ∧ stackPtr c = stackPtr s-352 ∧ stackTop c = 0x101f58 ∧
      P256.Proofs.SecretKeyFromBytes.ChoicePositions (returnBoundary s) c ∧ Advances (returnBoundary s) 6 b u) ∧
      Advances (returnBoundary s) 8 v u ∧ State s u 344 ∧ u.RIP = 0x101f58 ∧ u.regValue .rax = 0 ∧
      Nat256At u (stackPtr s-272) d := by
  have nonzero : d ≠ 0 := by omega
  simp only [ite_eq_right nonzero] at value
  obtain ⟨a,ha,ra,ea⟩ :=
    (P256.Proofs.Common.Instructions.ByteOps.ByteOps.and_al_imm8_effect_step 0x101f4e 1).advances
      (readyToStep vst.machine vst.bindingsSupported)
      (programText_slice (programLoaded_codeIn vst.loaded) 0x1f4e _ (by decide) (by decide +kernel))
      vrip (boundary_ne_program outside (inProgram_of_textOffset 0x1f50 (by decide)))
  have fa : AgreesExcept [.reg 0,.flags,.rip] v a := ea.agrees
  have memorya := fa.external (by simp [Component.Covers])
  have al : (Operand.reg 0 : Operand 8).read a = 0 := by
    have h := ea.writes
    change a.regValue .rax = mergeGPR 8 ((v.regValue .rax).setWidth 8 &&& 1) (v.regValue .rax) at h
    change (a.regValue .rax).setWidth 8 = _
    rw [h,P256.Proofs.Common.Instructions.ByteOps.ByteOps.mergeGPR_low8,value]
    decide +kernel
  obtain ⟨b,hb,rb,eb⟩ :=
    (P256.Proofs.Common.Instructions.MovzxByte.movzx_r32_r8_effect_step 0x101f50 0xf8
      (by decide) (by decide)).advances ra
      (programText_slice ((programLoaded_codeIn vst.loaded).of_external_eq memorya)
        0x1f50 _ (by decide) (by decide +kernel)) ea.rip
      (boundary_ne_program outside (inProgram_of_textOffset 0x1f53 (by decide)))
  have fb : AgreesExcept [.reg 7,.rip] a b := eb.agrees
  have f : AgreesExcept [.reg 0,.reg 7,.flags,.rip] v b := (fa.trans fb).mono (by simp)
  have bst := vst.after_effect call (ha.trans hb) rb f
    (by simp [WritesWithin,Component.Covers])
    ((f.read (n:=64) (r:=4) (by simp)).trans vst.rsp) (by simp) (by simp)
  have bdi : b.regValue .rdi = 0 := by
    have h : b.regValue .rdi = ((Operand.reg 0 : Operand 8).read a).setWidth 64 := eb.writes
    rw [h,al]
    rfl
  obtain ⟨u,⟨c,push,sp,word,marks⟩,six,ust,urip,uax,uf⟩ := choice_call_exact call bst outside 0x1f53 0x17118
    (by decide) (by decide +kernel) (by decide +kernel) eb.rip
  refine ⟨u,⟨b,c,ha.trans hb,bst,eb.rip,push,sp,word,marks,six⟩,(ha.trans hb).trans six,ust,urip,?_,?_⟩
  · rw [uax]
    change ((b.regValue .rdi).setWidth 8).setWidth 64 = _
    rw [bdi]
    rfl
  · have scalar : Nat256At t (stackPtr s-272) d := by
      simpa only [state.rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,
        BitVec.reduceAdd] using state.scalar
    refine ⟨scalar.1,fun i hi => ?_⟩
    have ag := (eqframe.trans f).trans uf
    rw [ag.byte]
    · exact scalar.2 i hi
    · intro c hc hv
      simp only [Equal.clobbers,choiceClobbers,List.mem_append,List.mem_cons,
        List.not_mem_nil,or_false] at hc
      rcases hc with (((rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)) |
        (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl | rfl | rfl)
      all_goals try exact hv.elim
      all_goals obtain ⟨j,hj,he⟩ := hv
      · exact stack_sub_apart call.stackAvailable.1 (a:=352) (b:=272) (na:=8) (nb:=32)
          (by decide) (by decide) (by decide) (by decide) (by decide) j hj i hi he.symm
      · exact stack_sub_apart call.stackAvailable.1 (a:=352) (b:=272) (na:=8) (nb:=32)
          (by decide) (by decide) (by decide) (by decide) (by decide) j hj i hi he.symm
      · exact stack_sub_apart call.stackAvailable.1 (a:=353) (b:=272) (na:=1) (nb:=32)
          (by decide) (by decide) (by decide) (by decide) (by decide) j hj i hi he.symm

theorem check_zero [Bindings] {s t : RamState} {input : ByteArray} {d : Nat}
    {slices : Array Input} (call : ValidCallWithSlices secretKeyPublicKey s [input] slices)
    (outside : ¬ InProgram (returnBoundary s).rip)
    (state : PreparedState s t d) (positive : 0 < d) :
    ∃ u, State s u 344 ∧ u.RIP = 0x101f58 ∧ u.regValue .rax = 0 ∧
      Nat256At u (stackPtr s-272) d := by
  obtain ⟨v,vst,vrip,value,eqframe⟩ := equal_call call outside state
  obtain ⟨u,_,_,post⟩ := after_equal call outside state positive vst vrip value eqframe
  exact ⟨u,post⟩

end P256.Proofs.PublicKeyWrapper.Compute.Tag
