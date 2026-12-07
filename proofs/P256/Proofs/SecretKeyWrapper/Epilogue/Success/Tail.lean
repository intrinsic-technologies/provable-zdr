import P256.Proofs.SecretKeyWrapper.Epilogue.Success.Capacity
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple

set_option autoImplicit false

namespace P256.Proofs.SecretKeyWrapper.Epilogue.Success

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem finish_store [Bindings] {initial t : RamState} (pre : Pre initial)
    (state : State initial t) (rip : t.RIP = 0x101c9b)  :
    ∃ u, Advances (returnBoundary initial) 3 t u ∧ State initial u ∧
      u.RIP = 0x101c0d ∧ u.regValue .rax = 0 ∧
      memLoad u.external (initial.regValue .rcx) 64 = 32 ∧
      AgreesExcept [.mem (initial.regValue .rcx) 8,.reg 0,.flags,.rip] t u := by
  have addr : storeAddrAt 0x101c9b (.base 3 .none) 7 t = t.regValue .rbx := by
    change t.regValue .rbx + 0 = t.regValue .rbx
    exact BitVec.add_zero _
  have writable : P256.Proofs.Common.Instructions.CrossPageStore.Writable t
      (initial.regValue .rcx) 8 := by
    simpa only [BitVec.add_zero] using (output_writable pre state).add 0 (len := 8) (by decide)
  have apart : RangeApart (initial.regValue .rcx) 8 0x101c9b 7 := by
    simpa only [BitVec.add_zero, Extracted.textAddress, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] using
      P256.Proofs.Common.Instructions.RangeApart.add_left
        (h := output_code pre (offset := 0x1c9b) (len := 7) (by decide)) 0 (len := 8) (by decide)
  obtain ⟨a, ha, ra, ea⟩ :=
    (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any
      0x101c9b 0x48 (by simp [RexWPrefix]) (.base 3 .none) (by decide) rfl rfl 32).advances
      (readyToStep state.machine state.bindingsSupported)
      (programText_slice (programLoaded_codeIn state.loaded) 0x1c9b _
        (by decide) (by decide +kernel))
      ⟨rip, by change P256.Proofs.Common.Instructions.CrossPageStore.Writable t (storeAddrAt _ _ 7 t) 8
               rw [addr,state.output]; exact writable,
        by change RangeApart (storeAddrAt _ _ 7 t) 8 0x101c9b 7
           rw [addr,state.output]; exact apart⟩
      (boundary_ne_program pre.outside (inProgram_of_textOffset 0x1ca2 (by decide)))
  change (storeEffect (n := 64) 0x101c9b 7 (storeAddrAt 0x101c9b (.base 3 .none) 7)
    (fun _ => (32#32).signExtend 64) t).Holds t a at ea
  have fa : AgreesExcept [.mem (initial.regValue .rcx) 8,.rip] t a := by
    have f : AgreesExcept [.mem (storeAddrAt 0x101c9b (.base 3 .none) 7 t) 8,.rip] t a := by
      simpa only [storeEffect_components,Nat.reduceDiv] using ea.agrees
    simpa only [addr,state.output] using f
  have writes : WritesWithin [.mem (initial.regValue .rcx) 8,.rip]
      #v[registerRegion initial .rcx 40,workRegion initial] := by
    intro c hc a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_,by simp,output_contains pre (off := 0) (len := 8) (by decide)
        (by simpa only [BitVec.add_zero] using ha)⟩
    · exact ha.elim
  have sa := after pre state ra fa writes (by simp) (by simp)
  have word : memLoad a.external (initial.regValue .rcx) 64 = 32 := by
    have h := ea.writes
    change memLoad a.external (storeAddrAt 0x101c9b (.base 3 .none) 7 t) 64 = 32 at h
    simpa only [addr,state.output] using h
  obtain ⟨v, hv, rv, ev⟩ := (xor_r32_r32_effect_step 0x101ca2 0xc0 (by decide)).advances ra
    (programText_slice (programLoaded_codeIn sa.loaded) 0x1ca2 _ (by decide) (by decide +kernel))
    ea.rip (boundary_ne_program pre.outside (inProgram_of_textOffset 0x1ca4 (by decide)))
  have fv : AgreesExcept [.reg 0,.flags,.rip] a v := ev.agrees
  have mv := fv.external (by simp [Component.Covers])
  obtain ⟨u, hu, ru, eu⟩ := (jmp_rel32_effect_step 0x101ca4 0xffffff64 (by decide)).advances rv
    (programText_slice ((programLoaded_codeIn sa.loaded).of_external_eq mv) 0x1ca4 _
      (by decide) (by decide +kernel)) ev.rip
    (boundary_ne_program pre.outside (inProgram_of_textOffset 0x1c0d (by decide)))
  have fu : AgreesExcept [.rip] v u := eu.agrees
  have mu := fu.external (by simp [Component.Covers])
  have frame : AgreesExcept [.reg 0,.flags,.rip] a u := (fv.trans fu).mono (by simp)
  refine ⟨u,(ha.trans hv).trans hu,
    sa.after_registers ru frame (by simp [Component.Covers]) (by simp) (by simp),
    eu.rip,?_,by rw [mu,mv]; exact word,((fa.trans fv).trans fu).mono (by simp)⟩
  have h := ev.writes
  have ax : v.regValue .rax = 0 := by
    change v.regValue .rax = (((Operand.reg 0 : Operand 32).read a) ^^^ ((Operand.reg 0 : Operand 32).read a)).setWidth 64 at h
    simpa only [BitVec.xor_self,BitVec.setWidth_zero,BitVec.ofNat_eq_ofNat] using h
  exact (fu.read (n := 64) (r := 0) (by simp)).trans ax

end P256.Proofs.SecretKeyWrapper.Epilogue.Success
