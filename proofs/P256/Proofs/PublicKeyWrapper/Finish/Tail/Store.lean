import P256.Proofs.PublicKeyWrapper.Finish.Tail.Memory
import X86Proofs.Instructions.Xor.Generated.RR.Triple

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Finish.Tail

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program

theorem finish_store_exact [Bindings] {initial t : RamState} {input : ByteArray} (pre : Pre initial)
    (state : Copied initial t input 0x102078)
    (outside : ¬ InProgram (returnBoundary initial).rip) :
    ∃ u, Advances (returnBoundary initial) 2 t u ∧ Copied initial u input 0x10207d ∧ u.regValue .rax = 0 ∧
      memLoad u.external (initial.regValue .rcx) 64 = 65 := by
  have addr : storeAddrAt 0x102078 (.base 3 .none) 3 t = t.regValue .rbx := by
    change t.regValue .rbx + 0 = t.regValue .rbx
    exact BitVec.add_zero _
  have writable : P256.Proofs.Common.Instructions.CrossPageStore.Writable t
      (initial.regValue .rcx) 8 := by
    simpa only [BitVec.add_zero] using (state.output_writable pre).add 0 (len := 8) (by decide)
  have apart : RangeApart (initial.regValue .rcx) 8 0x102078 3 := by
    simpa only [BitVec.add_zero, Extracted.textAddress, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] using
      P256.Proofs.Common.Instructions.RangeApart.add_left
        (h := pre.output_code (offset := 0x2078) (len := 3) (by decide)) 0 (len := 8) (by decide)
  obtain ⟨a, ha, ra, ea⟩ :=
    (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any
      0x102078 0x4c (by simp [RexWPrefix]) 15 (.base 3 .none) (by decide) rfl rfl).advances
      (readyToStep state.machine state.bindingsSupported)
      (programText_slice (programLoaded_codeIn state.loaded) 0x2078 _
        (by decide) (by decide +kernel))
      ⟨state.rip, by
        change P256.Proofs.Common.Instructions.CrossPageStore.Writable t (storeAddrAt _ _ 3 t) 8
        rw [addr,state.output]
        exact writable, by
        change RangeApart (storeAddrAt _ _ 3 t) 8 0x102078 3
        rw [addr,state.output]
        exact apart⟩
      (boundary_ne_program outside (inProgram_of_textOffset 0x207b (by decide)))
  change (storeEffect (n := 64) 0x102078 3 (storeAddrAt 0x102078 (.base 3 .none) 3)
    (fun v => (Operand.reg 15 : Operand 64).read v) t).Holds t a at ea
  have fa : AgreesExcept [.mem (initial.regValue .rcx) 8,.rip] t a := by
    have f : AgreesExcept [.mem (storeAddrAt 0x102078 (.base 3 .none) 3 t) 8,.rip] t a := by
      simpa only [storeEffect_components,Nat.reduceDiv] using ea.agrees
    simpa only [addr,state.output] using f
  have writes : WritesWithin [.mem (initial.regValue .rcx) 8,.rip]
      (tailRegions initial) := by
    intro c hc a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · refine ⟨registerRegion initial .rcx 8,by simp [tailRegions],?_⟩
      obtain ⟨i,hi,rfl⟩ := ha
      exact memoryRegion_contains_add (show (registerRegion initial .rcx 8).Bounded from by
        have low : (initial.regValue .rcx).toNat+73 < 2^32 := pre.outputBounded
        change (initial.regValue .rcx).toNat+8 < 2^32
        omega) (Nat.le_refl _) (Nat.le_refl _) hi
    · exact ha.elim
  have sa := state.after_effect pre ha ra fa writes (by simp) (by simp) ea.rip
  have word : memLoad a.external (initial.regValue .rcx) 64 = 65 := by
    have h := ea.writes
    change memLoad a.external (storeAddrAt 0x102078 (.base 3 .none) 3 t) 64 = t.regValue .r15 at h
    simpa only [addr,state.output,state.length] using h
  obtain ⟨u, hu, ru, eu⟩ := (xor_r32_r32_effect_step 0x10207b 0xc0 (by decide)).advances ra
    (programText_slice (programLoaded_codeIn sa.loaded) 0x207b _ (by decide) (by decide +kernel))
    ea.rip (boundary_ne_program outside (inProgram_of_textOffset 0x207d (by decide)))
  have fu : AgreesExcept [.reg 0,.flags,.rip] a u := eu.agrees
  have mu := fu.external (by simp [Component.Covers])
  refine ⟨u,ha.trans hu,sa.after_effect pre hu ru fu
    (by simp [WritesWithin,Component.Covers]) (by simp) (by simp) eu.rip,?_,?_⟩
  · have h := eu.writes
    change u.regValue .rax = (((Operand.reg 0 : Operand 32).read a) ^^^ ((Operand.reg 0 : Operand 32).read a)).setWidth 64 at h
    simpa only [BitVec.xor_self,BitVec.setWidth_zero,BitVec.ofNat_eq_ofNat] using h
  · rw [mu]
    exact word

theorem finish_store [Bindings] {initial t : RamState} {input : ByteArray} (pre : Pre initial)
    (state : Copied initial t input 0x102078)
    (outside : ¬ InProgram (returnBoundary initial).rip) :
    ∃ u, Copied initial u input 0x10207d ∧ u.regValue .rax = 0 ∧
      memLoad u.external (initial.regValue .rcx) 64 = 65 := by
  obtain ⟨u,_,rest⟩ := finish_store_exact pre state outside
  exact ⟨u,rest⟩

end P256.Proofs.PublicKeyWrapper.Finish.Tail
