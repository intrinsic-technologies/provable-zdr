import P256.Proofs.SecretKeyFromBytes.Scalar.Finish.State
import P256.Proofs.Common.Instructions.ByteOps.Effects
import P256.Proofs.Common.Field.Operations.Select.TestAl
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Mov.Triple

set_option autoImplicit false

open P256.Proofs.Program (CalleePre boundary_ne_program inProgram_of_textOffset programLoaded_codeIn programText_slice readyToStep)

namespace P256.Proofs.SecretKeyFromBytes.Scalar.Finish

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem range_branch_exact [bindings : Bindings] {initial t : RamState} {input : ByteArray} {valid : Bool}
    (hcall : ValidCall secretKeyFromBytes initial [input])
    (hb0 : MachineRamUnitStrideDecodable bindings initial)
    (hm0 : SupportedIntegerMachineState bindings.processor initial)
    (state : Stage initial t) (rip : t.RIP = 0x101ba5)
    (rax : t.regValue .rax = if valid then 1 else 0) :
    ∃ u, Advances (returnBoundary initial) 2 t u ∧ Stage initial u ∧ u.RIP = (if valid then 0x101ba9 else 0x101c08) ∧
      AgreesExcept [.flags,.rip] t u := by
  obtain ⟨slices,call⟩ := hcall
  have hc : ValidCall secretKeyFromBytes initial [input] := ⟨slices,call⟩
  have hout := P256.Proofs.Program.outer_boundary call hm0 hb0
  obtain ⟨b, hb, rb, eb⟩ :=
    (P256.Proofs.Common.Instructions.ByteOps.ByteOps.cmp_al_imm8_effect_step 0x101ba5 1).advances (readyToStep state.machine state.bindingsSupported)
      (programText_slice (programLoaded_codeIn state.loaded)
        0x1ba5 _ (by decide) (by decide +kernel)) rip
      (boundary_ne_program hout (inProgram_of_textOffset 0x1ba7 (by decide)))
  have fb : AgreesExcept [.flags, .rip] t b := eb.agrees
  have mb := fb.external (by simp [Component.Covers])
  have zf : (StatusFlags.ofRFLAGS b.RFLAGS).ZF = valid := by
    have hz := eb.flags.2.2.2.1
    change (StatusFlags.ofRFLAGS b.RFLAGS).ZF =
      (cmpSpec ((t.regValue .rax).setWidth 8) 1).ZF at hz
    rw [hz, rax]
    cases valid <;> decide +kernel
  have cond : condHolds 5 (StatusFlags.ofRFLAGS b.RFLAGS) = !valid := by
    change (!(StatusFlags.ofRFLAGS b.RFLAGS).ZF) = !valid
    rw [zf]
  have next : (jccEffect 0x101ba7 2 5 ((0x5f : BitVec 8).signExtend 64) b).rip =
      if valid then 0x101ba9 else 0x101c08 := by
    simp only [jccEffect, cond]
    cases valid <;> rfl
  obtain ⟨u, hu, ru, eu⟩ := (jcc_rel8_effect_step 0x101ba7 5 0x5f).advances rb
    (programText_slice ((programLoaded_codeIn state.loaded).of_external_eq mb)
      0x1ba7 _ (by decide) (by decide +kernel)) ⟨eb.rip, by intro; rw [X86Proofs.memoryLimit_ram]; decide⟩
    (by rw [next]; cases valid
        · exact boundary_ne_program hout (inProgram_of_textOffset 0x1c08 (by decide))
        · exact boundary_ne_program hout (inProgram_of_textOffset 0x1ba9 (by decide)))
  have fu : AgreesExcept [.rip] b u := eu.agrees
  have f : AgreesExcept [.flags,.rip] t u := (fb.trans fu).mono (by simp)
  exact ⟨u,hb.trans hu,state.after_registers hc (hb.trans hu) ru f
    (by simp [Component.Covers]) (by simp) (by simp) (by simp),eu.rip.trans next,f⟩

theorem range_branch [bindings : Bindings] {initial t : RamState} {input : ByteArray} {valid : Bool}
    (hcall : ValidCall secretKeyFromBytes initial [input])
    (hb0 : MachineRamUnitStrideDecodable bindings initial)
    (hm0 : SupportedIntegerMachineState bindings.processor initial)
    (state : Stage initial t) (rip : t.RIP = 0x101ba5)
    (rax : t.regValue .rax = if valid then 1 else 0) :
    ∃ u, Stage initial u ∧ u.RIP = (if valid then 0x101ba9 else 0x101c08) ∧
      AgreesExcept [.flags,.rip] t u := by
  obtain ⟨u,_,post⟩ := range_branch_exact hcall hb0 hm0 state rip rax
  exact ⟨u,post⟩

theorem zero_branch_exact [bindings : Bindings] {initial t : RamState} {input : ByteArray} {zero : Bool}
    (hcall : ValidCall secretKeyFromBytes initial [input])
    (hb0 : MachineRamUnitStrideDecodable bindings initial)
    (hm0 : SupportedIntegerMachineState bindings.processor initial)
    (state : Stage initial t) (rip : t.RIP = 0x101c04)
    (rax : t.regValue .rax = if zero then 1 else 0) :
    ∃ u, Advances (returnBoundary initial) 2 t u ∧ Stage initial u ∧ u.RIP = (if zero then 0x101c08 else 0x101c1f) ∧
      AgreesExcept [.flags,.rip] t u := by
  obtain ⟨slices,call⟩ := hcall
  have hc : ValidCall secretKeyFromBytes initial [input] := ⟨slices,call⟩
  have hout := P256.Proofs.Program.outer_boundary call hm0 hb0
  obtain ⟨a, ha, ra, ea⟩ := (P256.Proofs.Common.Field.test_al_al_effect_step 0x101c04).advances
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0x1c04 _ (by decide) (by decide +kernel))
    rip (boundary_ne_program hout (inProgram_of_textOffset 0x1c06 (by decide)))
  have fa : AgreesExcept [.flags, .rip] t a := ea.agrees
  have ma := fa.external (by simp [Component.Covers])
  have zf : (StatusFlags.ofRFLAGS a.RFLAGS).ZF = !zero := by
    have hz := ea.flags.2.2.2.1
    change (StatusFlags.ofRFLAGS a.RFLAGS).ZF = ((t.regValue .rax).setWidth 8 == 0) at hz
    rw [hz, rax]
    cases zero <;> decide +kernel
  have cond : condHolds 4 (StatusFlags.ofRFLAGS a.RFLAGS) = !zero := by
    exact zf
  have next : (jccEffect 0x101c06 2 4 ((0x17 : BitVec 8).signExtend 64) a).rip =
      if zero then 0x101c08 else 0x101c1f := by
    simp only [jccEffect, cond]
    cases zero <;> rfl
  obtain ⟨u, hu, ru, eu⟩ := (jcc_rel8_effect_step 0x101c06 4 0x17).advances ra
    (programText_slice ((programLoaded_codeIn state.loaded).of_external_eq ma)
      0x1c06 _ (by decide) (by decide +kernel)) ⟨ea.rip, by intro; rw [X86Proofs.memoryLimit_ram]; decide⟩
    (by rw [next]; cases zero
        · exact boundary_ne_program hout (inProgram_of_textOffset 0x1c1f (by decide))
        · exact boundary_ne_program hout (inProgram_of_textOffset 0x1c08 (by decide)))
  have fu : AgreesExcept [.rip] a u := eu.agrees
  have f : AgreesExcept [.flags, .rip] t u := (fa.trans fu).mono (by simp)
  exact ⟨u,ha.trans hu,state.after_registers hc (ha.trans hu) ru f
    (by simp [Component.Covers]) (by simp) (by simp) (by simp), eu.rip.trans next, f⟩

theorem zero_branch [bindings : Bindings] {initial t : RamState} {input : ByteArray} {zero : Bool}
    (hcall : ValidCall secretKeyFromBytes initial [input])
    (hb0 : MachineRamUnitStrideDecodable bindings initial)
    (hm0 : SupportedIntegerMachineState bindings.processor initial)
    (state : Stage initial t) (rip : t.RIP = 0x101c04)
    (rax : t.regValue .rax = if zero then 1 else 0) :
    ∃ u, Stage initial u ∧ u.RIP = (if zero then 0x101c08 else 0x101c1f) ∧
      AgreesExcept [.flags,.rip] t u := by
  obtain ⟨u,_,post⟩ := zero_branch_exact hcall hb0 hm0 state rip rax
  exact ⟨u,post⟩

end P256.Proofs.SecretKeyFromBytes.Scalar.Finish
