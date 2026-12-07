import P256.Proofs.Field.Subtract.Epilogue

set_option autoImplicit false
open P256.Proofs.Program
namespace P256.Proofs.Field.Subtract.Return
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem epiloguePositions [bindings : Bindings] {s t : RamState}
    {boundary : ReturnBoundary} {components : List Component}
    (pre : CalleePre s boundary 0x113f20 32 32 24)
    (stage : EpiloguePre s t components) : ∃ p z, Advances boundary 1 t p ∧ stackPtr p = stackPtr s - 16 ∧
      Advances boundary 3 t z ∧ stackPtr z = stackPtr s ∧ stackTop z = (returnBoundary s).rip := by
  have code := programLoaded_codeIn stage.loaded
  have hRead (offset : Nat) (ho : offset ≤ 24) :
      MemReadable t (stackPtr s - BitVec.ofNat 64 offset) 8 :=
    readable_of_grow (stack_sub_readable pre.stack ho (by omega)) stage.agrees.grow
  have hc2 : CodeIn (codeRange 0x11404c [0x48, 0x83, 0xc4, 0x08]) t :=
    programText_slice (code.of_external_eq (Eq.refl t.external)) 0x1404c _
      (by decide +kernel) (by decide +kernel)
  obtain ⟨t2, ha2, hr2, he2⟩ :=
    (add_r64_imm8_effect_step 0x11404c 0x48 0xc4 8
      (by simp [RexWPrefix]) (by decide) (by decide)).advances stage.ready hc2 stage.rip
      (boundary_ne_program pre.outerBoundary (inProgram_of_textOffset 0x14050 (by decide)))
  change (addR64Imm8Effect 0x11404c 4 8 t).Holds t t2 at he2
  have hm2 : t2.external = t.external :=
    (he2.agrees.external (by simp [Component.Covers])).trans (Eq.refl t.external)
  have hsp2 : stackPtr t2 = stackPtr s - 16 := by
    have hw : stackPtr t2 = stackPtr t + 8 := he2.writes
    rw [hw, stage.rsp]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have hread2 : MemReadable t2 (stackPtr t2) 8 := by
    rw [hsp2]
    exact (hRead 16 (by decide)).of_external_eq hm2
  have hc3 : CodeIn (codeRange 0x114050 (encodePopR64 3)) t2 :=
    programText_slice (code.of_external_eq hm2) 0x14050 _
      (by decide +kernel) (by decide +kernel)
  obtain ⟨t3, ha3, hr3, he3⟩ :=
    (pop_register_effect_step 0x114050 3 (by decide)).advances hr2 hc3
      ⟨he2.rip, hread2⟩
      (boundary_ne_program pre.outerBoundary (inProgram_of_textOffset 0x14051 (by decide)))
  change (popR64Effect 0x114050 1 3 t2).Holds t2 t3 at he3
  have hm3 : t3.external = t.external :=
    (he3.agrees.external (by simp [Component.Covers])).trans hm2
  have hsp3 : stackPtr t3 = stackPtr s - 8 := by
    have hw : stackPtr t3 = stackPtr t2 + 8 := he3.writes.2
    rw [hw, hsp2]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have hreadPop : MemReadable t3 (stackPtr t3) 8 := by
    rw [hsp3]
    exact (hRead 8 (by decide)).of_external_eq hm3
  have hc4 : CodeIn (codeRange 0x114051 (encodePopR64 14)) t3 :=
    programText_slice (code.of_external_eq hm3) 0x14051 _ (by decide +kernel) (by decide +kernel)
  obtain ⟨t4, ha4, hr4, he4⟩ :=
    (pop_register_effect_step 0x114051 14 (by decide)).advances hr3 hc4
      ⟨he3.rip, hreadPop⟩
      (boundary_ne_program pre.outerBoundary (inProgram_of_textOffset 0x14053 (by decide)))
  change (popR64Effect 0x114051 2 14 t3).Holds t3 t4 at he4
  have hm4 : t4.external = t.external :=
    (he4.agrees.external (by simp [Component.Covers])).trans hm3
  have hsp4 : stackPtr t4 = stackPtr s := by
    have hw : stackPtr t4 = stackPtr t3 + 8 := he4.writes.2
    rw [hw, hsp3]
    simp only [BitVec.sub_add_cancel]
  have htop3 : stackTop t4 = (returnBoundary s).rip := by
    rw [stackTop, hsp4]
    change memLoad t4.external (stackPtr s) 64 = _
    rw [hm4]
    exact stage.returnSlot
  exact ⟨t2,t4,ha2,hsp2,(ha2.trans ha3).trans ha4,hsp4,htop3⟩

end P256.Proofs.Field.Subtract.Return
