import P256.Proofs.PublicKeyWrapper.State
import P256.Proofs.Sec1.Representation
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Compute

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program

theorem prepare_serializer_exact [Bindings] {initial s : RamState} {input : ByteArray}
    {slices : Array Input} {point : Standards.SECG.ECC.Curve.Point}
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    (state : State initial s 344) (outside : ¬ InProgram (returnBoundary initial).rip)
    (rip : s.RIP = 0x101fb1) (saved : s.regValue .r15 = stackPtr initial - 120)
    (affine : Sec1.AffineAt s (stackPtr initial - 120) point) :
    ∃ t, Advances (returnBoundary initial) 3 s t ∧ State initial t 344 ∧ t.RIP = 0x101fb9 ∧
      t.regValue .rsi = stackPtr initial - 120 ∧
      t.regValue .rdi = stackPtr initial - 344 ∧ t.regValue .rdx = 0 ∧
      Sec1.AffineAt t (stackPtr initial - 120) point := by
  have code := programLoaded_codeIn state.loaded
  obtain ⟨s1, a1, r1, e1⟩ :=
    (mov_r64_r64_effect_step 0x101fb1 0x48 0xe7 (by simp [RexWPrefix]) rfl).advances
      (readyToStep state.machine state.bindingsSupported)
      (programText_slice code 0x1fb1 _ (by decide +kernel) (by decide +kernel)) rip
      (boundary_ne_program outside (inProgram_of_textOffset 0x1fb4 (by decide)))
  have g1 : AgreesExcept [.reg 7, .rip] s s1 := e1.agrees
  have m1 := g1.external (by simp [Component.Covers])
  have dst1 : s1.regValue .rdi = stackPtr initial - 344 := by
    have h : s1.regValue .rdi = stackPtr s := e1.writes
    exact h.trans state.rsp
  have saved1 : s1.regValue .r15 = stackPtr initial - 120 :=
    (g1.read (n := 64) (r := 15) (by simp)).trans saved
  obtain ⟨s2, a2, r2, e2⟩ :=
    (mov_r64_r64_effect_step 0x101fb4 0x4c 0xfe (by simp [RexWPrefix]) rfl).advances r1
      (programText_slice (code.of_external_eq m1) 0x1fb4 _ (by decide +kernel)
        (by decide +kernel)) e1.rip
      (boundary_ne_program outside (inProgram_of_textOffset 0x1fb7 (by decide)))
  have g2 : AgreesExcept [.reg 6, .rip] s1 s2 := e2.agrees
  have m2 := (g2.external (by simp [Component.Covers])).trans m1
  have src2 : s2.regValue .rsi = stackPtr initial - 120 := e2.writes.trans saved1
  obtain ⟨t, a3, r3, e3⟩ := (xor_r32_r32_effect_step 0x101fb7 0xd2 rfl).advances r2
    (programText_slice (code.of_external_eq m2) 0x1fb7 _ (by decide +kernel)
      (by decide +kernel)) e2.rip
    (boundary_ne_program outside (inProgram_of_textOffset 0x1fb9 (by decide)))
  have g3 : AgreesExcept [.reg 2, .flags, .rip] s2 t := e3.agrees
  have ag : AgreesExcept [.reg 7, .reg 6, .reg 2, .flags, .rip] s t :=
    ((g1.trans g2).trans g3).mono (by simp)
  have memory := ag.external (by simp [Component.Covers])
  have rsp : stackPtr t = stackPtr initial - 344 :=
    (ag.read (n := 64) (r := 4) (by simp)).trans state.rsp
  refine ⟨t,a1.trans (a2.trans a3),state.after_effect call (a1.trans (a2.trans a3)) r3 ag ?_ rsp ?_ ?_,
    e3.rip, (g3.read (n := 64) (r := 6) (by simp)).trans src2,
    ((g2.trans g3).read (n := 64) (r := 7) (by simp)).trans dst1, ?_, ?_⟩
  · intro c hc a covered
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact covered.elim
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp
  · simp
  · have h : t.regValue .rdx =
        ((s2.regValue .rdx).setWidth 32 ^^^ (s2.regValue .rdx).setWidth 32).setWidth 64 :=
      e3.writes
    simpa using h
  · exact affine.of_bytes_eq (fun _ _ => by rw [memory])

theorem prepare_serializer [Bindings] {initial s : RamState} {input : ByteArray}
    {slices : Array Input} {point : Standards.SECG.ECC.Curve.Point}
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    (state : State initial s 344) (outside : ¬ InProgram (returnBoundary initial).rip)
    (rip : s.RIP = 0x101fb1) (saved : s.regValue .r15 = stackPtr initial - 120)
    (affine : Sec1.AffineAt s (stackPtr initial - 120) point) :
    ∃ t, State initial t 344 ∧ t.RIP = 0x101fb9 ∧
      t.regValue .rsi = stackPtr initial - 120 ∧
      t.regValue .rdi = stackPtr initial - 344 ∧ t.regValue .rdx = 0 ∧
      Sec1.AffineAt t (stackPtr initial - 120) point := by
  obtain ⟨t,_,rest⟩ := prepare_serializer_exact call state outside rip saved affine
  exact ⟨t,rest⟩

end P256.Proofs.PublicKeyWrapper.Compute
