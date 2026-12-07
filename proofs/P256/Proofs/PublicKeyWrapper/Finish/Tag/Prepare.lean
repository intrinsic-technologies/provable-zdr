import P256.Proofs.Program.Code
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Or.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Lea.Triple

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Finish.Tag

open P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem prepare_with_branch [Bindings] {s : RamState} {boundary : ReturnBoundary}
    (ready : ReadyToStep s) (loaded : ProgramLoaded s)
    (outside : ¬ InProgram boundary.rip) (rip : s.RIP = 0x10200b)
    (length : s.regValue .r15 = 65) (capacity : 73 ≤ (s.regValue .r14).toNat) :
    ∃ t, (∃ a, Advances boundary 4 s a ∧ a.RIP = 0x10201b) ∧ Advances boundary 7 s t ∧ ReadyToStep t ∧ t.RIP = 0x102025 ∧
      t.regValue .rdi = s.regValue .rbx+8 ∧ t.regValue .rsi = stackPtr s ∧
      t.regValue .rdx = 65 ∧ AgreesExcept [.reg 6,.reg 7,.reg 2,.flags,.rip] s t := by
  obtain ⟨s1,a1,r1,e1⟩ := (mov_r64_r64_effect_step 0x10200b 0x4c 0xfe
    (by simp [RexWPrefix]) (by decide)).advances ready
    (programText_slice (programLoaded_codeIn loaded) 0x200b _ (by decide) (by decide +kernel)) rip
    (boundary_ne_program outside (inProgram_of_textOffset 0x200e (by decide)))
  have g1 : AgreesExcept [.reg 6,.rip] s s1 := e1.agrees
  have m1 := g1.external (by simp [Component.Covers])
  have si1 : s1.regValue .rsi = 65 := e1.writes.trans length
  obtain ⟨s2,a2,r2,e2⟩ := (or_r64_imm8_effect_step 0x10200e 0x48 0xce 8
    (by simp [RexWPrefix]) (by decide) (by decide)).advances r1
    (programText_slice ((programLoaded_codeIn loaded).of_external_eq m1)
      0x200e _ (by decide) (by decide +kernel)) e1.rip
    (boundary_ne_program outside (inProgram_of_textOffset 0x2012 (by decide)))
  have g2 : AgreesExcept [.reg 6,.flags,.rip] s1 s2 := e2.agrees
  have m2 := (g1.trans g2).external (by simp [Component.Covers])
  have si2 : s2.regValue .rsi = 73 := by
    have h : s2.regValue .rsi = s1.regValue .rsi ||| 8 := e2.writes
    rw [h,si1]
    rfl
  have bx2 : s2.regValue .r14 = s.regValue .r14 := (g1.trans g2).read (n := 64) (r := 14) (by simp)
  obtain ⟨s3,a3,r3,e3⟩ := (cmp_r64_r64_effect_step 0x102012 0x4c 0xf6
    (by simp [RexWPrefix]) (by decide)).advances r2
    (programText_slice ((programLoaded_codeIn loaded).of_external_eq m2)
      0x2012 _ (by decide) (by decide +kernel)) e2.rip
    (boundary_ne_program outside (inProgram_of_textOffset 0x2015 (by decide)))
  have g3 : AgreesExcept [.flags,.rip] s2 s3 := e3.agrees
  have m3 := ((g1.trans g2).trans g3).external (by simp [Component.Covers])
  have cf : (StatusFlags.ofRFLAGS s3.RFLAGS).CF = decide (73 < (s.regValue .r14).toNat) := by
    have h := e3.flags.1
    change (StatusFlags.ofRFLAGS s3.RFLAGS).CF = decide ((s2.regValue .rsi).toNat < (s2.regValue .r14).toNat) at h
    rw [h,si2,bx2]
    rfl
  have zf : (StatusFlags.ofRFLAGS s3.RFLAGS).ZF = decide ((73 : BitVec 64)-s.regValue .r14 = 0) := by
    have h := e3.flags.2.2.2.1
    change (StatusFlags.ofRFLAGS s3.RFLAGS).ZF = decide (s2.regValue .rsi-s2.regValue .r14 = 0) at h
    rw [h,si2,bx2]
  have cond : condHolds 7 (StatusFlags.ofRFLAGS s3.RFLAGS) = false := by
    change (!((StatusFlags.ofRFLAGS s3.RFLAGS).CF || (StatusFlags.ofRFLAGS s3.RFLAGS).ZF)) = false
    rw [cf,zf]
    by_cases h : 73 < (s.regValue .r14).toNat
    · simp only [h,decide_true,Bool.true_or,Bool.not_true]
    · have eq : s.regValue .r14 = 73 := BitVec.eq_of_toNat_eq (by change _ = 73; omega)
      rw [eq]
      decide
  obtain ⟨s4,step,r4,raw⟩ := jcc_rel32_effect_step 0x102015 7 0xb3 s3 r3
    (programText_slice ((programLoaded_codeIn loaded).of_external_eq m3)
      0x2015 _ (by decide) (by decide +kernel)) ⟨e3.rip,by intro; rw [X86Proofs.memoryLimit_ram]; decide⟩
  have e4 := jccEffect_not_taken cond raw
  have a4 : Advances boundary 1 s3 s4 := Advances.of_step step (.inl (by
    rw [e4.rip]
    exact boundary_ne_program outside (inProgram_of_textOffset 0x201b (by decide))))
  have g4 : AgreesExcept [.rip] s3 s4 := e4.agrees
  have m4 := (((g1.trans g2).trans g3).trans g4).external (by simp [Component.Covers])
  obtain ⟨s5,a5,r5,e5⟩ := (lea_r64_effect_step 0x10201b 0x48 (by simp [RexWPrefix]) 7
    (.base 3 (.d8 8)) (by decide) rfl rfl).advances r4
    (programText_slice ((programLoaded_codeIn loaded).of_external_eq m4)
      0x201b _ (by decide) (by decide +kernel)) e4.rip
    (boundary_ne_program outside (inProgram_of_textOffset 0x201f (by decide)))
  have g5 : AgreesExcept [.reg 7,.rip] s4 s5 := e5.agrees
  have m5 := ((((g1.trans g2).trans g3).trans g4).trans g5).external (by simp [Component.Covers])
  have di5 : s5.regValue .rdi = s.regValue .rbx+8 := by
    have h : s5.regValue .rdi = s4.regValue .rbx+8 := e5.writes
    rw [h]
    congr 1
    exact (((g1.trans g2).trans g3).trans g4).read (n := 64) (r := 3) (by simp)
  obtain ⟨s6,a6,r6,e6⟩ := (mov_r64_r64_effect_step 0x10201f 0x48 0xe6 (by simp [RexWPrefix]) (by decide)).advances r5
    (programText_slice ((programLoaded_codeIn loaded).of_external_eq m5)
      0x201f _ (by decide) (by decide +kernel)) e5.rip
    (boundary_ne_program outside (inProgram_of_textOffset 0x2022 (by decide)))
  have g6 : AgreesExcept [.reg 6,.rip] s5 s6 := e6.agrees
  have m6 := (((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).external (by simp [Component.Covers])
  have si6 : s6.regValue .rsi = stackPtr s := by
    have h : s6.regValue .rsi = stackPtr s5 := e6.writes
    rw [h]
    exact ((((g1.trans g2).trans g3).trans g4).trans g5).read (n := 64) (r := 4) (by simp)
  obtain ⟨t,a7,rt,e7⟩ := (mov_r64_r64_effect_step 0x102022 0x4c 0xfa
    (by simp [RexWPrefix]) (by decide)).advances r6
    (programText_slice ((programLoaded_codeIn loaded).of_external_eq m6)
      0x2022 _ (by decide) (by decide +kernel)) e6.rip
    (boundary_ne_program outside (inProgram_of_textOffset 0x2025 (by decide)))
  have g7 : AgreesExcept [.reg 2,.rip] s6 t := e7.agrees
  refine ⟨t,⟨s4,((a1.trans a2).trans a3).trans a4,e4.rip⟩,(((((a1.trans a2).trans a3).trans a4).trans a5).trans a6).trans a7,
    rt,e7.rip,(g6.trans g7).read (n := 64) (r := 7) (by simp) |>.trans di5,
    (g7.read (n := 64) (r := 6) (by simp)).trans si6,?_,
    ((((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).trans g7).mono (by simp)⟩
  exact e7.writes.trans ((((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).read
    (n := 64) (r := 15) (by simp) |>.trans length)

theorem prepare [Bindings] {s : RamState} {boundary : ReturnBoundary}
    (ready : ReadyToStep s) (loaded : ProgramLoaded s)
    (outside : ¬ InProgram boundary.rip) (rip : s.RIP = 0x10200b)
    (length : s.regValue .r15 = 65) (capacity : 73 ≤ (s.regValue .r14).toNat) :
    ∃ t, Advances boundary 7 s t ∧ ReadyToStep t ∧ t.RIP = 0x102025 ∧
      t.regValue .rdi = s.regValue .rbx+8 ∧ t.regValue .rsi = stackPtr s ∧
      t.regValue .rdx = 65 ∧ AgreesExcept [.reg 6,.reg 7,.reg 2,.flags,.rip] s t := by
  obtain ⟨t,_,result⟩ := prepare_with_branch ready loaded outside rip length capacity
  exact ⟨t,result⟩

end P256.Proofs.PublicKeyWrapper.Finish.Tag
