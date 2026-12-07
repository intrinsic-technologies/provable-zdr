import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Spec
import P256.Proofs.Program.Arena
import P256.Proofs.Common.Field.Operations.Run.Compose
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Mov.Triple

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Entry

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open P256.Proofs.Common.Field (AdvanceTriple)

theorem count_guard [Bindings] {s : RamState} {boundary : ReturnBoundary}
    (ready : ReadyToStep s) (loaded : ProgramLoaded s)
    (hout : ¬ InProgram boundary.rip) (hip : s.RIP = 0x101d58)
    (hcount : s.regValue .rsi = 1) :
    ∃ t, Advances boundary 2 s t ∧ ReadyToStep t ∧ t.RIP = 0x101d61 ∧
      AgreesExcept [.flags, .rip] s t := by
  obtain ⟨u, hu, ru, eu⟩ :=
    (test_r64_r64_effect_step 0x101d58 0x48 0xf6 (by simp [RexWPrefix]) rfl).advances
      ready (programText_slice (programLoaded_codeIn loaded) 0x1d58 _
        (by decide) (by decide +kernel)) hip
      (boundary_ne_program hout (inProgram_of_textOffset 0x1d5b (by decide)))
  have fu : AgreesExcept [.flags, .rip] s u := eu.agrees
  have memu := fu.external (by simp [Component.Covers])
  have hz : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false := by
    have he := eu.flags.2.2.2.1
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((s.regValue .rsi &&& s.regValue .rsi) == 0) at he
    rw [hcount] at he
    exact he
  have hn : (jccEffect 0x101d5b 6 4 ((0x32e : BitVec 32).signExtend 64) u).rip = 0x101d61 := by
    simp [jccEffect, branchEffect, condHolds, hz]
  obtain ⟨t, ht, rt, et⟩ := (jcc_rel32_effect_step 0x101d5b 4 0x32e).advances ru
    (programText_slice ((programLoaded_codeIn loaded).of_external_eq memu)
      0x1d5b _ (by decide) (by decide +kernel)) ⟨eu.rip, by intro; rw [X86Proofs.memoryLimit_ram]; decide⟩
    (by rw [hn]; exact boundary_ne_program hout (inProgram_of_textOffset 0x1d61 (by decide)))
  refine ⟨t, hu.trans ht, rt, et.rip.trans hn, ?_⟩
  exact (fu.trans et.agrees).mono (by simp [jccEffect])

structure LoadArgumentsPre (s : RamState) : Prop where
  rip : s.RIP = 0x101d61
  pointer : MemReadable s (s.regValue .rdi) 8
  length : MemReadable s (s.regValue .rdx) 8

def loadArgumentsBytes : List UInt8 :=
  [0x48,0x89,0xcb,0x48,0x8b,0x0f,0x48,0x8b,0x02]

def loadArgumentsEffect (s : RamState) : Effect :=
  { rip := 0x101d6a
    writes := [⟨(.reg 3 : Operand 64), s.regValue .rcx⟩,
      ⟨(.reg 1 : Operand 64), memLoad s.external (s.regValue .rdi) 64⟩,
      ⟨(.reg 0 : Operand 64), memLoad s.external (s.regValue .rdx) 64⟩] }

def loadArgumentRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x101d61 (mov_r64_r64_effect_step 0x101d61 0x48 0xcb (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x101d64 (mov_r64_m64_effect_step 0x101d64 0x48 (by simp [RexWPrefix])
    1 (.base 7 .none) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101d67 (mov_r64_m64_effect_step 0x101d67 0x48 (by simp [RexWPrefix])
    0 (.base 2 .none) (by decide +kernel) rfl rfl)]

theorem load_arguments_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode loadArgumentRows) :
    _root_.Crypto.TracedBlock decode boundary LoadArgumentsPre (codeRange 0x101d61 loadArgumentsBytes) loadArgumentsEffect 3 := by
  trace_advance_begin (mov_r64_r64_effect_step 0x101d61 0x48 0xcb (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := loadArgumentRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next =>
    intro s h
    exact boundary_ne_program hout (inProgram_of_textOffset 0x1d64 (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x101d64 0x48 (by simp [RexWPrefix])
    1 (.base 7 .none) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := loadArgumentRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101d61 loadArgumentsBytes 3 3
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      change MemReadable s (s.regValue .rdi + 0) 8
      exact (congrArg (fun a => MemReadable s a 8) (BitVec.add_zero (s.regValue .rdi))).mpr hP.pointer
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1d67 (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x101d67 0x48 (by simp [RexWPrefix])
    0 (.base 2 .none) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := loadArgumentRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101d61 loadArgumentsBytes 6 3
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      change MemReadable s (s.regValue .rdx + 0) 8
      exact (congrArg (fun a => MemReadable s a 8) (BitVec.add_zero (s.regValue .rdx))).mpr hP.length
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1d6a (by decide))
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ hH
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [loadArgumentsEffect,gprNumber,rexR,rexB,modrmReg,modrmRm,UInt8.toBitVec,State.regValue,Operand.read_reg64]
    all_goals try simp only [BitVec.add_zero]
    all_goals simp [Syntax.Reg.fin, gprIndex]
  · x86_norm [loadArgumentsEffect,gprNumber,rexR,rexB,modrmReg,modrmRm,UInt8.toBitVec,State.regValue,Operand.read_reg64]
    all_goals try simp only [BitVec.add_zero]
    all_goals simp [Syntax.Reg.fin, gprIndex]
    all_goals
      constructor
      · congr 2
        exact (BitVec.add_zero _).symm
      · congr 2
        exact (BitVec.add_zero _).symm
  · intro i; cases i <;> x86_norm [loadArgumentsEffect,gprNumber,rexR,rexB,modrmReg,modrmRm,UInt8.toBitVec,State.regValue,Operand.read_reg64]
    all_goals try simp only [BitVec.add_zero]
    all_goals simp [Syntax.Reg.fin, gprIndex]
  · x86_norm [loadArgumentsEffect,gprNumber,rexR,rexB,modrmReg,modrmRm,UInt8.toBitVec,State.regValue,Operand.read_reg64]
    all_goals try simp only [BitVec.add_zero]
    all_goals simp [Syntax.Reg.fin, gprIndex]

theorem input_guard [Bindings] {s : RamState} {boundary : ReturnBoundary}
    (ready : ReadyToStep s) (loaded : ProgramLoaded s)
    (hout : ¬ InProgram boundary.rip) (hip : s.RIP = 0x101d6a)
    (hptr : s.regValue .rcx ≠ 0) :
    ∃ t, Advances boundary 2 s t ∧ ReadyToStep t ∧ t.RIP = 0x101d73 ∧
      AgreesExcept [.flags, .rip] s t := by
  obtain ⟨a, ha, ra, ea⟩ :=
    (test_r64_r64_effect_step 0x101d6a 0x48 0xc9 (by simp [RexWPrefix]) rfl).advances
      ready (programText_slice (programLoaded_codeIn loaded) 0x1d6a _
        (by decide) (by decide +kernel)) hip
      (boundary_ne_program hout (inProgram_of_textOffset 0x1d6d (by decide)))
  have fa : AgreesExcept [.flags, .rip] s a := ea.agrees
  have ma := fa.external (by simp [Component.Covers])
  have hz : (StatusFlags.ofRFLAGS a.RFLAGS).ZF = false := by
    have he := ea.flags.2.2.2.1
    change (StatusFlags.ofRFLAGS a.RFLAGS).ZF = ((s.regValue .rcx &&& s.regValue .rcx) == 0) at he
    have hptr' : s.regValue .rcx ≠ 0#64 := hptr
    have hz' : (s.regValue .rcx == 0#64) = false := by
      exact beq_eq_false_iff_ne.mpr hptr'
    simp only [BitVec.and_self] at he
    exact he.trans hz'
  have hn : (jccEffect 0x101d6d 6 4 ((0x30a : BitVec 32).signExtend 64) a).rip = 0x101d73 := by
    simp [jccEffect, branchEffect, condHolds, hz]
  obtain ⟨b, hb, rb, eb⟩ := (jcc_rel32_effect_step 0x101d6d 4 0x30a).advances ra
    (programText_slice ((programLoaded_codeIn loaded).of_external_eq ma)
      0x1d6d _ (by decide) (by decide +kernel)) ⟨ea.rip, by intro; rw [X86Proofs.memoryLimit_ram]; decide⟩
    (by rw [hn]; exact boundary_ne_program hout (inProgram_of_textOffset 0x1d73 (by decide)))
  exact ⟨b, ha.trans hb, rb, eb.rip.trans hn,
    (fa.trans eb.agrees).mono (by simp [jccEffect])⟩

theorem length_guard_exact [Bindings] {s : RamState} {boundary : ReturnBoundary}
    (ready : ReadyToStep s) (loaded : ProgramLoaded s)
    (hout : ¬ InProgram boundary.rip) (hip : s.RIP = 0x101d73)
    (hsize : s.regValue .rax = 32) :
    ∃ t, (∃ mid, Advances boundary 2 s mid ∧ mid.RIP = 0x101d7d) ∧ Advances boundary 3 s t ∧ ReadyToStep t ∧ t.RIP = 0x101d80 ∧
      AgreesExcept [.reg 14, .flags, .rip] s t ∧ t.regValue .r14 = s.regValue .r8 := by
  obtain ⟨u, hu, ru, eu⟩ :=
    (cmp_r64_imm8_effect_step 0x101d73 0x48 0xf8 32 (by simp [RexWPrefix]) rfl rfl).advances
      ready (programText_slice (programLoaded_codeIn loaded) 0x1d73 _
        (by decide) (by decide +kernel)) hip
      (boundary_ne_program hout (inProgram_of_textOffset 0x1d77 (by decide)))
  have fu : AgreesExcept [.flags, .rip] s u := eu.agrees
  have memu := fu.external (by simp [Component.Covers])
  have hz : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = true := by
    have he := eu.flags.2.2.2.1
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((s.regValue .rax - 32) == 0) at he
    rw [hsize] at he
    exact he
  have hn : (jccEffect 0x101d77 6 5 ((0x312 : BitVec 32).signExtend 64) u).rip = 0x101d7d := by
    simp [jccEffect, branchEffect, condHolds, hz]
  obtain ⟨t, ht, rt, et⟩ := (jcc_rel32_effect_step 0x101d77 5 0x312).advances ru
    (programText_slice ((programLoaded_codeIn loaded).of_external_eq memu)
      0x1d77 _ (by decide) (by decide +kernel)) ⟨eu.rip, by intro; rw [X86Proofs.memoryLimit_ram]; decide⟩
    (by rw [hn]; exact boundary_ne_program hout (inProgram_of_textOffset 0x1d7d (by decide)))
  have ag : AgreesExcept [.flags,.rip] s t := (fu.trans et.agrees).mono (by simp [jccEffect])
  have memory := ag.external (by simp [Component.Covers])
  obtain ⟨v,hv,rv,ev⟩ := (mov_r64_r64_effect_step 0x101d7d 0x4d 0xc6
    (by simp [RexWPrefix]) rfl).advances rt
    (programText_slice ((programLoaded_codeIn loaded).of_external_eq memory)
      0x1d7d _ (by decide) (by decide +kernel)) (et.rip.trans hn)
    (boundary_ne_program hout (inProgram_of_textOffset 0x1d80 (by decide)))
  have evag : AgreesExcept [.reg 14,.rip] t v := ev.agrees
  refine ⟨v,⟨t,hu.trans ht,et.rip.trans hn⟩,(hu.trans ht).trans hv,rv,ev.rip,(ag.trans evag).mono (by simp),?_⟩
  · have h : v.regValue .r14 = t.regValue .r8 := ev.writes
    exact h.trans (ag.read (n := 64) (r := 8) (by simp))

end P256.Proofs.PublicKeyWrapper.Entry
