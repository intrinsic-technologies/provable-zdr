import Crypto.MarkedBlock
import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Proofs.SecretKeyWrapper.Arena
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Mov.Triple

set_option autoImplicit false

namespace P256.Proofs.SecretKeyWrapper

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open P256.Proofs.Common.Field (AdvanceTriple)

theorem count_guard_sites [Bindings] {s : RamState} {boundary : ReturnBoundary}
    (ready : ReadyToStep s) (loaded : ProgramLoaded s)
    (hout : ¬ InProgram boundary.rip) (hip : s.RIP = 0x101a38)
    (hcount : s.regValue .rsi = 1) :
    ∃ t, Advances boundary 2 s t ∧ ReadyToStep t ∧ t.RIP = 0x101a41 ∧
      AgreesExcept [.flags, .rip] s t ∧
      _root_.Crypto.SiteTrace boundary s 2 [0x101a38, 0x101a3b] := by
  obtain ⟨u, hu, ru, eu⟩ :=
    (test_r64_r64_effect_step 0x101a38 0x48 0xf6 (by simp [RexWPrefix]) rfl).advances
      ready (programText_slice (programLoaded_codeIn loaded) 0x1a38 _
        (by decide) (by decide +kernel)) hip
      (boundary_ne_program hout (inProgram_of_textOffset 0x1a3b (by decide)))
  have fu : AgreesExcept [.flags, .rip] s u := eu.agrees
  have memu := fu.external (by simp [Component.Covers])
  have hz : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false := by
    have he := eu.flags.2.2.2.1
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((s.regValue .rsi &&& s.regValue .rsi) == 0) at he
    rw [hcount] at he
    exact he
  have hn : (jccEffect 0x101a3b 6 4 ((0x268 : BitVec 32).signExtend 64) u).rip = 0x101a41 := by
    simp [jccEffect, branchEffect, condHolds, hz]
  obtain ⟨t, ht, rt, et⟩ := (jcc_rel32_effect_step 0x101a3b 4 0x268).advances ru
    (programText_slice ((programLoaded_codeIn loaded).of_external_eq memu)
      0x1a3b _ (by decide) (by decide +kernel)) ⟨eu.rip, by intro; rw [X86Proofs.memoryLimit_ram]; decide⟩
    (by rw [hn]; exact boundary_ne_program hout (inProgram_of_textOffset 0x1a41 (by decide)))
  refine ⟨t, hu.trans ht, rt, et.rip.trans hn, ?_, ?_⟩
  · exact (fu.trans et.agrees).mono (by simp [jccEffect])
  · exact (_root_.Crypto.SiteTrace.one (by rw [hip]; decide)).append hu ((_root_.Crypto.SiteTrace.one (by rw [(show u.RIP = 0x101a3b from eu.rip)]; decide)))

structure LoadArgumentsPre (s : RamState) : Prop where
  rip : s.RIP = 0x101a41
  pointer : MemReadable s (s.regValue .rdi) 8
  length : MemReadable s (s.regValue .rdx) 8

def loadArgumentsBytes : List UInt8 := [0x48,0x8b,0x37,0x48,0x8b,0x02]

def loadArgumentsEffect (s : RamState) : Effect :=
  { rip := 0x101a47
    writes := [⟨(.reg 6 : Operand 64), memLoad s.external (s.regValue .rdi) 64⟩,
      ⟨(.reg 0 : Operand 64), memLoad s.external (s.regValue .rdx) 64⟩] }

def load_argumentsRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x101a41 (mov_r64_m64_effect_step 0x101a41 0x48 (by simp [RexWPrefix])
    6 (.base 7 .none) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101a44 (mov_r64_m64_effect_step 0x101a44 0x48 (by simp [RexWPrefix])
    0 (.base 2 .none) (by decide +kernel) rfl rfl)]

theorem load_arguments_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode load_argumentsRows) :
    _root_.Crypto.TracedBlock decode boundary LoadArgumentsPre (codeRange 0x101a41 loadArgumentsBytes) loadArgumentsEffect 2 := by
  trace_advance_begin (mov_r64_m64_effect_step 0x101a41 0x48 (by simp [RexWPrefix])
    6 (.base 7 .none) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := load_argumentsRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre =>
    intro s h
    refine ⟨h.rip, ?_⟩
    change MemReadable s (s.regValue .rdi + 0) 8
    exact (congrArg (fun a => MemReadable s a 8) (BitVec.add_zero (s.regValue .rdi))).mpr h.pointer
  case next =>
    intro s h
    exact boundary_ne_program hout (inProgram_of_textOffset 0x1a44 (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x101a44 0x48 (by simp [RexWPrefix])
    0 (.base 2 .none) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := load_argumentsRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101a41 loadArgumentsBytes 3 3
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      change MemReadable s (s.regValue .rdx + 0) 8
      exact (congrArg (fun a => MemReadable s a 8) (BitVec.add_zero (s.regValue .rdx))).mpr hP.length
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1a47 (by decide))
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ h
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [loadArgumentsEffect]
  · x86_norm [loadArgumentsEffect, Operand.read_reg64, State.regValue, gprNumber,
      rexR, rexB, modrmReg, modrmRm]
    constructor
    · exact congrArg (fun a => (Operand.mem a : Operand 64).read s)
        (BitVec.add_zero (s.regValue .rdi)).symm
    · exact congrArg (fun a => (Operand.mem a : Operand 64).read s)
        (BitVec.add_zero (s.regValue .rdx)).symm
  · intro i
    cases i <;> x86_norm [loadArgumentsEffect]
  · x86_norm [loadArgumentsEffect, gprNumber, rexR, rexB, modrmRm, modrmReg]

theorem input_guard_sites [Bindings] {s : RamState} {boundary : ReturnBoundary}
    (ready : ReadyToStep s) (loaded : ProgramLoaded s)
    (hout : ¬ InProgram boundary.rip) (hip : s.RIP = 0x101a47)
    (hptr : s.regValue .rsi ≠ 0) (hlen : s.regValue .rax = 32) :
    ∃ t, Advances boundary 4 s t ∧ ReadyToStep t ∧ t.RIP = 0x101a5a ∧
      AgreesExcept [.flags, .rip] s t ∧
      _root_.Crypto.SiteTrace boundary s 4 [0x101a47, 0x101a4a, 0x101a50, 0x101a54] := by
  obtain ⟨a, ha, ra, ea⟩ :=
    (test_r64_r64_effect_step 0x101a47 0x48 0xf6 (by simp [RexWPrefix]) rfl).advances
      ready (programText_slice (programLoaded_codeIn loaded) 0x1a47 _
        (by decide) (by decide +kernel)) hip
      (boundary_ne_program hout (inProgram_of_textOffset 0x1a4a (by decide)))
  have fa : AgreesExcept [.flags, .rip] s a := ea.agrees
  have ma := fa.external (by simp [Component.Covers])
  have hz : (StatusFlags.ofRFLAGS a.RFLAGS).ZF = false := by
    have he := ea.flags.2.2.2.1
    change (StatusFlags.ofRFLAGS a.RFLAGS).ZF = ((s.regValue .rsi &&& s.regValue .rsi) == 0) at he
    have hptr' : s.regValue .rsi ≠ 0#64 := hptr
    have hz' : (s.regValue .rsi == 0#64) = false := by
      exact beq_eq_false_iff_ne.mpr hptr'
    simp only [BitVec.and_self] at he
    exact he.trans hz'
  have hn : (jccEffect 0x101a4a 6 4 ((0x1bd : BitVec 32).signExtend 64) a).rip = 0x101a50 := by
    simp [jccEffect, branchEffect, condHolds, hz]
  obtain ⟨b, hb, rb, eb⟩ := (jcc_rel32_effect_step 0x101a4a 4 0x1bd).advances ra
    (programText_slice ((programLoaded_codeIn loaded).of_external_eq ma)
      0x1a4a _ (by decide) (by decide +kernel)) ⟨ea.rip, by intro; rw [X86Proofs.memoryLimit_ram]; decide⟩
    (by rw [hn]; exact boundary_ne_program hout (inProgram_of_textOffset 0x1a50 (by decide)))
  have fb : AgreesExcept [.flags, .rip] s b := (fa.trans eb.agrees).mono (by simp [jccEffect])
  have mb := fb.external (by simp [Component.Covers])
  have hax : b.regValue .rax = 32 := (fb.read (n := 64) (r := 0) (by simp)).trans hlen
  obtain ⟨c, hc, rc, ec⟩ :=
    (cmp_r64_imm8_effect_step 0x101a50 0x48 0xf8 32 (by simp [RexWPrefix]) rfl rfl).advances rb
    (programText_slice ((programLoaded_codeIn loaded).of_external_eq mb)
      0x1a50 _ (by decide) (by decide +kernel)) (eb.rip.trans hn)
    (boundary_ne_program hout (inProgram_of_textOffset 0x1a54 (by decide)))
  have fc : AgreesExcept [.flags, .rip] s c := (fb.trans ec.agrees).mono (by simp)
  have mc := fc.external (by simp [Component.Covers])
  have hzc : (StatusFlags.ofRFLAGS c.RFLAGS).ZF = true := by
    have he := ec.flags.2.2.2.1
    change (StatusFlags.ofRFLAGS c.RFLAGS).ZF = (cmpSpec (b.regValue .rax) 32).ZF at he
    rw [hax] at he
    exact he
  have hnc : (jccEffect 0x101a54 6 5 ((0x24f : BitVec 32).signExtend 64) c).rip = 0x101a5a := by
    simp [jccEffect, branchEffect, condHolds, hzc]
  obtain ⟨t, ht, rt, et⟩ := (jcc_rel32_effect_step 0x101a54 5 0x24f).advances rc
    (programText_slice ((programLoaded_codeIn loaded).of_external_eq mc)
      0x1a54 _ (by decide) (by decide +kernel)) ⟨ec.rip, by intro; rw [X86Proofs.memoryLimit_ram]; decide⟩
    (by rw [hnc]; exact boundary_ne_program hout (inProgram_of_textOffset 0x1a5a (by decide)))
  refine ⟨t, ((ha.trans hb).trans hc).trans ht, rt, et.rip.trans hnc, ?_, ?_⟩
  · exact (fc.trans et.agrees).mono (by simp [jccEffect])
  · exact (_root_.Crypto.SiteTrace.one (by rw [hip]; decide)).append ha ((_root_.Crypto.SiteTrace.one (by rw [(show a.RIP = 0x101a4a from ea.rip)]; decide)).append hb ((_root_.Crypto.SiteTrace.one (by rw [(eb.rip.trans hn)]; decide)).append hc ((_root_.Crypto.SiteTrace.one (by rw [(show c.RIP = 0x101a54 from ec.rip)]; decide)))))

def saveArgumentsBytes : List UInt8 := [0x4d,0x89,0xc6,0x48,0x89,0xcb]

def saveArgumentsEffect (s : RamState) : Effect :=
  { rip := 0x101a60
    writes := [⟨(.reg 14 : Operand 64), s.regValue .r8⟩,
      ⟨(.reg 3 : Operand 64), s.regValue .rcx⟩] }

def save_argumentsRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x101a5a (mov_r64_r64_effect_step 0x101a5a 0x4d 0xc6 (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x101a5d (mov_r64_r64_effect_step 0x101a5d 0x48 0xcb (by simp [RexWPrefix]) rfl)]

theorem save_arguments_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode save_argumentsRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s => s.RIP = 0x101a5a)
      (codeRange 0x101a5a saveArgumentsBytes) saveArgumentsEffect 2 := by
  trace_advance_begin (mov_r64_r64_effect_step 0x101a5a 0x4d 0xc6 (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := save_argumentsRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next =>
    intro s h
    exact boundary_ne_program hout (inProgram_of_textOffset 0x1a5d (by decide))
  trace_advance_then (mov_r64_r64_effect_step 0x101a5d 0x48 0xcb (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := save_argumentsRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101a5a saveArgumentsBytes 3 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1a60 (by decide))
  trace_advance_finish [saveArgumentsEffect, Operand.read_reg64, State.regValue, gprNumber,
    rexR, rexB, modrmReg, modrmRm]

end P256.Proofs.SecretKeyWrapper
