import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Proofs.Program.ScalarFrame.State
import P256.Proofs.Program.Code
import P256.Proofs.Common.EffectCompose.Advance
import P256.Proofs.Common.EffectCompose.Memory
import X86Proofs.Instructions.Lea.Triple

set_option autoImplicit false

open P256.Proofs.Common.Field (AdvanceTriple)
open P256.Proofs.Program (boundary_ne_program inProgram_of_textOffset)

namespace P256.Proofs.Projective.Multiply.Machine.Basepoint.Finish

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program

def copyArgsBytes : List UInt8 :=
  [76, 141, 188, 36, 8, 4, 0, 0, 186, 0, 3, 0, 0, 76, 137, 255, 72, 141, 180, 36, 8, 1, 0, 0]

def copyArgsEffect (s : RamState) : Effect :=
  { rip := 0x10e932
    writes := [⟨(Operand.reg 15 : Operand 64), stackPtr s + 1032⟩,
      ⟨(Operand.reg 2 : Operand 64), 768⟩,
      ⟨(Operand.reg 7 : Operand 64), stackPtr s + 1032⟩,
      ⟨(Operand.reg 6 : Operand 64), stackPtr s + 264⟩] }

def copyArgsRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x10e91a (lea_r64_effect_step 0x10e91a 0x4c (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d32 1032)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x10e922 (mov_r32_imm32_effect_step 0x10e922 0xba (by decide) 768),
   _root_.Crypto.BlockRow.ofStep 0x10e927 (mov_r64_r64_effect_step 0x10e927 0x4c 0xff (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x10e92a (lea_r64_effect_step 0x10e92a 0x48 (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d32 264)) (by decide +kernel) rfl rfl)]

theorem copyArgs_block_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode copyArgsRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s => s.RIP = 0x10e91a)
      (codeRange 0x10e91a copyArgsBytes) copyArgsEffect 4 := by
  trace_advance_begin (lea_r64_effect_step 0x10e91a 0x4c (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d32 1032)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := copyArgsRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next => intro _ _; exact boundary_ne_program hout (inProgram_of_textOffset 0xe922 (by decide))
  trace_advance_then (mov_r32_imm32_effect_step 0x10e922 0xba (by decide) 768) using (registered _ (List.getElem_mem (l := copyArgsRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10e91a copyArgsBytes 8 5
  case mid =>
    intro s t hP hH hO
    exact ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program hout (inProgram_of_textOffset 0xe927 (by decide))⟩
  trace_advance_then (mov_r64_r64_effect_step 0x10e927 0x4c 0xff (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := copyArgsRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10e91a copyArgsBytes 13 3
  case mid =>
    intro s t hP hH hO
    exact ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program hout (inProgram_of_textOffset 0xe92a (by decide))⟩
  trace_advance_then (lea_r64_effect_step 0x10e92a 0x48 (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d32 264)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := copyArgsRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10e91a copyArgsBytes 16 8
  case mid =>
    intro s t hP hH hO
    exact ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program hout (inProgram_of_textOffset 0xe932 (by decide))⟩
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ hH
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [copyArgsEffect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)
  · x86_norm [copyArgsEffect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)
  · intro i; cases i <;> x86_norm [copyArgsEffect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)
  · x86_norm [copyArgsEffect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)

theorem copyArgs_correct_counted [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    (pre : CalleePre s boundary 0x10e6f0 32 65 3352)
    (state : ScalarFrame.FrameState s t 65 3352 1944) (rip : t.RIP = 0x10e91a) :
    ∃ u, Advances boundary 4 t u ∧ ScalarFrame.FrameState s u 65 3352 1944 ∧
      (copyArgsEffect t).Holds t u := by
  obtain ⟨u,run,ready,_,effect,_⟩ := copyArgs_block_checked boundary pre.outerBoundary _
    (_root_.Crypto.BlockRow.ignore copyArgsRows).checked t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0xe91a copyArgsBytes
      (by decide) (by decide +kernel)) rip
  refine ⟨u,run,state.after_registers ready effect.agrees ?_ ?_,effect⟩
  · simp [copyArgsEffect,Effect.components,Component.Covers]
  · simp [copyArgsEffect,Effect.components]

end P256.Proofs.Projective.Multiply.Machine.Basepoint.Finish
