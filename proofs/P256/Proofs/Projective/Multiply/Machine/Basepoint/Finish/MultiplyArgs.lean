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

def multiplyArgsBytes : List UInt8 :=
  [72, 141, 124, 36, 64, 186, 1, 0, 0, 0, 65, 184, 1, 0, 0, 0, 76, 137, 254, 76, 137, 241]

def multiplyArgsEffect (s : RamState) : Effect :=
  { rip := 0x10e94e
    writes := [⟨(Operand.reg 7 : Operand 64), stackPtr s + 64⟩,
      ⟨(Operand.reg 2 : Operand 64), 1⟩,
      ⟨(Operand.reg 8 : Operand 64), 1⟩,
      ⟨(Operand.reg 6 : Operand 64), (Operand.reg 15 : Operand 64).read s⟩,
      ⟨(Operand.reg 1 : Operand 64), (Operand.reg 14 : Operand 64).read s⟩] }

def multiplyArgsRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x10e938 (lea_r64_effect_step 0x10e938 0x48 (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d8 64)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x10e93d (mov_r32_imm32_effect_step 0x10e93d 0xba (by decide) 1),
   _root_.Crypto.BlockRow.ofStep 0x10e942 (mov_r32_imm32_rex_effect_step 0x10e942 0x41 0xb8 (by simp [RexNoWPrefix]) (by decide) 1),
   _root_.Crypto.BlockRow.ofStep 0x10e948 (mov_r64_r64_effect_step 0x10e948 0x4c 0xfe (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x10e94b (mov_r64_r64_effect_step 0x10e94b 0x4c 0xf1 (by simp [RexWPrefix]) rfl)]

theorem multiplyArgs_block_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode multiplyArgsRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s => s.RIP = 0x10e938)
      (codeRange 0x10e938 multiplyArgsBytes) multiplyArgsEffect 5 := by
  trace_advance_begin (lea_r64_effect_step 0x10e938 0x48 (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d8 64)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := multiplyArgsRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next => intro _ _; exact boundary_ne_program hout (inProgram_of_textOffset 0xe93d (by decide))
  trace_advance_then (mov_r32_imm32_effect_step 0x10e93d 0xba (by decide) 1) using (registered _ (List.getElem_mem (l := multiplyArgsRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10e938 multiplyArgsBytes 5 5
  case mid =>
    intro s t hP hH hO
    exact ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program hout (inProgram_of_textOffset 0xe942 (by decide))⟩
  trace_advance_then (mov_r32_imm32_rex_effect_step 0x10e942 0x41 0xb8 (by simp [RexNoWPrefix]) (by decide) 1) using (registered _ (List.getElem_mem (l := multiplyArgsRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10e938 multiplyArgsBytes 10 6
  case mid =>
    intro s t hP hH hO
    exact ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program hout (inProgram_of_textOffset 0xe948 (by decide))⟩
  trace_advance_then (mov_r64_r64_effect_step 0x10e948 0x4c 0xfe (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := multiplyArgsRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10e938 multiplyArgsBytes 16 3
  case mid =>
    intro s t hP hH hO
    exact ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program hout (inProgram_of_textOffset 0xe94b (by decide))⟩
  trace_advance_then (mov_r64_r64_effect_step 0x10e94b 0x4c 0xf1 (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := multiplyArgsRows) (n := 4) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10e938 multiplyArgsBytes 19 3
  case mid =>
    intro s t hP hH hO
    exact ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program hout (inProgram_of_textOffset 0xe94e (by decide))⟩
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ hH
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [multiplyArgsEffect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)
  · x86_norm [multiplyArgsEffect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)
  · intro i; cases i <;> x86_norm [multiplyArgsEffect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)
  · x86_norm [multiplyArgsEffect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)

theorem multiplyArgs_correct_counted [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    (pre : CalleePre s boundary 0x10e6f0 32 65 3352)
    (state : ScalarFrame.FrameState s t 65 3352 1944) (rip : t.RIP = 0x10e938) :
    ∃ u, Advances boundary 5 t u ∧ ScalarFrame.FrameState s u 65 3352 1944 ∧
      (multiplyArgsEffect t).Holds t u := by
  obtain ⟨u,run,ready,_,effect,_⟩ := multiplyArgs_block_checked boundary pre.outerBoundary _
    (_root_.Crypto.BlockRow.ignore multiplyArgsRows).checked t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0xe938 multiplyArgsBytes
      (by decide) (by decide +kernel)) rip
  refine ⟨u,run,state.after_registers ready effect.agrees ?_ ?_,effect⟩
  · simp [multiplyArgsEffect,Effect.components,Component.Covers]
  · simp [multiplyArgsEffect,Effect.components]

end P256.Proofs.Projective.Multiply.Machine.Basepoint.Finish
