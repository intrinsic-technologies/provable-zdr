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

def radixArgsBytes : List UInt8 :=
  [76, 141, 180, 36, 160, 0, 0, 0, 76, 137, 247, 76, 137, 254]

def radixArgsEffect (s : RamState) : Effect :=
  { rip := 0x10e915
    writes := [⟨(Operand.reg 14 : Operand 64), stackPtr s + 160⟩,
      ⟨(Operand.reg 7 : Operand 64), stackPtr s + 160⟩,
      ⟨(Operand.reg 6 : Operand 64), (Operand.reg 15 : Operand 64).read s⟩] }

def radixArgsRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x10e907 (lea_r64_effect_step 0x10e907 0x4c (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d32 160)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x10e90f (mov_r64_r64_effect_step 0x10e90f 0x4c 0xf7 (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x10e912 (mov_r64_r64_effect_step 0x10e912 0x4c 0xfe (by simp [RexWPrefix]) rfl)]

theorem radixArgs_block_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode radixArgsRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s => s.RIP = 0x10e907)
      (codeRange 0x10e907 radixArgsBytes) radixArgsEffect 3 := by
  trace_advance_begin (lea_r64_effect_step 0x10e907 0x4c (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d32 160)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := radixArgsRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next => intro _ _; exact boundary_ne_program hout (inProgram_of_textOffset 0xe90f (by decide))
  trace_advance_then (mov_r64_r64_effect_step 0x10e90f 0x4c 0xf7 (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := radixArgsRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10e907 radixArgsBytes 8 3
  case mid =>
    intro s t hP hH hO
    exact ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program hout (inProgram_of_textOffset 0xe912 (by decide))⟩
  trace_advance_then (mov_r64_r64_effect_step 0x10e912 0x4c 0xfe (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := radixArgsRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10e907 radixArgsBytes 11 3
  case mid =>
    intro s t hP hH hO
    exact ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program hout (inProgram_of_textOffset 0xe915 (by decide))⟩
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ hH
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [radixArgsEffect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)
  · x86_norm [radixArgsEffect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)
  · intro i; cases i <;> x86_norm [radixArgsEffect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)
  · x86_norm [radixArgsEffect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)

theorem radixArgs_correct_counted [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    (pre : CalleePre s boundary 0x10e6f0 32 65 3352)
    (state : ScalarFrame.FrameState s t 65 3352 1944) (rip : t.RIP = 0x10e907) :
    ∃ u, Advances boundary 3 t u ∧ ScalarFrame.FrameState s u 65 3352 1944 ∧
      (radixArgsEffect t).Holds t u := by
  obtain ⟨u,run,ready,_,effect,_⟩ := radixArgs_block_checked boundary pre.outerBoundary _
    (_root_.Crypto.BlockRow.ignore radixArgsRows).checked t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0xe907 radixArgsBytes
      (by decide) (by decide +kernel)) rip
  refine ⟨u,run,state.after_registers ready effect.agrees ?_ ?_,effect⟩
  · simp [radixArgsEffect,Effect.components,Component.Covers]
  · simp [radixArgsEffect,Effect.components]

end P256.Proofs.Projective.Multiply.Machine.Basepoint.Finish
