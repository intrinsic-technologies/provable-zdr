import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Proofs.Program.Code
import P256.Proofs.Common.EffectCompose.Advance
import P256.Proofs.Common.EffectCompose.Memory
import X86Proofs.Instructions.Lea.Triple

set_option autoImplicit false

open P256.Proofs.Common.Field (AdvanceTriple)
open P256.Proofs.Program (boundary_ne_program inProgram_of_textOffset)

namespace P256.Proofs.Projective.Multiply.Machine.Basepoint.Blocks

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs

def b11655fBytes : List UInt8 :=
  [76, 141, 180, 36, 8, 4, 0, 0, 185, 12, 0, 0, 0, 76, 137, 247, 72, 199, 198, 200, 42, 32, 0]

def b11655fEffect (s : RamState) : Effect :=
  { rip := 0x10e806
    writes := [⟨(Operand.reg 14 : Operand 64), stackPtr s + 1032⟩,
      ⟨(Operand.reg 1 : Operand 64), 12⟩,
      ⟨(Operand.reg 7 : Operand 64), stackPtr s + 1032⟩,
      ⟨(Operand.reg 6 : Operand 64), 2108104⟩] }

def b11655fRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x10e7ef (lea_r64_effect_step 0x10e7ef 0x4c (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d32 1032)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x10e7f7 (mov_r32_imm32_effect_step 0x10e7f7 0xb9 (by decide) 12),
   _root_.Crypto.BlockRow.ofStep 0x10e7fc (mov_r64_r64_effect_step 0x10e7fc 0x4c 0xf7 (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x10e7ff (mov_r64_imm32_effect_step 0x10e7ff 0x48 0xc6 (by simp [RexWPrefix]) rfl rfl 2108104)]

theorem b11655f_correct_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode b11655fRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s => s.RIP = 0x10e7ef)
      (codeRange 0x10e7ef b11655fBytes) b11655fEffect 4 := by
  trace_advance_begin (lea_r64_effect_step 0x10e7ef 0x4c (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d32 1032)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := b11655fRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next => intro _ _; exact boundary_ne_program hout (inProgram_of_textOffset 0xe7f7 (by decide))
  trace_advance_then (mov_r32_imm32_effect_step 0x10e7f7 0xb9 (by decide) 12) using (registered _ (List.getElem_mem (l := b11655fRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10e7ef b11655fBytes 8 5
  case mid =>
    intro s t hP hH hO
    exact ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program hout (inProgram_of_textOffset 0xe7fc (by decide))⟩
  trace_advance_then (mov_r64_r64_effect_step 0x10e7fc 0x4c 0xf7 (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := b11655fRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10e7ef b11655fBytes 13 3
  case mid =>
    intro s t hP hH hO
    exact ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program hout (inProgram_of_textOffset 0xe7ff (by decide))⟩
  trace_advance_then (mov_r64_imm32_effect_step 0x10e7ff 0x48 0xc6 (by simp [RexWPrefix]) rfl rfl 2108104) using (registered _ (List.getElem_mem (l := b11655fRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10e7ef b11655fBytes 16 7
  case mid =>
    intro s t hP hH hO
    exact ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program hout (inProgram_of_textOffset 0xe806 (by decide))⟩
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ hH
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [b11655fEffect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)
  · x86_norm [b11655fEffect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)
  · intro i; cases i <;> x86_norm [b11655fEffect, BitVec.add_zero]
  · x86_norm [b11655fEffect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)

end P256.Proofs.Projective.Multiply.Machine.Basepoint.Blocks
