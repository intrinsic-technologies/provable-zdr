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

def b1164cfBytes : List UInt8 :=
  [185, 12, 0, 0, 0, 72, 137, 239, 76, 137, 238]

def b1164cfEffect (s : RamState) : Effect :=
  { rip := 0x10e76a
    writes := [⟨(Operand.reg 1 : Operand 64), 12⟩,
      ⟨(Operand.reg 7 : Operand 64), (Operand.reg 5 : Operand 64).read s⟩,
      ⟨(Operand.reg 6 : Operand 64), (Operand.reg 13 : Operand 64).read s⟩] }

def b1164cfRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x10e75f (mov_r32_imm32_effect_step 0x10e75f 0xb9 (by decide) 12),
   _root_.Crypto.BlockRow.ofStep 0x10e764 (mov_r64_r64_effect_step 0x10e764 0x48 0xef (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x10e767 (mov_r64_r64_effect_step 0x10e767 0x4c 0xee (by simp [RexWPrefix]) rfl)]

theorem b1164cf_correct_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode b1164cfRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s => s.RIP = 0x10e75f)
      (codeRange 0x10e75f b1164cfBytes) b1164cfEffect 3 := by
  trace_advance_begin (mov_r32_imm32_effect_step 0x10e75f 0xb9 (by decide) 12) using (registered _ (List.getElem_mem (l := b1164cfRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next => intro _ _; exact boundary_ne_program hout (inProgram_of_textOffset 0xe764 (by decide))
  trace_advance_then (mov_r64_r64_effect_step 0x10e764 0x48 0xef (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := b1164cfRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10e75f b1164cfBytes 5 3
  case mid =>
    intro s t hP hH hO
    exact ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program hout (inProgram_of_textOffset 0xe767 (by decide))⟩
  trace_advance_then (mov_r64_r64_effect_step 0x10e767 0x4c 0xee (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := b1164cfRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10e75f b1164cfBytes 8 3
  case mid =>
    intro s t hP hH hO
    exact ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program hout (inProgram_of_textOffset 0xe76a (by decide))⟩
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ hH
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [b1164cfEffect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)
  · x86_norm [b1164cfEffect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)
  · intro i; cases i <;> x86_norm [b1164cfEffect, BitVec.add_zero]
  · x86_norm [b1164cfEffect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)

end P256.Proofs.Projective.Multiply.Machine.Basepoint.Blocks
