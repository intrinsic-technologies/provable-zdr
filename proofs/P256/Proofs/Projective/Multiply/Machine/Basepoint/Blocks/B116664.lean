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

def b116664Bytes : List UInt8 :=
  [185, 12, 0, 0, 0, 72, 141, 188, 36, 168, 3, 0, 0, 76, 137, 238]

def b116664Effect (s : RamState) : Effect :=
  { rip := 0x10e904
    writes := [⟨(Operand.reg 1 : Operand 64), 12⟩,
      ⟨(Operand.reg 7 : Operand 64), stackPtr s + 936⟩,
      ⟨(Operand.reg 6 : Operand 64), (Operand.reg 13 : Operand 64).read s⟩] }

def b116664Rows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x10e8f4 (mov_r32_imm32_effect_step 0x10e8f4 0xb9 (by decide) 12),
   _root_.Crypto.BlockRow.ofStep 0x10e8f9 (lea_r64_effect_step 0x10e8f9 0x48 (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d32 936)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x10e901 (mov_r64_r64_effect_step 0x10e901 0x4c 0xee (by simp [RexWPrefix]) rfl)]

theorem b116664_correct_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode b116664Rows) :
    _root_.Crypto.TracedBlock decode boundary (fun s => s.RIP = 0x10e8f4)
      (codeRange 0x10e8f4 b116664Bytes) b116664Effect 3 := by
  trace_advance_begin (mov_r32_imm32_effect_step 0x10e8f4 0xb9 (by decide) 12) using (registered _ (List.getElem_mem (l := b116664Rows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next => intro _ _; exact boundary_ne_program hout (inProgram_of_textOffset 0xe8f9 (by decide))
  trace_advance_then (lea_r64_effect_step 0x10e8f9 0x48 (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d32 936)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := b116664Rows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10e8f4 b116664Bytes 5 8
  case mid =>
    intro s t hP hH hO
    exact ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program hout (inProgram_of_textOffset 0xe901 (by decide))⟩
  trace_advance_then (mov_r64_r64_effect_step 0x10e901 0x4c 0xee (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := b116664Rows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10e8f4 b116664Bytes 13 3
  case mid =>
    intro s t hP hH hO
    exact ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program hout (inProgram_of_textOffset 0xe904 (by decide))⟩
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ hH
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [b116664Effect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)
  · x86_norm [b116664Effect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)
  · intro i; cases i <;> x86_norm [b116664Effect, BitVec.add_zero]
  · x86_norm [b116664Effect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)

end P256.Proofs.Projective.Multiply.Machine.Basepoint.Blocks
