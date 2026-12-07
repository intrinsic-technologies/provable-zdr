import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Proofs.Program.Code
import P256.Proofs.Common.EffectCompose.Advance
import P256.Proofs.Common.EffectCompose.Memory
import X86Proofs.Instructions.Lea.Triple

set_option autoImplicit false

open P256.Proofs.Common.Field (AdvanceTriple)
open P256.Proofs.Program (boundary_ne_program inProgram_of_textOffset)

namespace P256.Proofs.Ecdh.Table.Blocks

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs

def b114e21Bytes : List UInt8 :=
  [76, 141, 180, 36, 248, 0, 0, 0, 185, 12, 0, 0, 0, 76, 137, 247, 76, 137, 254]

def b114e21Effect (s : RamState) : Effect :=
  { rip := 0x1001e4
    writes := [⟨(Operand.reg 14 : Operand 64), stackPtr s + 248⟩,
      ⟨(Operand.reg 1 : Operand 64), 12⟩,
      ⟨(Operand.reg 7 : Operand 64), stackPtr s + 248⟩,
      ⟨(Operand.reg 6 : Operand 64), (Operand.reg 15 : Operand 64).read s⟩] }

def b114e21Rows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x1001d1 (lea_r64_effect_step 0x1001d1 0x4c (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d32 248)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x1001d9 (mov_r32_imm32_effect_step 0x1001d9 0xb9 (by decide) 12),
   _root_.Crypto.BlockRow.ofStep 0x1001de (mov_r64_r64_effect_step 0x1001de 0x4c 0xf7 (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x1001e1 (mov_r64_r64_effect_step 0x1001e1 0x4c 0xfe (by simp [RexWPrefix]) rfl)]

theorem b114e21_correct_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode b114e21Rows) :
    _root_.Crypto.TracedBlock decode boundary (fun s => s.RIP = 0x1001d1)
      (codeRange 0x1001d1 b114e21Bytes) b114e21Effect 4 := by
  trace_advance_begin (lea_r64_effect_step 0x1001d1 0x4c (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d32 248)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := b114e21Rows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next => intro _ _; exact boundary_ne_program hout (inProgram_of_textOffset 0x1d9 (by decide))
  trace_advance_then (mov_r32_imm32_effect_step 0x1001d9 0xb9 (by decide) 12) using (registered _ (List.getElem_mem (l := b114e21Rows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x1001d1 b114e21Bytes 8 5
  case mid =>
    intro s t hP hH hO
    exact ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program hout (inProgram_of_textOffset 0x1de (by decide))⟩
  trace_advance_then (mov_r64_r64_effect_step 0x1001de 0x4c 0xf7 (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := b114e21Rows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x1001d1 b114e21Bytes 13 3
  case mid =>
    intro s t hP hH hO
    exact ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program hout (inProgram_of_textOffset 0x1e1 (by decide))⟩
  trace_advance_then (mov_r64_r64_effect_step 0x1001e1 0x4c 0xfe (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := b114e21Rows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x1001d1 b114e21Bytes 16 3
  case mid =>
    intro s t hP hH hO
    exact ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program hout (inProgram_of_textOffset 0x1e4 (by decide))⟩
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ hH
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [b114e21Effect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)
  · x86_norm [b114e21Effect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)
  · intro i; cases i <;> x86_norm [b114e21Effect, BitVec.add_zero]
  · x86_norm [b114e21Effect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)

end P256.Proofs.Ecdh.Table.Blocks
