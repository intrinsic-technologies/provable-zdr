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

def b114dcbBytes : List UInt8 :=
  [72, 137, 239, 76, 137, 254]

def b114dcbEffect (s : RamState) : Effect :=
  { rip := 0x100181
    writes := [⟨(Operand.reg 7 : Operand 64), (Operand.reg 5 : Operand 64).read s⟩,
      ⟨(Operand.reg 6 : Operand 64), (Operand.reg 15 : Operand 64).read s⟩] }

def b114dcbRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x10017b (mov_r64_r64_effect_step 0x10017b 0x48 0xef (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x10017e (mov_r64_r64_effect_step 0x10017e 0x4c 0xfe (by simp [RexWPrefix]) rfl)]

theorem b114dcb_correct_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode b114dcbRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s => s.RIP = 0x10017b)
      (codeRange 0x10017b b114dcbBytes) b114dcbEffect 2 := by
  trace_advance_begin (mov_r64_r64_effect_step 0x10017b 0x48 0xef (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := b114dcbRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next => intro _ _; exact boundary_ne_program hout (inProgram_of_textOffset 0x17e (by decide))
  trace_advance_then (mov_r64_r64_effect_step 0x10017e 0x4c 0xfe (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := b114dcbRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10017b b114dcbBytes 3 3
  case mid =>
    intro s t hP hH hO
    exact ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program hout (inProgram_of_textOffset 0x181 (by decide))⟩
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ hH
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [b114dcbEffect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)
  · x86_norm [b114dcbEffect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)
  · intro i; cases i <;> x86_norm [b114dcbEffect, BitVec.add_zero]
  · x86_norm [b114dcbEffect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)

end P256.Proofs.Ecdh.Table.Blocks
