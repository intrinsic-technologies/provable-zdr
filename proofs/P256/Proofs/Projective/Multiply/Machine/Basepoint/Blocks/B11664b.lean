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

def b11664bBytes : List UInt8 :=
  [76, 137, 247, 76, 137, 238]

def b11664bEffect (s : RamState) : Effect :=
  { rip := 0x10e8e1
    writes := [⟨(Operand.reg 7 : Operand 64), (Operand.reg 14 : Operand 64).read s⟩,
      ⟨(Operand.reg 6 : Operand 64), (Operand.reg 13 : Operand 64).read s⟩] }

def b11664bRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x10e8db (mov_r64_r64_effect_step 0x10e8db 0x4c 0xf7 (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x10e8de (mov_r64_r64_effect_step 0x10e8de 0x4c 0xee (by simp [RexWPrefix]) rfl)]

theorem b11664b_correct_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode b11664bRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s => s.RIP = 0x10e8db)
      (codeRange 0x10e8db b11664bBytes) b11664bEffect 2 := by
  trace_advance_begin (mov_r64_r64_effect_step 0x10e8db 0x4c 0xf7 (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := b11664bRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next => intro _ _; exact boundary_ne_program hout (inProgram_of_textOffset 0xe8de (by decide))
  trace_advance_then (mov_r64_r64_effect_step 0x10e8de 0x4c 0xee (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := b11664bRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10e8db b11664bBytes 3 3
  case mid =>
    intro s t hP hH hO
    exact ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program hout (inProgram_of_textOffset 0xe8e1 (by decide))⟩
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ hH
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [b11664bEffect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)
  · x86_norm [b11664bEffect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)
  · intro i; cases i <;> x86_norm [b11664bEffect, BitVec.add_zero]
  · x86_norm [b11664bEffect, BitVec.add_zero]
    all_goals (repeat first | constructor | rfl)

end P256.Proofs.Projective.Multiply.Machine.Basepoint.Blocks
