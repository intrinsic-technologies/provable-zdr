import Hkdf.Proofs.Common.Field.Operations.Run.Trace
import Hkdf.Proofs.Standard.Update.Long

set_option autoImplicit false

namespace Hkdf.Proofs.Standard.Update.Traced

open Hkdf.Spec Hkdf.Spec.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common Hkdf.Proofs.Common.Machine Hkdf.Proofs.Common.CallFrame
open Hkdf.Proofs.Common.Field
open Hkdf.Proofs.Common.Instructions.MemoryAlu
open Hkdf.Proofs.Standard.Update (filledBytes filledEffect tailRegisterBytes tailRegisterEffect tailBytes tailEffect)

def setupBytes : List UInt8 :=
  [0x4a,0x8d,0x3c,0x3c,0x48,0x83,0xc7,0x78,0x4c,0x89,0xee,0x48,0x89,0xda]

def setupEffect (s : RamState) : Effect :=
  { rip := 0x2000162e
    writes := [⟨(.reg 7 : Operand 64), rspOf s + s.regValue .r15 + 120⟩,
      ⟨(.reg 6 : Operand 64), s.regValue .r13⟩,
      ⟨(.reg 2 : Operand 64), s.regValue .rbx⟩]
    flags := some (.ofStatusFlags (addSpec (rspOf s + s.regValue .r15) 120).2) }

def shortSetupRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x20001620 (lea_r64_effect_step 0x20001620 0x4a (by simp [RexWPrefix]) 7
    (.sib 4 (some 15) 0 .none) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x20001624 (add_r64_imm8_effect_step 0x20001624 0x48 0xc7 120 (by simp [RexWPrefix]) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x20001628 (mov_r64_r64_effect_step 0x20001628 0x4c 0xee (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000162b (mov_r64_r64_effect_step 0x2000162b 0x48 0xda (by simp [RexWPrefix]) rfl)]

theorem shortSetup_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode shortSetupRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s ↦ s.RIP = 0x20001620)
      (codeRange 0x20001620 setupBytes) setupEffect 4 := by
  trace_advance_begin (lea_r64_effect_step 0x20001620 0x4a (by simp [RexWPrefix]) 7
    (.sib 4 (some 15) 0 .none) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := shortSetupRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next => exact fun _ _ ↦ boundary_ne_program outside (inProgram_of_textOffset 0x1624 (by decide))
  trace_advance_then (add_r64_imm8_effect_step 0x20001624 0x48 0xc7 120 (by simp [RexWPrefix]) rfl rfl) using (registered _ (List.getElem_mem (l := shortSetupRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20001620 setupBytes 4 4
  case mid =>
    intro s t hp hh ho
    exact ⟨hh.rip_of (by x86_norm), by x86_avoid,
      boundary_ne_program outside (inProgram_of_textOffset 0x1628 (by decide))⟩
  trace_advance_then (mov_r64_r64_effect_step 0x20001628 0x4c 0xee (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := shortSetupRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20001620 setupBytes 8 3
  case mid =>
    intro s t hp hh ho
    exact ⟨hh.rip_of (by x86_norm), by x86_avoid,
      boundary_ne_program outside (inProgram_of_textOffset 0x162b (by decide))⟩
  trace_advance_then (mov_r64_r64_effect_step 0x2000162b 0x48 0xda (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := shortSetupRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20001620 setupBytes 11 3
  case mid =>
    intro s t hp hh ho
    exact ⟨hh.rip_of (by x86_norm), by x86_avoid,
      boundary_ne_program outside (inProgram_of_textOffset 0x162e (by decide))⟩
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t hp hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [setupEffect, BitVec.add_zero, BitVec.shiftLeft_zero]
  · x86_norm [setupEffect, BitVec.add_zero, BitVec.shiftLeft_zero]
    exact ⟨rfl, rfl, rfl⟩
  · intro j; cases j <;> x86_norm [setupEffect, BitVec.add_zero, BitVec.shiftLeft_zero]
    all_goals rfl
  · x86_norm [setupEffect, BitVec.add_zero, BitVec.shiftLeft_zero]

def filledRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x200016ae (mov_m8_imm8_effect_step 0x200016ae (.sib 4 none 0 (.d32 183))
    (by decide) rfl rfl 0),
   _root_.Crypto.BlockRow.ofStep 0x200016b6 (mov_r64_r64_effect_step 0x200016b6 0x49 0xdd (by simp [RexWPrefix]) rfl)]

theorem filled_setup_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode filledRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s ↦ s.RIP = 0x200016ae ∧
      MemWritable s (rspOf s + 183) 1 ∧ RangeApart (rspOf s + 183) 1 0x200016ae 11)
      (codeRange 0x200016ae filledBytes) filledEffect 2 := by
  trace_advance_begin (mov_m8_imm8_effect_step 0x200016ae (.sib 4 none 0 (.d32 183))
    (by decide) rfl rfl 0) using (registered _ (List.getElem_mem (l := filledRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre =>
    intro s h
    refine ⟨h.1, h.2.1, ?_⟩
    intro i hi j hj
    exact h.2.2 i hi j (by simp [AddrMode.tail, Disp.bytes] at hj; omega)
  case av =>
    intro s h
    apply Effect.avoids_codeRange
    x86_norm
    exact h.2.2
  case next =>
    exact fun _ _ ↦ boundary_ne_program outside (inProgram_of_textOffset 0x16b6 (by decide))
  trace_advance_then (mov_r64_r64_effect_step 0x200016b6 0x49 0xdd (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := filledRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x200016ae filledBytes 8 3
  case mid =>
    intro s t hp hh ho
    exact ⟨hh.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program outside (inProgram_of_textOffset 0x16b9 (by decide))⟩
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t hp hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [filledEffect]
    all_goals solve_by_elim (maxDepth := 30) only [And.intro, Or.inl, Or.inr, Eq.refl]
  · x86_norm [filledEffect]
    all_goals solve_by_elim (maxDepth := 30) only [And.intro, Or.inl, Or.inr, Eq.refl]
  · intro i; cases i <;> x86_norm [filledEffect]
  · x86_norm [filledEffect]
    all_goals solve_by_elim (maxDepth := 30) only [And.intro, Or.inl, Or.inr, Eq.refl]

def tailRegisterRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x200016da (mov_r64_r64_effect_step 0x200016da 0x48 0xe8 (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x200016dd (mov_r64_imm64_effect_step 0x200016dd 0x48 0xb9 (by simp [RexWPrefix]) (by decide) 0x7fffffffffffffc0),
   _root_.Crypto.BlockRow.ofStep 0x200016e7 (and_r64_r64_effect_step 0x200016e7 0x48 0xc8 (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x200016ea (and_r32_imm8_effect_step 0x200016ea 0xe5 63 rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x200016ed (add_r64_r64_effect_step 0x200016ed 0x49 0xc5 (by simp [RexWPrefix]) rfl)]

theorem tail_registers_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode tailRegisterRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s => s.RIP = 0x200016da)
      (codeRange 0x200016da tailRegisterBytes) tailRegisterEffect 5 := by
  trace_advance_begin (mov_r64_r64_effect_step 0x200016da 0x48 0xe8 (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := tailRegisterRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next => exact fun _ _ => boundary_ne_program outside (inProgram_of_textOffset 0x16dd (by decide))
  trace_advance_then (mov_r64_imm64_effect_step 0x200016dd 0x48 0xb9 (by simp [RexWPrefix]) (by decide) 0x7fffffffffffffc0) using (registered _ (List.getElem_mem (l := tailRegisterRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x200016da tailRegisterBytes 3 10
  case mid =>
    intro s t hp hh ho
    exact ⟨hh.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program outside (inProgram_of_textOffset 0x16e7 (by decide))⟩
  trace_advance_then (and_r64_r64_effect_step 0x200016e7 0x48 0xc8 (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := tailRegisterRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x200016da tailRegisterBytes 13 3
  case mid =>
    intro s t hp hh ho
    exact ⟨hh.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program outside (inProgram_of_textOffset 0x16ea (by decide))⟩
  trace_advance_then (and_r32_imm8_effect_step 0x200016ea 0xe5 63 rfl rfl) using (registered _ (List.getElem_mem (l := tailRegisterRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x200016da tailRegisterBytes 16 3
  case mid =>
    intro s t hp hh ho
    exact ⟨hh.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program outside (inProgram_of_textOffset 0x16ed (by decide))⟩
  trace_advance_then (add_r64_r64_effect_step 0x200016ed 0x49 0xc5 (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := tailRegisterRows) (n := 4) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x200016da tailRegisterBytes 19 3
  case mid =>
    intro s t hp hh ho
    exact ⟨hh.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program outside (inProgram_of_textOffset 0x16f0 (by decide))⟩
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t hp hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [tailRegisterEffect, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq, BitVec.and_comm]
    all_goals solve_by_elim (maxDepth := 30) only [And.intro, Or.inl, Or.inr, Eq.refl]
  · x86_norm [tailRegisterEffect, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq, BitVec.and_comm]
    all_goals solve_by_elim (maxDepth := 30) only [And.intro, Or.inl, Or.inr, Eq.refl]
  · intro i; cases i <;> exact Or.inl rfl
  · x86_norm [tailRegisterEffect]
    all_goals solve_by_elim (maxDepth := 30) only [And.intro, Or.inl, Or.inr, Eq.refl]

def tailRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x200016f0 (Hkdf.Proofs.Common.Instructions.mov_m8_r8_effect_step 0x200016f0 0x40
    (by simp [RexPrefix]) 5 (.sib 4 none 0 (.d32 183)) (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x200016f8 (lea_r64_effect_step 0x200016f8 0x48 (by simp [RexWPrefix]) 7
    (.sib 4 none 0 (.d8 120)) (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x200016fd (mov_r64_r64_effect_step 0x200016fd 0x4c 0xee (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x20001700 (mov_r64_r64_effect_step 0x20001700 0x48 0xea (by simp [RexWPrefix]) rfl)]

theorem tail_setup_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode tailRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s ↦ s.RIP = 0x200016f0 ∧
      MemWritable s (rspOf s+183) 1 ∧ RangeApart (rspOf s+183) 1 0x200016f0 19)
      (codeRange 0x200016f0 tailBytes) tailEffect 4 := by
  trace_advance_begin (Hkdf.Proofs.Common.Instructions.mov_m8_r8_effect_step 0x200016f0 0x40
    (by simp [RexPrefix]) 5 (.sib 4 none 0 (.d32 183)) (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := tailRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre =>
    intro s h
    refine ⟨h.1, h.2.1, ?_⟩
    intro i hi j hj
    exact h.2.2 i hi j (by simp [AddrMode.tail, Disp.bytes] at hj; omega)
  case av =>
    intro s h
    apply Effect.avoids_codeRange
    x86_norm
    exact h.2.2
  case next =>
    exact fun _ _ ↦ boundary_ne_program outside (inProgram_of_textOffset 0x16f8 (by decide))
  trace_advance_then (lea_r64_effect_step 0x200016f8 0x48 (by simp [RexWPrefix]) 7
    (.sib 4 none 0 (.d8 120)) (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := tailRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x200016f0 tailBytes 8 5
  case mid =>
    intro s t hp hh ho
    exact ⟨hh.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program outside (inProgram_of_textOffset 0x16fd (by decide))⟩
  trace_advance_then (mov_r64_r64_effect_step 0x200016fd 0x4c 0xee (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := tailRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x200016f0 tailBytes 13 3
  case mid =>
    intro s t hp hh ho
    exact ⟨hh.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program outside (inProgram_of_textOffset 0x1700 (by decide))⟩
  trace_advance_then (mov_r64_r64_effect_step 0x20001700 0x48 0xea (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := tailRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x200016f0 tailBytes 16 3
  case mid =>
    intro s t hp hh ho
    exact ⟨hh.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program outside (inProgram_of_textOffset 0x1703 (by decide))⟩
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t hp hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [tailEffect]
    all_goals solve_by_elim (maxDepth := 30) only [And.intro, Or.inl, Or.inr, Eq.refl]
  · x86_norm [tailEffect]
    all_goals solve_by_elim (maxDepth := 30) only [And.intro, Or.inl, Or.inr, Eq.refl]
  · intro i; cases i <;> x86_norm [tailEffect]
  · x86_norm [tailEffect]
    all_goals solve_by_elim (maxDepth := 30) only [And.intro, Or.inl, Or.inr, Eq.refl]

end Hkdf.Proofs.Standard.Update.Traced
