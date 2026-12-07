import Hkdf.Proofs.Common.Field.Operations.Run.Trace
import Hkdf.Proofs.ExpandFromPrk.HashSteps
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Lea.Triple

set_option autoImplicit false

namespace Hkdf.Proofs.ExpandFromPrk

open Hkdf.Spec.Program Hkdf.Proofs.Common.Machine
open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common.Field (AdvanceTriple)

structure InnerPre (s : RamState) : Prop where
  rip : s.RIP = 0x2000129a
  readable : ∀ j < 4, MemReadable s (0x21000ee0 + BitVec.ofNat 64 (8*j)) 8
  writable : ∀ offset ∈ ([32,24,16,8,40] : List Nat),
    MemWritable s (rspOf s + BitVec.ofNat 64 offset) 8
  codeApart : ∀ offset ∈ ([32,24,16,8,40] : List Nat),
    RangeApart (rspOf s + BitVec.ofNat 64 offset) 8 0x2000129a 75
  rodata : ∀ (m : Ram) (v : BitVec 64) (offset : Nat),
    offset ∈ ([32,24,16,8,40] : List Nat) → ∀ j < 4,
    memLoad (memStore m (rspOf s + BitVec.ofNat 64 offset) v)
      (0x21000ee0 + BitVec.ofNat 64 (8*j)) 64 =
      memLoad m (0x21000ee0 + BitVec.ofNat 64 (8*j)) 64

def innerBytes : List UInt8 :=
  [0x4c, 0x8b, 0x2d, 0x57, 0xfc, 0xff, 0x0, 0x4c, 0x89, 0x6c, 0x24, 0x20,
   0x48, 0x8b, 0x2d, 0x43, 0xfc, 0xff, 0x0, 0x48, 0x89, 0x6c, 0x24, 0x18,
   0x48, 0x8b, 0x1d, 0x2f, 0xfc, 0xff, 0x0, 0x48, 0x89, 0x5c, 0x24, 0x10,
   0x4c, 0x8b, 0x35, 0x1b, 0xfc, 0xff, 0x0, 0x4c, 0x89, 0x74, 0x24, 0x8,
   0x48, 0xc7, 0x44, 0x24, 0x28, 0x1, 0x0, 0x0, 0x0, 0x48, 0x8d, 0x7c,
   0x24, 0x8, 0x48, 0x8d, 0xb4, 0x24, 0xb8, 0x0, 0x0, 0x0, 0xba, 0x1,
   0x0, 0x0, 0x0]

theorem innerCode {s : RamState} (loaded : ProgramLoaded s) :
    CodeIn (codeRange 0x2000129a innerBytes) s :=
  programText_slice (programLoaded_codeIn loaded) 0x129a innerBytes (by decide) (by decide +kernel)

def innerEffect (s : RamState) : Effect :=
  { rip := 0x200012e5
    writes := [
      ⟨(.reg 13 : Operand 64), memLoad s.external 0x21000ef8 64⟩,
      ⟨(.reg 5 : Operand 64), memLoad s.external 0x21000ef0 64⟩,
      ⟨(.reg 3 : Operand 64), memLoad s.external 0x21000ee8 64⟩,
      ⟨(.reg 14 : Operand 64), memLoad s.external 0x21000ee0 64⟩,
      ⟨(.mem (rspOf s + 32) : Operand 64), memLoad s.external 0x21000ef8 64⟩,
      ⟨(.mem (rspOf s + 24) : Operand 64), memLoad s.external 0x21000ef0 64⟩,
      ⟨(.mem (rspOf s + 16) : Operand 64), memLoad s.external 0x21000ee8 64⟩,
      ⟨(.mem (rspOf s + 8) : Operand 64), memLoad s.external 0x21000ee0 64⟩,
      ⟨(.mem (rspOf s + 40) : Operand 64), 1⟩,
      ⟨(.reg 7 : Operand 64), rspOf s + 8⟩,
      ⟨(.reg 6 : Operand 64), rspOf s + 184⟩,
      ⟨(.reg 2 : Operand 64), 1⟩] }

def innerRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x2000129a (mov_r64_m64_effect_step 0x2000129a 0x4c (by simp [RexWPrefix]) 5 (.rip 0xfffc57) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x200012a1 (mov_m64_r64_effect_step 0x200012a1 0x4c (by simp [RexWPrefix]) 5 (.sib 4 none 0 (.d8 32)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x200012a6 (mov_r64_m64_effect_step 0x200012a6 0x48 (by simp [RexWPrefix]) 5 (.rip 0xfffc43) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x200012ad (mov_m64_r64_effect_step 0x200012ad 0x48 (by simp [RexWPrefix]) 5 (.sib 4 none 0 (.d8 24)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x200012b2 (mov_r64_m64_effect_step 0x200012b2 0x48 (by simp [RexWPrefix]) 3 (.rip 0xfffc2f) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x200012b9 (mov_m64_r64_effect_step 0x200012b9 0x48 (by simp [RexWPrefix]) 3 (.sib 4 none 0 (.d8 16)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x200012be (mov_r64_m64_effect_step 0x200012be 0x4c (by simp [RexWPrefix]) 6 (.rip 0xfffc1b) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x200012c5 (mov_m64_r64_effect_step 0x200012c5 0x4c (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d8 8)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x200012ca (mov_m64_imm32_effect_step 0x200012ca 0x48 (by simp [RexWPrefix]) (.sib 4 none 0 (.d8 40)) (by decide +kernel) rfl rfl 1),
   _root_.Crypto.BlockRow.ofStep 0x200012d3 (lea_r64_effect_step 0x200012d3 0x48 (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d8 8)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x200012d8 (lea_r64_effect_step 0x200012d8 0x48 (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d32 184)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x200012e0 (mov_r32_imm32_effect_step 0x200012e0 0xba (by decide) 1)]

set_option maxHeartbeats 1200000 in
theorem inner_stage_run_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode innerRows) :
    _root_.Crypto.TracedBlock decode boundary InnerPre (codeRange 0x2000129a innerBytes) innerEffect 12 := by
  trace_advance_begin (mov_r64_m64_effect_step 0x2000129a 0x4c (by simp [RexWPrefix]) 5 (.rip 0xfffc57) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := innerRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre => intro s h; exact ⟨h.rip, by x86_norm; simpa using h.readable 3 (by decide)⟩
  case next => exact fun _ _ ↦ boundary_ne_program outside (inProgram_of_textOffset 0x12a1 (by decide))
  trace_advance_then (mov_m64_r64_effect_step 0x200012a1 0x4c (by simp [RexWPrefix]) 5 (.sib 4 none 0 (.d8 32)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := innerRows) (n := 1) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000129a innerBytes 7 5)
  case mid => hash_store 32, 7, 0x12a6, outside
  trace_advance_then (mov_r64_m64_effect_step 0x200012a6 0x48 (by simp [RexWPrefix]) 5 (.rip 0xfffc43) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := innerRows) (n := 2) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000129a innerBytes 12 7)
  case mid => hash_load 2, 0x12ad, outside
  trace_advance_then (mov_m64_r64_effect_step 0x200012ad 0x48 (by simp [RexWPrefix]) 5 (.sib 4 none 0 (.d8 24)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := innerRows) (n := 3) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000129a innerBytes 19 5)
  case mid => hash_store 24, 19, 0x12b2, outside
  trace_advance_then (mov_r64_m64_effect_step 0x200012b2 0x48 (by simp [RexWPrefix]) 3 (.rip 0xfffc2f) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := innerRows) (n := 4) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000129a innerBytes 24 7)
  case mid => hash_load 1, 0x12b9, outside
  trace_advance_then (mov_m64_r64_effect_step 0x200012b9 0x48 (by simp [RexWPrefix]) 3 (.sib 4 none 0 (.d8 16)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := innerRows) (n := 5) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000129a innerBytes 31 5)
  case mid => hash_store 16, 31, 0x12be, outside
  trace_advance_then (mov_r64_m64_effect_step 0x200012be 0x4c (by simp [RexWPrefix]) 6 (.rip 0xfffc1b) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := innerRows) (n := 6) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000129a innerBytes 36 7)
  case mid => hash_load 0, 0x12c5, outside
  trace_advance_then (mov_m64_r64_effect_step 0x200012c5 0x4c (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d8 8)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := innerRows) (n := 7) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000129a innerBytes 43 5)
  case mid => hash_store 8, 43, 0x12ca, outside
  trace_advance_then (mov_m64_imm32_effect_step 0x200012ca 0x48 (by simp [RexWPrefix]) (.sib 4 none 0 (.d8 40)) (by decide +kernel) rfl rfl 1) using (registered _ (List.getElem_mem (l := innerRows) (n := 8) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000129a innerBytes 48 9)
  case mid => hash_store 40, 48, 0x12d3, outside
  trace_advance_then (lea_r64_effect_step 0x200012d3 0x48 (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d8 8)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := innerRows) (n := 9) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000129a innerBytes 57 5)
  case mid => hash_reg 0x12d8, outside
  trace_advance_then (lea_r64_effect_step 0x200012d8 0x48 (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d32 184)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := innerRows) (n := 10) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000129a innerBytes 62 8)
  case mid => hash_reg 0x12e0, outside
  trace_advance_then (mov_r32_imm32_effect_step 0x200012e0 0xba (by decide) 1) using (registered _ (List.getElem_mem (l := innerRows) (n := 11) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000129a innerBytes 70 5)
  case mid => hash_reg 0x12e5, outside
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t hp hh
  have skip0 (m : Ram) (v : BitVec 64) (offset : Nat)
      (member : offset ∈ ([32,24,16,8,40] : List Nat)) := hp.rodata m v offset member 0 (by decide)
  have skip1 (m : Ram) (v : BitVec 64) (offset : Nat)
      (member : offset ∈ ([32,24,16,8,40] : List Nat)) := hp.rodata m v offset member 1 (by decide)
  have skip2 (m : Ram) (v : BitVec 64) (offset : Nat)
      (member : offset ∈ ([32,24,16,8,40] : List Nat)) := hp.rodata m v offset member 2 (by decide)
  have skip3 (m : Ram) (v : BitVec 64) (offset : Nat)
      (member : offset ∈ ([32,24,16,8,40] : List Nat)) := hp.rodata m v offset member 3 (by decide)
  simp only [Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.reduceAdd] at skip0 skip1 skip2 skip3
  have skip2_32 (m : Ram) (v : BitVec 64) := skip2 m v 32 (by simp)
  have skip1_32 (m : Ram) (v : BitVec 64) := skip1 m v 32 (by simp)
  have skip1_24 (m : Ram) (v : BitVec 64) := skip1 m v 24 (by simp)
  have skip0_32 (m : Ram) (v : BitVec 64) := skip0 m v 32 (by simp)
  have skip0_24 (m : Ram) (v : BitVec 64) := skip0 m v 24 (by simp)
  have skip0_16 (m : Ram) (v : BitVec 64) := skip0 m v 16 (by simp)
  simp only [rspOf, Operand.read] at skip2_32 skip1_32 skip1_24 skip0_32 skip0_24 skip0_16
  simp only [BitVec.ofNat_eq_ofNat] at skip2_32 skip1_32 skip1_24 skip0_32 skip0_24 skip0_16
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [innerEffect, Operand.write]
    all_goals simp only [Operand.read, skip2_32, skip1_32, skip1_24, skip0_32, skip0_24, skip0_16]
    all_goals solve_by_elim (maxDepth := 30) only [And.intro, Or.inl, Or.inr, Eq.refl]
  · x86_norm [innerEffect, Operand.write]
    all_goals simp only [Operand.read, skip2_32, skip1_32, skip1_24, skip0_32, skip0_24, skip0_16]
    all_goals solve_by_elim (maxDepth := 30) only [And.intro, Or.inl, Or.inr, Eq.refl]
  · intro i; cases i <;> x86_norm [innerEffect]
  · x86_norm [innerEffect]
    all_goals solve_by_elim (maxDepth := 30) only [And.intro, Or.inl, Or.inr, Eq.refl]

end Hkdf.Proofs.ExpandFromPrk
