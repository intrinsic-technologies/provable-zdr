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

structure OuterPre (s : RamState) : Prop where
  rip : s.RIP = 0x2000131a
  writable : ∀ offset ∈ ([72,64,56,48,80] : List Nat),
    MemWritable s (rspOf s + BitVec.ofNat 64 offset) 8
  codeApart : ∀ offset ∈ ([72,64,56,48,80] : List Nat),
    RangeApart (rspOf s + BitVec.ofNat 64 offset) 8 0x2000131a 47

def outerBytes : List UInt8 :=
  [0x4c, 0x89, 0x6c, 0x24, 0x48, 0x48, 0x89, 0x6c, 0x24, 0x40, 0x48, 0x89,
   0x5c, 0x24, 0x38, 0x4c, 0x89, 0x74, 0x24, 0x30, 0x48, 0xc7, 0x44, 0x24,
   0x50, 0x1, 0x0, 0x0, 0x0, 0x48, 0x8d, 0x7c, 0x24, 0x30, 0x48, 0x8d,
   0xb4, 0x24, 0xb8, 0x0, 0x0, 0x0, 0xba, 0x1, 0x0, 0x0, 0x0]

theorem outerCode {s : RamState} (loaded : ProgramLoaded s) :
    CodeIn (codeRange 0x2000131a outerBytes) s :=
  programText_slice (programLoaded_codeIn loaded) 0x131a outerBytes (by decide) (by decide +kernel)

def outerEffect (s : RamState) : Effect :=
  { rip := 0x20001349
    writes := [
      ⟨(.mem (rspOf s + 72) : Operand 64), (Operand.reg 13 : Operand 64).read s⟩,
      ⟨(.mem (rspOf s + 64) : Operand 64), (Operand.reg 5 : Operand 64).read s⟩,
      ⟨(.mem (rspOf s + 56) : Operand 64), (Operand.reg 3 : Operand 64).read s⟩,
      ⟨(.mem (rspOf s + 48) : Operand 64), (Operand.reg 14 : Operand 64).read s⟩,
      ⟨(.mem (rspOf s + 80) : Operand 64), 1⟩,
      ⟨(.reg 7 : Operand 64), rspOf s + 48⟩,
      ⟨(.reg 6 : Operand 64), rspOf s + 184⟩,
      ⟨(.reg 2 : Operand 64), 1⟩] }

def outerRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x2000131a (mov_m64_r64_effect_step 0x2000131a 0x4c (by simp [RexWPrefix]) 5 (.sib 4 none 0 (.d8 72)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000131f (mov_m64_r64_effect_step 0x2000131f 0x48 (by simp [RexWPrefix]) 5 (.sib 4 none 0 (.d8 64)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x20001324 (mov_m64_r64_effect_step 0x20001324 0x48 (by simp [RexWPrefix]) 3 (.sib 4 none 0 (.d8 56)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x20001329 (mov_m64_r64_effect_step 0x20001329 0x4c (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d8 48)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000132e (mov_m64_imm32_effect_step 0x2000132e 0x48 (by simp [RexWPrefix]) (.sib 4 none 0 (.d8 80)) (by decide +kernel) rfl rfl 1),
   _root_.Crypto.BlockRow.ofStep 0x20001337 (lea_r64_effect_step 0x20001337 0x48 (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d8 48)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000133c (lea_r64_effect_step 0x2000133c 0x48 (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d32 184)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x20001344 (mov_r32_imm32_effect_step 0x20001344 0xba (by decide) 1)]

set_option maxHeartbeats 900000 in
theorem outer_stage_run_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode outerRows) :
    _root_.Crypto.TracedBlock decode boundary OuterPre (codeRange 0x2000131a outerBytes) outerEffect 8 := by
  trace_advance_begin (mov_m64_r64_effect_step 0x2000131a 0x4c (by simp [RexWPrefix]) 5 (.sib 4 none 0 (.d8 72)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := outerRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre =>
    intro s h
    refine ⟨h.rip, h.writable 72 (by simp), ?_⟩
    intro a ha b hb
    exact h.codeApart 72 (by simp) a ha b (by simp [AddrMode.tail, Disp.bytes, immBytes] at hb ⊢; omega)
  case av =>
    intro s h
    apply Effect.avoids_codeRange
    x86_norm
    exact h.codeApart 72 (by simp)
  case next => exact fun _ _ ↦ boundary_ne_program outside (inProgram_of_textOffset 0x131f (by decide))
  trace_advance_then (mov_m64_r64_effect_step 0x2000131f 0x48 (by simp [RexWPrefix]) 5 (.sib 4 none 0 (.d8 64)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := outerRows) (n := 1) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000131a outerBytes 5 5)
  case mid => hash_store 64, 5, 0x1324, outside
  trace_advance_then (mov_m64_r64_effect_step 0x20001324 0x48 (by simp [RexWPrefix]) 3 (.sib 4 none 0 (.d8 56)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := outerRows) (n := 2) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000131a outerBytes 10 5)
  case mid => hash_store 56, 10, 0x1329, outside
  trace_advance_then (mov_m64_r64_effect_step 0x20001329 0x4c (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d8 48)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := outerRows) (n := 3) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000131a outerBytes 15 5)
  case mid => hash_store 48, 15, 0x132e, outside
  trace_advance_then (mov_m64_imm32_effect_step 0x2000132e 0x48 (by simp [RexWPrefix]) (.sib 4 none 0 (.d8 80)) (by decide +kernel) rfl rfl 1) using (registered _ (List.getElem_mem (l := outerRows) (n := 4) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000131a outerBytes 20 9)
  case mid => hash_store 80, 20, 0x1337, outside
  trace_advance_then (lea_r64_effect_step 0x20001337 0x48 (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d8 48)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := outerRows) (n := 5) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000131a outerBytes 29 5)
  case mid => hash_reg 0x133c, outside
  trace_advance_then (lea_r64_effect_step 0x2000133c 0x48 (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d32 184)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := outerRows) (n := 6) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000131a outerBytes 34 8)
  case mid => hash_reg 0x1344, outside
  trace_advance_then (mov_r32_imm32_effect_step 0x20001344 0xba (by decide) 1) using (registered _ (List.getElem_mem (l := outerRows) (n := 7) (by exact of_decide_eq_true rfl)))
  try (case sub => exact codeRange_slice_subset 0x2000131a outerBytes 42 5)
  case mid => hash_reg 0x1349, outside
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t hp hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [outerEffect]
    all_goals solve_by_elim (maxDepth := 30) only [And.intro, Or.inl, Or.inr, Eq.refl]
  · x86_norm [outerEffect]
    all_goals solve_by_elim (maxDepth := 30) only [And.intro, Or.inl, Or.inr, Eq.refl]
  · intro i; cases i <;> x86_norm [outerEffect]
  · x86_norm [outerEffect]
    all_goals solve_by_elim (maxDepth := 30) only [And.intro, Or.inl, Or.inr, Eq.refl]

end Hkdf.Proofs.ExpandFromPrk
