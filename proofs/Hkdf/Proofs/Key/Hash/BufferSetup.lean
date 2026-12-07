import Hkdf.Proofs.Common.Field.Operations.Run.Trace
import Hkdf.Proofs.Key.Hash.State
import Hkdf.Proofs.Key.Hash.Copy
import Hkdf.Proofs.Key.Memory
import Hkdf.Proofs.Common.State
import Hkdf.Proofs.Common.CallFrame.Stack
import Hkdf.Proofs.Common.Memory.Copy
import Hkdf.Proofs.Common.Memory.Pointers
import Hkdf.Proofs.Common.Instructions.ByteStore

set_option autoImplicit false

namespace Hkdf.Proofs.Key.Hash.BufferSetup

open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Spec.Program Hkdf.Proofs.Common.CallFrame
open Hkdf.Proofs.Common.Machine
open Hkdf.Proofs.Common.SHA256
open Hkdf.Proofs.Common.Instructions
open Hkdf.Proofs.Common.Field (AdvanceTriple)

def bytes : List UInt8 :=
  [0x44,0x88,0xbc,0x24,0x27,0x01,0,0,
    0x4c,0x8d,0xa4,0x24,0xe8,0,0,0,
    0x4c,0x89,0xe7,0x4c,0x89,0xf6,0x4c,0x89,0xfa]
def effect (s : RamState) : Effect :=
  { rip := 0x2001642c
    writes := [⟨(.mem (rspOf s + 295) : Operand 8),
        (Operand.reg 15 : Operand 8).read s⟩,
      ⟨(.reg 12 : Operand 64), rspOf s + 232⟩,
      ⟨(.reg 7 : Operand 64), rspOf s + 232⟩,
      ⟨(.reg 6 : Operand 64), (Operand.reg 14 : Operand 64).read s⟩,
      ⟨(.reg 2 : Operand 64), (Operand.reg 15 : Operand 64).read s⟩] }

def rows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x20016413 (show StepEffect _ _
      (storeEffect 0x20016413 8 (fun s => rspOf s+295)
        (fun s => (Operand.reg 15 : Operand 8).read s)) from
    mov_m8_r8_effect_step 0x20016413 0x44 (by simp [RexPrefix]) 7
      (.sib 4 none 0 (.d32 295)) (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2001641b (show StepEffect _ _ (leaR64Effect 0x2001641b 12 (.sib 4 none 0 (.d32 232))) from
    lea_r64_effect_step 0x2001641b 0x4c (by simp [RexWPrefix]) 4
      (.sib 4 none 0 (.d32 232)) (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x20016423 (show StepEffect _ _ (movR64R64Effect 0x20016423 7 12) from
    mov_r64_r64_effect_step 0x20016423 0x4c 0xe7 (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x20016426 (show StepEffect _ _ (movR64R64Effect 0x20016426 6 14) from
    mov_r64_r64_effect_step 0x20016426 0x4c 0xf6 (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x20016429 (show StepEffect _ _ (movR64R64Effect 0x20016429 2 15) from
    mov_r64_r64_effect_step 0x20016429 0x4c 0xfa (by simp [RexWPrefix]) rfl)]

theorem run_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode rows) : _root_.Crypto.TracedBlock decode boundary
    (fun s => s.RIP = 0x20016413 ∧ MemWritable s (rspOf s + 295) 1 ∧
      RangeApart (rspOf s + 295) 1 0x20016413 25)
    (codeRange 0x20016413 bytes) effect 5 := by
  trace_advance_begin (show StepEffect _ _
      (storeEffect 0x20016413 8 (fun s => rspOf s+295)
        (fun s => (Operand.reg 15 : Operand 8).read s)) from
    mov_m8_r8_effect_step 0x20016413 0x44 (by simp [RexPrefix]) 7
      (.sib 4 none 0 (.d32 295)) (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := rows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre =>
    intro s h
    refine ⟨h.1,?_,?_⟩
    · x86_norm
      exact h.2.1
    · x86_norm
      intro i hi j hj
      exact h.2.2 i hi j (by omega)
  case av =>
    intro s h
    apply Effect.avoids_codeRange
    x86_norm
    change RangeApart (rspOf s + 295) 1 0x20016413 25
    exact h.2.2
  case next =>
    intro s h
    x86_norm
    exact boundary_ne_program outside (inProgram_of_textOffset 0x1641b (by decide))
  trace_advance_then (show StepEffect _ _ (leaR64Effect 0x2001641b 12 (.sib 4 none 0 (.d32 232))) from
    lea_r64_effect_step 0x2001641b 0x4c (by simp [RexWPrefix]) 4
      (.sib 4 none 0 (.d32 232)) (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := rows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20016413 bytes 8 8
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem ?_ _, ?_⟩
    · simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x16423 (by decide))
  trace_advance_then (show StepEffect _ _ (movR64R64Effect 0x20016423 7 12) from
    mov_r64_r64_effect_step 0x20016423 0x4c 0xe7 (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := rows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20016413 bytes 16 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem ?_ _, ?_⟩
    · simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x16426 (by decide))
  trace_advance_then (show StepEffect _ _ (movR64R64Effect 0x20016426 6 14) from
    mov_r64_r64_effect_step 0x20016426 0x4c 0xf6 (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := rows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20016413 bytes 19 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem ?_ _, ?_⟩
    · simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x16429 (by decide))
  trace_advance_then (show StepEffect _ _ (movR64R64Effect 0x20016429 2 15) from
    mov_r64_r64_effect_step 0x20016429 0x4c 0xfa (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := rows) (n := 4) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20016413 bytes 22 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem ?_ _, ?_⟩
    · simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1642c (by decide))
  trace_advance_finish [effect]


end Hkdf.Proofs.Key.Hash.BufferSetup
