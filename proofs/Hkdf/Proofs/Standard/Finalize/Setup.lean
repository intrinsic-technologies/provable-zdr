import Hkdf.Proofs.Common.Field.Operations.Run.Trace
import Hkdf.Proofs.Standard.Memory
import Hkdf.Proofs.Common.Field.Operations.Run.Compose
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple

set_option autoImplicit false

namespace Hkdf.Proofs.Standard.Finalize

open Hkdf.Spec.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common.Machine
open Hkdf.Proofs.Common.Field

def copySetupBytes : List UInt8 :=
  [0x48,0x8d,0x9c,0x24,0x48,1,0,0,0x48,0x8d,0x74,0x24,0x78,
    0xba,0x90,0,0,0,0x48,0x89,0xdf]

def copySetupEffect (s : RamState) : Effect :=
  { rip := 0x20001739
    writes := [
      ⟨(.reg 3 : Operand 64), rspOf s + 328⟩,
      ⟨(.reg 6 : Operand 64), rspOf s + 120⟩,
      ⟨(.reg 2 : Operand 64), 144⟩,
      ⟨(.reg 7 : Operand 64), rspOf s + 328⟩] }

theorem copySetup_code {s : RamState} (loaded : ProgramLoaded s) :
    CodeIn (codeRange 0x20001724 copySetupBytes) s :=
  programText_slice (programLoaded_codeIn loaded) 0x1724 copySetupBytes
    (by decide +kernel) (by decide +kernel)

def copySetup_runRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x20001724 (lea_r64_effect_step 0x20001724 0x48 (by simp [RexWPrefix]) 3
    (.sib 4 none 0 (.d32 328)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000172c (lea_r64_effect_step 0x2000172c 0x48 (by simp [RexWPrefix]) 6
    (.sib 4 none 0 (.d8 120)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x20001731 (mov_r32_imm32_effect_step 0x20001731 0xba (by decide) 144),
   _root_.Crypto.BlockRow.ofStep 0x20001736 (mov_r64_r64_effect_step 0x20001736 0x48 0xdf (by simp [RexWPrefix]) rfl)]

set_option maxHeartbeats 800000 in
theorem copySetup_run_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode copySetup_runRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s ↦ s.RIP = 0x20001724)
      (codeRange 0x20001724 copySetupBytes) copySetupEffect 4 := by
  trace_advance_begin (lea_r64_effect_step 0x20001724 0x48 (by simp [RexWPrefix]) 3
    (.sib 4 none 0 (.d32 328)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := copySetup_runRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next => exact fun _ _ ↦ boundary_ne_program outside (inProgram_of_textOffset 0x172c (by decide))
  trace_advance_then (lea_r64_effect_step 0x2000172c 0x48 (by simp [RexWPrefix]) 6
    (.sib 4 none 0 (.d8 120)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := copySetup_runRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20001724 copySetupBytes 8 5
  case mid =>
    intro s t hp hh ho
    exact ⟨hh.rip_of (by x86_norm), by x86_avoid,
      boundary_ne_program outside (inProgram_of_textOffset 0x1731 (by decide))⟩
  trace_advance_then (mov_r32_imm32_effect_step 0x20001731 0xba (by decide) 144) using (registered _ (List.getElem_mem (l := copySetup_runRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20001724 copySetupBytes 13 5
  case mid =>
    intro s t hp hh ho
    exact ⟨hh.rip_of (by x86_norm), by x86_avoid,
      boundary_ne_program outside (inProgram_of_textOffset 0x1736 (by decide))⟩
  trace_advance_then (mov_r64_r64_effect_step 0x20001736 0x48 0xdf (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := copySetup_runRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20001724 copySetupBytes 18 3
  case mid =>
    intro s t hp hh ho
    exact ⟨hh.rip_of (by x86_norm), by x86_avoid,
      boundary_ne_program outside (inProgram_of_textOffset 0x1739 (by decide))⟩
  trace_advance_finish [copySetupEffect]

theorem copySetup_run [Bindings] (boundary : ReturnBoundary)
    (outside : ¬ InProgram boundary.rip) :
    AdvanceTriple boundary (fun s ↦ s.RIP = 0x20001724)
      (codeRange 0x20001724 copySetupBytes) (Effect.post copySetupEffect) := by
  intro s ready loaded pre
  obtain ⟨t, run, rd, code, held, _⟩ := copySetup_run_checked boundary outside _
    (_root_.Crypto.BlockRow.ignore copySetup_runRows).checked s ready loaded pre
  exact ⟨4, t, run, rd, code, held⟩

def finalizerSetupBytes : List UInt8 := [0x48,0x8d,0x7c,0x24,0x78,0x48,0x89,0xde]

def finalizerSetupEffect (s : RamState) : Effect :=
  { rip := 0x20001747
    writes := [
      ⟨(.reg 7 : Operand 64), rspOf s + 120⟩,
      ⟨(.reg 6 : Operand 64), s.regValue .rbx⟩] }

theorem finalizerSetup_code {s : RamState} (loaded : ProgramLoaded s) :
    CodeIn (codeRange 0x2000173f finalizerSetupBytes) s :=
  programText_slice (programLoaded_codeIn loaded) 0x173f finalizerSetupBytes
    (by decide +kernel) (by decide +kernel)

def finalizerSetup_runRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x2000173f (lea_r64_effect_step 0x2000173f 0x48 (by simp [RexWPrefix]) 7
    (.sib 4 none 0 (.d8 120)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x20001744 (mov_r64_r64_effect_step 0x20001744 0x48 0xde (by simp [RexWPrefix]) rfl)]

set_option maxHeartbeats 800000 in
theorem finalizerSetup_run_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode finalizerSetup_runRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s ↦ s.RIP = 0x2000173f)
      (codeRange 0x2000173f finalizerSetupBytes) finalizerSetupEffect 2 := by
  trace_advance_begin (lea_r64_effect_step 0x2000173f 0x48 (by simp [RexWPrefix]) 7
    (.sib 4 none 0 (.d8 120)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := finalizerSetup_runRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next => exact fun _ _ ↦ boundary_ne_program outside (inProgram_of_textOffset 0x1744 (by decide))
  trace_advance_then (mov_r64_r64_effect_step 0x20001744 0x48 0xde (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := finalizerSetup_runRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000173f finalizerSetupBytes 5 3
  case mid =>
    intro s t hp hh ho
    exact ⟨hh.rip_of (by x86_norm), by x86_avoid,
      boundary_ne_program outside (inProgram_of_textOffset 0x1747 (by decide))⟩
  trace_advance_finish [finalizerSetupEffect]

theorem finalizerSetup_run [Bindings] (boundary : ReturnBoundary)
    (outside : ¬ InProgram boundary.rip) :
    AdvanceTriple boundary (fun s ↦ s.RIP = 0x2000173f)
      (codeRange 0x2000173f finalizerSetupBytes) (Effect.post finalizerSetupEffect) := by
  intro s ready loaded pre
  obtain ⟨t, run, rd, code, held, _⟩ := finalizerSetup_run_checked boundary outside _
    (_root_.Crypto.BlockRow.ignore finalizerSetup_runRows).checked s ready loaded pre
  exact ⟨2, t, run, rd, code, held⟩

end Hkdf.Proofs.Standard.Finalize
