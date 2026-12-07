import Hkdf.Proofs.Common.Field.Operations.Run.Trace
import Hkdf.Proofs.Common.Machine.Code
import Hkdf.Proofs.Common.EffectCompose.Advance
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Lea.Triple

set_option autoImplicit false

namespace Hkdf.Proofs.Key.Hash.Copy.Setup

open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Spec.Program Hkdf.Proofs.Common.Machine
open Hkdf.Proofs.Common.Field (AdvanceTriple)

def bytes : List UInt8 :=
  [0x48, 0x8d, 0x7c, 0x24, 0x40, 0xb9, 0x0d, 0, 0, 0, 0x4c, 0x89, 0xe6]

def effect (s : RamState) : Effect :=
  { rip := 0x2001643f
    writes := [⟨(.reg 7 : Operand 64), rspOf s + 64⟩,
      ⟨(.reg 1 : Operand 64), 13⟩,
      ⟨(.reg 6 : Operand 64), s.regValue .r12⟩] }

theorem code {s : RamState} (loaded : ProgramLoaded s) :
    CodeIn (codeRange 0x20016432 bytes) s :=
  programText_slice (programLoaded_codeIn loaded) 0x16432 bytes
    (by decide +kernel) (by decide +kernel)

def setupRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x20016432 (show StepEffect _ _ (leaR64Effect 0x20016432 7 (.sib 4 none 0 (.d8 64))) from
    lea_r64_effect_step 0x20016432 0x48 (by simp [RexWPrefix]) 7
      (.sib 4 none 0 (.d8 64)) (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x20016437 (show StepEffect _ _ (movR32Imm32Effect 0x20016437 5 1 13) from
    mov_r32_imm32_effect_step 0x20016437 0xb9 (by decide) 13),
   _root_.Crypto.BlockRow.ofStep 0x2001643c (show StepEffect _ _ (movR64R64Effect 0x2001643c 6 12) from
    mov_r64_r64_effect_step 0x2001643c 0x4c 0xe6 (by simp [RexWPrefix]) rfl)]

theorem run_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode setupRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s => s.RIP = 0x20016432)
      (codeRange 0x20016432 bytes) effect 3 := by
  trace_advance_begin (show StepEffect _ _ (leaR64Effect 0x20016432 7 (.sib 4 none 0 (.d8 64))) from
    lea_r64_effect_step 0x20016432 0x48 (by simp [RexWPrefix]) 7
      (.sib 4 none 0 (.d8 64)) (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := setupRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next => exact fun _ _ => boundary_ne_program outside (inProgram_of_textOffset 0x16437 (by decide))
  trace_advance_then (show StepEffect _ _ (movR32Imm32Effect 0x20016437 5 1 13) from
    mov_r32_imm32_effect_step 0x20016437 0xb9 (by decide) 13) using (registered _ (List.getElem_mem (l := setupRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20016432 bytes 5 5
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem ?_ _, ?_⟩
    · simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1643c (by decide))
  trace_advance_then (show StepEffect _ _ (movR64R64Effect 0x2001643c 6 12) from
    mov_r64_r64_effect_step 0x2001643c 0x4c 0xe6 (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := setupRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20016432 bytes 10 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem ?_ _, ?_⟩
    · simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1643f (by decide))
  trace_advance_finish [effect]

end Hkdf.Proofs.Key.Hash.Copy.Setup
