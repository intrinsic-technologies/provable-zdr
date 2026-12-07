import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Proofs.SecretKeyFromBytes.Scalar.Borrow
import P256.Proofs.Common.EffectCompose.Memory

set_option autoImplicit false

open P256.Proofs.Common.Field (AdvanceTriple)
open P256.Proofs.Program (boundary_ne_program inProgram_of_textOffset)

namespace P256.Proofs.SecretKeyFromBytes.Scalar.Entry

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

def argumentBytes : List UInt8 :=
  [0x48,0x8d,0x7c,0x24,0x48,0x48,0x8d,0x54,0x24,0x28,
    0xbe,0x20,0,0,0,0xb9,4,0,0,0,0x41,0xb8,0,1,0,0]

def argumentEffect (s : RamState) : Effect :=
  { rip := 0x101ae0
    writes := [⟨(.reg 7 : Operand 64), stackPtr s + 72⟩,
      ⟨(.reg 2 : Operand 64), stackPtr s + 40⟩,
      ⟨(.reg 6 : Operand 64), 32⟩,
      ⟨(.reg 1 : Operand 64), 4⟩,
      ⟨(.reg 8 : Operand 64), 256⟩] }

def argumentRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x101ac6 (lea_r64_effect_step 0x101ac6 0x48 (by simp [RexWPrefix]) 7
    (.sib 4 none 0 (.d8 72)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101acb (lea_r64_effect_step 0x101acb 0x48 (by simp [RexWPrefix]) 2 (.sib 4 none 0 (.d8 40)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101ad0 (mov_r32_imm32_effect_step 0x101ad0 0xbe (by decide +kernel) 32),
   _root_.Crypto.BlockRow.ofStep 0x101ad5 (mov_r32_imm32_effect_step 0x101ad5 0xb9 (by decide +kernel) 4),
   _root_.Crypto.BlockRow.ofStep 0x101ada (mov_r32_imm32_rex_effect_step 0x101ada 0x41 0xb8 (by simp [RexNoWPrefix]) (by decide +kernel) 256)]

theorem argument_correct_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode argumentRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s => s.RIP = 0x101ac6) (codeRange 0x101ac6 argumentBytes) argumentEffect 5 := by
  trace_advance_begin (lea_r64_effect_step 0x101ac6 0x48 (by simp [RexWPrefix]) 7
    (.sib 4 none 0 (.d8 72)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := argumentRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next =>
    intro s h
    exact boundary_ne_program hout (inProgram_of_textOffset 0x1acb (by decide))
  trace_advance_then (lea_r64_effect_step 0x101acb 0x48 (by simp [RexWPrefix]) 2 (.sib 4 none 0 (.d8 40)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := argumentRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101ac6 argumentBytes 5 5
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1ad0 (by decide))
  trace_advance_then (mov_r32_imm32_effect_step 0x101ad0 0xbe (by decide +kernel) 32) using (registered _ (List.getElem_mem (l := argumentRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101ac6 argumentBytes 10 5
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1ad5 (by decide))
  trace_advance_then (mov_r32_imm32_effect_step 0x101ad5 0xb9 (by decide +kernel) 4) using (registered _ (List.getElem_mem (l := argumentRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101ac6 argumentBytes 15 5
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1ada (by decide))
  trace_advance_then (mov_r32_imm32_rex_effect_step 0x101ada 0x41 0xb8 (by simp [RexNoWPrefix]) (by decide +kernel) 256) using (registered _ (List.getElem_mem (l := argumentRows) (n := 4) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101ac6 argumentBytes 20 6
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1ae0 (by decide))
  trace_advance_finish [argumentEffect,stackPtr,Operand.read_reg64]

end P256.Proofs.SecretKeyFromBytes.Scalar.Entry
