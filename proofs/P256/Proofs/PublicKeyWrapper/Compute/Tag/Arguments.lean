import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Proofs.SecretKeyFromBytes.Scalar.Borrow
import P256.Proofs.Common.EffectCompose.Memory

set_option autoImplicit false

open P256.Proofs.Common.Field (AdvanceTriple)
open P256.Proofs.Program (boundary_ne_program inProgram_of_textOffset)

namespace P256.Proofs.PublicKeyWrapper.Compute.Tag.Entry

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

def argumentBytes : List UInt8 :=
  [0x48,0x8d,0xbc,0x24,0x88,0x0,0x0,0x0,0x48,0x8d,0x94,0x24,0xa8,0x0,0x0,0x0,0xbe,0x20,0x0,0x0,0x0,0xb9,0x4,0x0,0x0,0x0,0x41,0xb8,0x0,0x1,0x0,0x0]

def argumentEffect (s : RamState) : Effect :=
  { rip := 0x101e27
    writes := [⟨(.reg 7 : Operand 64), stackPtr s + 136⟩,
      ⟨(.reg 2 : Operand 64), stackPtr s + 168⟩,
      ⟨(.reg 6 : Operand 64), 32⟩,
      ⟨(.reg 1 : Operand 64), 4⟩,
      ⟨(.reg 8 : Operand 64), 256⟩] }

def argumentRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x101e07 (lea_r64_effect_step 0x101e07 0x48 (by simp [RexWPrefix]) 7
    (.sib 4 none 0 (.d32 136)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101e0f (lea_r64_effect_step 0x101e0f 0x48 (by simp [RexWPrefix]) 2 (.sib 4 none 0 (.d32 168)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101e17 (mov_r32_imm32_effect_step 0x101e17 0xbe (by decide +kernel) 32),
   _root_.Crypto.BlockRow.ofStep 0x101e1c (mov_r32_imm32_effect_step 0x101e1c 0xb9 (by decide +kernel) 4),
   _root_.Crypto.BlockRow.ofStep 0x101e21 (mov_r32_imm32_rex_effect_step 0x101e21 0x41 0xb8 (by simp [RexNoWPrefix]) (by decide +kernel) 256)]

theorem argument_correct_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode argumentRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s => s.RIP = 0x101e07) (codeRange 0x101e07 argumentBytes) argumentEffect 5 := by
  trace_advance_begin (lea_r64_effect_step 0x101e07 0x48 (by simp [RexWPrefix]) 7
    (.sib 4 none 0 (.d32 136)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := argumentRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next =>
    intro s h
    exact boundary_ne_program hout (inProgram_of_textOffset 0x1e0f (by decide))
  trace_advance_then (lea_r64_effect_step 0x101e0f 0x48 (by simp [RexWPrefix]) 2 (.sib 4 none 0 (.d32 168)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := argumentRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101e07 argumentBytes 8 8
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1e17 (by decide))
  trace_advance_then (mov_r32_imm32_effect_step 0x101e17 0xbe (by decide +kernel) 32) using (registered _ (List.getElem_mem (l := argumentRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101e07 argumentBytes 16 5
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1e1c (by decide))
  trace_advance_then (mov_r32_imm32_effect_step 0x101e1c 0xb9 (by decide +kernel) 4) using (registered _ (List.getElem_mem (l := argumentRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101e07 argumentBytes 21 5
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1e21 (by decide))
  trace_advance_then (mov_r32_imm32_rex_effect_step 0x101e21 0x41 0xb8 (by simp [RexNoWPrefix]) (by decide +kernel) 256) using (registered _ (List.getElem_mem (l := argumentRows) (n := 4) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101e07 argumentBytes 26 6
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1e27 (by decide))
  trace_advance_finish [argumentEffect,stackPtr,Operand.read_reg64]

end P256.Proofs.PublicKeyWrapper.Compute.Tag.Entry
