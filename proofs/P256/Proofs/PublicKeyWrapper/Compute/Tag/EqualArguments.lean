import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Proofs.SecretKeyFromBytes.Scalar.Borrow
import P256.Proofs.Common.EffectCompose.Memory
import P256.Proofs.Common.Field.Operations.Run.Compose
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.RR.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Not.Generated.R.Triple
import X86Proofs.Instructions.Rol.Generated.R.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Xor.Generated.RM.Triple
import X86Proofs.Instructions.Xor.Generated.MR.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Movs.Triple
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.And.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple

set_option autoImplicit false

open P256.Proofs.Common.Field (AdvanceTriple)
open P256.Proofs.Program (boundary_ne_program inProgram_of_textOffset)

namespace P256.Proofs.PublicKeyWrapper.Compute.Tag.Prepare

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

def argumentBytes : List UInt8 :=
  [0x48,0x8d,0x7c,0x24,0x48,0x48,0x89,0xe2,0xbe,0x4,0x0,0x0,0x0,0xb9,0x4,0x0,0x0,0x0]

def argumentEffect (s : RamState) : Effect :=
  { rip := 0x101f49
    writes := [⟨(.reg 7 : Operand 64), stackPtr s + 72⟩,
      ⟨(.reg 2 : Operand 64), stackPtr s⟩,
      ⟨(.reg 6 : Operand 64), 4⟩,
      ⟨(.reg 1 : Operand 64), 4⟩] }

def publicEqualArgumentRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x101f37 (lea_r64_effect_step 0x101f37 0x48 (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d8 72)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101f3c (mov_r64_r64_effect_step 0x101f3c 0x48 0xe2 (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x101f3f (mov_r32_imm32_effect_step 0x101f3f 0xbe (by decide +kernel) 4),
   _root_.Crypto.BlockRow.ofStep 0x101f44 (mov_r32_imm32_effect_step 0x101f44 0xb9 (by decide +kernel) 4)]

theorem argument_correct_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode publicEqualArgumentRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s => s.RIP = 0x101f37) (codeRange 0x101f37 argumentBytes) argumentEffect 4 := by
  trace_advance_begin (lea_r64_effect_step 0x101f37 0x48 (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d8 72)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := publicEqualArgumentRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next =>
    intro s h
    exact boundary_ne_program hout (inProgram_of_textOffset 0x1f3c (by decide))
  trace_advance_then (mov_r64_r64_effect_step 0x101f3c 0x48 0xe2 (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := publicEqualArgumentRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101f37 argumentBytes 5 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1f3f (by decide))
  trace_advance_then (mov_r32_imm32_effect_step 0x101f3f 0xbe (by decide +kernel) 4) using (registered _ (List.getElem_mem (l := publicEqualArgumentRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101f37 argumentBytes 8 5
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1f44 (by decide))
  trace_advance_then (mov_r32_imm32_effect_step 0x101f44 0xb9 (by decide +kernel) 4) using (registered _ (List.getElem_mem (l := publicEqualArgumentRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101f37 argumentBytes 13 5
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1f49 (by decide))
  trace_advance_finish [argumentEffect, stackPtr, Operand.read_reg64]

end P256.Proofs.PublicKeyWrapper.Compute.Tag.Prepare
