import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Proofs.SecretKeyFromBytes.Scalar.Borrow
import P256.Proofs.Common.Field.Operations.Neg.Borrow.Or
import P256.Proofs.Common.EffectCompose.Memory

set_option autoImplicit false

open P256.Proofs.Common.Field (AdvanceTriple)
open P256.Proofs.Common.Field.FieldNeg.Instructions (or_r64_r64_effect_step)
open P256.Proofs.Program (boundary_ne_program inProgram_of_textOffset)

namespace P256.Proofs.PublicKeyWrapper.Compute.Tag

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

def secondWordBytes : List UInt8 :=
  [0x48,0xbe,0x7c,0x61,0xe8,0x58,0x52,0x5,0x19,0x43,0x4c,0x1,0xe6,0x48,0x1,0xd6,0x4c,0x89,0xe2,0x48,0xf7,0xd2,0x48,0x9,0xf2,0x48,0xc1,0xea,0x3f]

def secondWordEffect (s : RamState) : Effect :=
  let x := (Operand.reg 12 : Operand 64).read s
  let r := 0x4319055258e8617c + x + (Operand.reg 2 : Operand 64).read s
  { rip := 0x101e9e
    writes := [⟨(Operand.reg 6 : Operand 64), r⟩,
      ⟨(Operand.reg 2 : Operand 64), (~~~x ||| r) >>> 63⟩]
    flags := some ⟨none, none, none, none, none, none⟩ }

def publicSecondRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x101e81 (mov_r64_imm64_effect_step 0x101e81 0x48 0xbe (by unfold RexWPrefix; decide +kernel) (by decide +kernel) 0x4319055258e8617c),
   _root_.Crypto.BlockRow.ofStep 0x101e8b (add_r64_r64_effect_step 0x101e8b 0x4c 0xe6 (by unfold RexWPrefix; decide +kernel) rfl),
   _root_.Crypto.BlockRow.ofStep 0x101e8e (add_r64_r64_effect_step 0x101e8e 0x48 0xd6 (by unfold RexWPrefix; decide +kernel) rfl),
   _root_.Crypto.BlockRow.ofStep 0x101e91 (mov_r64_r64_effect_step 0x101e91 0x4c 0xe2 (by unfold RexWPrefix; decide +kernel) rfl),
   _root_.Crypto.BlockRow.ofStep 0x101e94 (not_r64_effect_step 0x101e94 0x48 0xd2 (by unfold RexWPrefix; decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101e97 (or_r64_r64_effect_step 0x101e97 0x48 0xf2 (by unfold RexWPrefix; decide +kernel) rfl),
   _root_.Crypto.BlockRow.ofStep 0x101e9a (shr_r64_imm8_effect_step 0x101e9a 0x48 0xea 63 (by unfold RexWPrefix; decide +kernel) rfl rfl)]

theorem second_word_correct_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode publicSecondRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s => s.RIP = 0x101e81)
      (codeRange 0x101e81 secondWordBytes) secondWordEffect 7 := by
  trace_advance_begin (mov_r64_imm64_effect_step 0x101e81 0x48 0xbe (by unfold RexWPrefix; decide +kernel) (by decide +kernel) 0x4319055258e8617c) using (registered _ (List.getElem_mem (l := publicSecondRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next =>
    intro s h
    exact boundary_ne_program hout (inProgram_of_textOffset 0x1e8b (by decide +kernel))
  trace_advance_then (add_r64_r64_effect_step 0x101e8b 0x4c 0xe6 (by unfold RexWPrefix; decide +kernel) rfl) using (registered _ (List.getElem_mem (l := publicSecondRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101e81 secondWordBytes 10 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1e8e (by decide +kernel))
  trace_advance_then (add_r64_r64_effect_step 0x101e8e 0x48 0xd6 (by unfold RexWPrefix; decide +kernel) rfl) using (registered _ (List.getElem_mem (l := publicSecondRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101e81 secondWordBytes 13 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1e91 (by decide +kernel))
  trace_advance_then (mov_r64_r64_effect_step 0x101e91 0x4c 0xe2 (by unfold RexWPrefix; decide +kernel) rfl) using (registered _ (List.getElem_mem (l := publicSecondRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101e81 secondWordBytes 16 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1e94 (by decide +kernel))
  trace_advance_then (not_r64_effect_step 0x101e94 0x48 0xd2 (by unfold RexWPrefix; decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := publicSecondRows) (n := 4) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101e81 secondWordBytes 19 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1e97 (by decide +kernel))
  trace_advance_then (or_r64_r64_effect_step 0x101e97 0x48 0xf2 (by unfold RexWPrefix; decide +kernel) rfl) using (registered _ (List.getElem_mem (l := publicSecondRows) (n := 5) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101e81 secondWordBytes 22 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1e9a (by decide +kernel))
  trace_advance_then (shr_r64_imm8_effect_step 0x101e9a 0x48 0xea 63 (by unfold RexWPrefix; decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := publicSecondRows) (n := 6) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101e81 secondWordBytes 25 4
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1e9e (by decide +kernel))
  trace_advance_finish [secondWordEffect, stackPtr, BitVec.add_zero]

end P256.Proofs.PublicKeyWrapper.Compute.Tag
