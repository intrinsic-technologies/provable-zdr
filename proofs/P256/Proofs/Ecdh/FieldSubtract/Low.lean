import P256.Proofs.Field.Subtract.Low
import P256.Proofs.Ecdh.CountSteps

set_option autoImplicit false
namespace P256.Proofs.Field.Subtract
open P256.Proofs.Program (boundary_ne_program inProgram_of_textOffset)
open P256.Proofs.Common.Field (AdvanceTriple)
open P256.Proofs.SecretKeyFromBytes.Scalar (Limbs)
open P256.Proofs.Field.Montgomery.Reduction
open P256.Spec.Program.Routines
open P256.Spec P256.Spec.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs

set_option maxHeartbeats 1600000 in
theorem borrow_low_correct_timed [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip) :
    _root_.Crypto.TracedBlock (fun _ => some []) boundary (BorrowSlotPre 0x113f42)
      (codeRange 0x113f42 borrowLowBytes) borrowLowEffect 14 := by
  count_advance_begin (mov_r64_r64_effect_step 0x113f42 0x4c 0xc8 (by unfold RexWPrefix; decide +kernel) rfl)
  case next =>
    intro s h
    exact boundary_ne_program hout (inProgram_of_textOffset 0x13f45 (by decide +kernel))
  count_advance_then (sub_r64_r64_effect_step 0x113f45 0x4c 0xf0 (by unfold RexWPrefix; decide +kernel) rfl)
  case sub => exact codeRange_slice_subset 0x113f42 borrowLowBytes 3 3
  case mid => count_reg_transition hout, 0x13f48
  count_advance_then (not_r64_effect_step 0x113f48 0x49 0xd1 (by unfold RexWPrefix; decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x113f42 borrowLowBytes 6 3
  case mid => count_reg_transition hout, 0x13f4b
  count_advance_then (mov_r64_r64_effect_step 0x113f4b 0x4c 0xf2 (by unfold RexWPrefix; decide +kernel) rfl)
  case sub => exact codeRange_slice_subset 0x113f42 borrowLowBytes 9 3
  case mid => count_reg_transition hout, 0x13f4e
  count_advance_then (and_r64_r64_effect_step 0x113f4e 0x4c 0xca (by unfold RexWPrefix; decide +kernel) rfl)
  case sub => exact codeRange_slice_subset 0x113f42 borrowLowBytes 12 3
  case mid => count_reg_transition hout, 0x13f51
  count_advance_then (P256.Proofs.Common.Field.FieldNeg.Instructions.or_r64_r64_effect_step 0x113f51 0x4d 0xf1 (by unfold RexWPrefix; decide +kernel) rfl)
  case sub => exact codeRange_slice_subset 0x113f42 borrowLowBytes 15 3
  case mid => count_reg_transition hout, 0x13f54
  count_advance_then (and_r64_r64_effect_step 0x113f54 0x49 0xc1 (by unfold RexWPrefix; decide +kernel) rfl)
  case sub => exact codeRange_slice_subset 0x113f42 borrowLowBytes 18 3
  case mid => count_reg_transition hout, 0x13f57
  count_advance_then (P256.Proofs.Common.Field.FieldNeg.Instructions.or_r64_r64_effect_step 0x113f57 0x49 0xd1 (by unfold RexWPrefix; decide +kernel) rfl)
  case sub => exact codeRange_slice_subset 0x113f42 borrowLowBytes 21 3
  case mid => count_reg_transition hout, 0x13f5a
  count_advance_then (shr_r64_imm8_effect_step 0x113f5a 0x49 0xe9 63 (by unfold RexWPrefix; decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x113f42 borrowLowBytes 24 4
  case mid => count_reg_transition hout, 0x13f5e
  count_advance_then (mov_m64_r64_effect_step 0x113f5e 0x4c (by unfold RexWPrefix; decide +kernel) 1 (.sib 4 none 0 .none) (by decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x113f42 borrowLowBytes 28 4
  case mid =>
    intro s t hP hH hO
    refine ⟨StorePre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_ ?_, ?_, ?_⟩
    · x86_norm [BitVec.add_zero]
      exact hP.writable
    · x86_norm [BitVec.add_zero]
      exact hP.apart 0x13f5e 4 (by decide +kernel)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [BitVec.add_zero]
      exact hP.apart 0x13f42 44 (by decide +kernel)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x13f62 (by decide +kernel))
  count_advance_then (mov_r64_r64_effect_step 0x113f62 0x48 0xe2 (by unfold RexWPrefix; decide +kernel) rfl)
  case sub => exact codeRange_slice_subset 0x113f42 borrowLowBytes 32 3
  case mid => count_reg_transition hout, 0x13f65
  count_advance_then (xor_r32_r32_rex_effect_step 0x113f65 0x45 0xc9 (by unfold RexNoWPrefix; decide +kernel) rfl)
  case sub => exact codeRange_slice_subset 0x113f42 borrowLowBytes 35 3
  case mid => count_reg_transition hout, 0x13f68
  count_advance_then (xor_r32_r32_effect_step 0x113f68 0xd2 rfl)
  case sub => exact codeRange_slice_subset 0x113f42 borrowLowBytes 38 2
  case mid => count_reg_transition hout, 0x13f6a
  count_advance_then (P256.Proofs.Common.Field.Instructions.sub_r64_m64_effect_step 0x113f6a 0x48 (by unfold RexWPrefix; decide +kernel) 2 (.sib 4 none 0 .none) (by decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x113f42 borrowLowBytes 40 4
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm [BitVec.add_zero]
      exact hP.writable.readable
    · apply Effect.Avoids.of_noMem
      simp [P256.Proofs.Common.Field.Instructions.subR64M64Effect_components, Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x13f6e (by decide +kernel))
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ hH
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [borrowLowEffect, stackPtr, BitVec.xor_self, BitVec.zero_sub, BitVec.add_zero]
    all_goals try simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    all_goals (repeat' constructor)
  · x86_norm [borrowLowEffect, stackPtr, BitVec.xor_self, BitVec.zero_sub, BitVec.add_zero]
    all_goals try simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    all_goals (repeat' constructor)
  · intro i; cases i <;> x86_norm [borrowLowEffect, stackPtr, BitVec.xor_self, BitVec.zero_sub, BitVec.add_zero]
    all_goals try simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    all_goals (repeat' constructor)
  · x86_norm [borrowLowEffect, stackPtr, BitVec.xor_self, BitVec.zero_sub, BitVec.add_zero]
    all_goals try simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    all_goals (repeat' constructor)

end P256.Proofs.Field.Subtract
