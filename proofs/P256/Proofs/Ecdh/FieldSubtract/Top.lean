import P256.Proofs.Field.Subtract.Top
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
theorem borrow_top_correct_timed [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip) :
    _root_.Crypto.TracedBlock (fun _ => some []) boundary (BorrowSlotPre 0x113fcc)
      (codeRange 0x113fcc borrowTopBytes) borrowTopEffect 18 := by
  count_advance_begin (P256.Proofs.Common.Field.Instructions.sub_r64_m64_effect_step 0x113fcc 0x4c (by unfold RexWPrefix; decide +kernel) 2 (.sib 4 none 0 .none) (by decide +kernel) rfl rfl)
  case pre =>
    intro s h
    refine ⟨h.rip, ?_⟩
    change MemReadable s (stackPtr s + 0#64) 8
    simpa only [BitVec.add_zero] using h.writable.readable
  case next =>
    intro s h
    exact boundary_ne_program hout (inProgram_of_textOffset 0x13fd0 (by decide +kernel))
  count_advance_then (mov_r64_r64_effect_step 0x113fd0 0x49 0xcb (by unfold RexWPrefix; decide +kernel) rfl)
  case sub => exact codeRange_slice_subset 0x113fcc borrowTopBytes 4 3
  case mid => count_reg_transition hout, 0x13fd3
  count_advance_then (sub_r64_r64_effect_step 0x113fd3 0x49 0xf3 (by unfold RexWPrefix; decide +kernel) rfl)
  case sub => exact codeRange_slice_subset 0x113fcc borrowTopBytes 7 3
  case mid => count_reg_transition hout, 0x13fd6
  count_advance_then (P256.Proofs.Common.Instructions.sar_r64_imm8_effect_step 0x113fd6 0x49 0xfa 63 (by unfold RexWPrefix; decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x113fcc borrowTopBytes 10 4
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [P256.Proofs.Common.Instructions.sarR64Effect_components, Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x13fda (by decide +kernel))
  count_advance_then (add_r64_r64_effect_step 0x113fda 0x4d 0xda (by unfold RexWPrefix; decide +kernel) rfl)
  case sub => exact codeRange_slice_subset 0x113fcc borrowTopBytes 14 3
  case mid => count_reg_transition hout, 0x13fdd
  count_advance_then (not_r64_effect_step 0x113fdd 0x48 0xd1 (by unfold RexWPrefix; decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x113fcc borrowTopBytes 17 3
  case mid => count_reg_transition hout, 0x13fe0
  count_advance_then (mov_r64_r64_effect_step 0x113fe0 0x49 0xf3 (by unfold RexWPrefix; decide +kernel) rfl)
  case sub => exact codeRange_slice_subset 0x113fcc borrowTopBytes 20 3
  case mid => count_reg_transition hout, 0x13fe3
  count_advance_then (and_r64_r64_effect_step 0x113fe3 0x49 0xcb (by unfold RexWPrefix; decide +kernel) rfl)
  case sub => exact codeRange_slice_subset 0x113fcc borrowTopBytes 23 3
  case mid => count_reg_transition hout, 0x13fe6
  count_advance_then (P256.Proofs.Common.Field.FieldNeg.Instructions.or_r64_r64_effect_step 0x113fe6 0x48 0xf1 (by unfold RexWPrefix; decide +kernel) rfl)
  case sub => exact codeRange_slice_subset 0x113fcc borrowTopBytes 26 3
  case mid => count_reg_transition hout, 0x13fe9
  count_advance_then (and_r64_r64_effect_step 0x113fe9 0x4c 0xd1 (by unfold RexWPrefix; decide +kernel) rfl)
  case sub => exact codeRange_slice_subset 0x113fcc borrowTopBytes 29 3
  case mid => count_reg_transition hout, 0x13fec
  count_advance_then (P256.Proofs.Common.Field.FieldNeg.Instructions.or_r64_r64_effect_step 0x113fec 0x4c 0xd9 (by unfold RexWPrefix; decide +kernel) rfl)
  case sub => exact codeRange_slice_subset 0x113fcc borrowTopBytes 32 3
  case mid => count_reg_transition hout, 0x13fef
  count_advance_then (shr_r64_imm8_effect_step 0x113fef 0x48 0xe9 63 (by unfold RexWPrefix; decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x113fcc borrowTopBytes 35 4
  case mid => count_reg_transition hout, 0x13ff3
  count_advance_then (mov_m64_r64_effect_step 0x113ff3 0x48 (by unfold RexWPrefix; decide +kernel) 1 (.sib 4 none 0 .none) (by decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x113fcc borrowTopBytes 39 4
  case mid =>
    intro s t hP hH hO
    refine ⟨StorePre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_ ?_, ?_, ?_⟩
    · x86_norm [BitVec.add_zero]
      exact hP.writable
    · x86_norm [BitVec.add_zero]
      exact hP.apart 0x13ff3 4 (by decide +kernel)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [BitVec.add_zero]
      exact hP.apart 0x13fcc 62 (by decide +kernel)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x13ff7 (by decide +kernel))
  count_advance_then (mov_r64_r64_effect_step 0x113ff7 0x48 0xe1 (by unfold RexWPrefix; decide +kernel) rfl)
  case sub => exact codeRange_slice_subset 0x113fcc borrowTopBytes 43 3
  case mid => count_reg_transition hout, 0x13ffa
  count_advance_then (P256.Proofs.Common.Field.Instructions.sub_r64_m64_effect_step 0x113ffa 0x4c (by unfold RexWPrefix; decide +kernel) 1 (.sib 4 none 0 .none) (by decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x113fcc borrowTopBytes 46 4
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm [BitVec.add_zero]
      exact hP.writable.readable
    · apply Effect.Avoids.of_noMem
      simp [P256.Proofs.Common.Field.Instructions.subR64M64Effect_components, Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x13ffe (by decide +kernel))
  count_advance_then (shr_r64_imm8_effect_step 0x113ffe 0x49 0xe9 63 (by unfold RexWPrefix; decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x113fcc borrowTopBytes 50 4
  case mid => count_reg_transition hout, 0x14002
  count_advance_then (mov_m64_r64_effect_step 0x114002 0x4c (by unfold RexWPrefix; decide +kernel) 1 (.sib 4 none 0 .none) (by decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x113fcc borrowTopBytes 54 4
  case mid =>
    intro s t hP hH hO
    refine ⟨StorePre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_ ?_, ?_, ?_⟩
    · x86_norm [BitVec.add_zero]
      exact hP.writable
    · x86_norm [BitVec.add_zero]
      exact hP.apart 0x14002 4 (by decide +kernel)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [BitVec.add_zero]
      exact hP.apart 0x13fcc 62 (by decide +kernel)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x14006 (by decide +kernel))
  count_advance_then (mov_r64_m64_effect_step 0x114006 0x48 (by unfold RexWPrefix; decide +kernel) 1 (.sib 4 none 0 .none) (by decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x113fcc borrowTopBytes 58 4
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm [BitVec.add_zero]
      exact hP.writable.readable
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1400a (by decide +kernel))
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ hH
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [borrowTopEffect, stackPtr, BitVec.xor_self, BitVec.zero_sub, BitVec.add_zero]
    all_goals try simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    all_goals (repeat' constructor)
  · x86_norm [borrowTopEffect, stackPtr, BitVec.xor_self, BitVec.zero_sub, BitVec.add_zero]
    all_goals try simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    all_goals (repeat' constructor)
  · intro i; cases i <;> x86_norm [borrowTopEffect, stackPtr, BitVec.xor_self, BitVec.zero_sub, BitVec.add_zero]
    all_goals try simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    all_goals (repeat' constructor)
  · x86_norm [borrowTopEffect, stackPtr, BitVec.xor_self, BitVec.zero_sub, BitVec.add_zero]
    all_goals try simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    all_goals (repeat' constructor)

end P256.Proofs.Field.Subtract
