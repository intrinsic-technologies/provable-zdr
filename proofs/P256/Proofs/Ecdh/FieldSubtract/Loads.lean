import P256.Proofs.Field.Subtract.Loads
import P256.Proofs.Ecdh.CountSteps

set_option autoImplicit false
namespace P256.Proofs.Field.Subtract
open P256.Proofs.Program (boundary_ne_program inProgram_of_textOffset)
open P256.Proofs.Common.Field (AdvanceTriple)
open P256.Proofs.SecretKeyFromBytes.Scalar (Limbs)
open P256.Proofs.Field.Montgomery.Reduction
open P256.Spec.Program.Routines
open P256.Spec P256.Spec.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs

set_option maxHeartbeats 800000 in
theorem load_limbs_correct_timed [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip) :
    _root_.Crypto.TracedBlock (fun _ => some []) boundary LoadLimbsPre (codeRange 0x113f24 loadLimbsBytes) loadLimbsEffect 8 := by
  count_advance_begin (mov_r64_m64_effect_step 0x113f24 0x4c
    (by simp [RexWPrefix]) 1 (.base 6 .none) (by decide +kernel) rfl rfl)
  case pre =>
    intro s h
    refine ⟨h.rip, ?_⟩
    exact h.left 0 (by simp)
  case next =>
    intro s h
    exact boundary_ne_program hout (inProgram_of_textOffset 0x13f27 (by decide))
  count_advance_then (mov_r64_m64_effect_step 0x113f27 0x4c
    (by simp [RexWPrefix]) 0 (.base 6 (.d8 8)) (by decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x113f24 loadLimbsBytes 3 4
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      exact hP.left 8 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x13f2b (by decide))
  count_advance_then (mov_r64_m64_effect_step 0x113f2b 0x4c
    (by simp [RexWPrefix]) 2 (.base 6 (.d8 16)) (by decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x113f24 loadLimbsBytes 7 4
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      exact hP.left 16 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x13f2f (by decide))
  count_advance_then (mov_r64_m64_effect_step 0x113f2f 0x48
    (by simp [RexWPrefix]) 1 (.base 6 (.d8 24)) (by decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x113f24 loadLimbsBytes 11 4
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      exact hP.left 24 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x13f33 (by decide))
  count_advance_then (mov_r64_m64_effect_step 0x113f33 0x4c
    (by simp [RexWPrefix]) 6 (.base 2 .none) (by decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x113f24 loadLimbsBytes 15 3
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      exact hP.right 0 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x13f36 (by decide))
  count_advance_then (mov_r64_m64_effect_step 0x113f36 0x48
    (by simp [RexWPrefix]) 3 (.base 2 (.d8 8)) (by decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x113f24 loadLimbsBytes 18 4
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      exact hP.right 8 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x13f3a (by decide))
  count_advance_then (mov_r64_m64_effect_step 0x113f3a 0x4c
    (by simp [RexWPrefix]) 3 (.base 2 (.d8 16)) (by decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x113f24 loadLimbsBytes 22 4
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      exact hP.right 16 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x13f3e (by decide))
  count_advance_then (mov_r64_m64_effect_step 0x113f3e 0x48
    (by simp [RexWPrefix]) 6 (.base 2 (.d8 24)) (by decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x113f24 loadLimbsBytes 26 4
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      exact hP.right 24 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x13f42 (by decide))
  trace_advance_finish [loadLimbsEffect]

end P256.Proofs.Field.Subtract
