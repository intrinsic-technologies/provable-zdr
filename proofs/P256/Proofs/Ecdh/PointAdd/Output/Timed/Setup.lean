import P256.Proofs.Projective.Add.Output.Setup
import P256.Proofs.Ecdh.CountSteps

set_option autoImplicit false
open P256.Proofs.Common.Field (AdvanceTriple)
namespace P256.Proofs.Projective.Add.Output
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Field
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem yyPlusXY_setup_block_timed [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip) :
    _root_.Crypto.TracedBlock (fun _ => some []) boundary (fun s => s.RIP = 0x105b58)
      (codeRange 0x105b58 yyPlusXYSetupBytes) yyPlusXYSetupEffect 4 := by
  count_advance_begin (lea_r64_effect_step 0x105b58 0x48 (by simp [RexWPrefix]) 5 (.sib 4 none 0 (.d32 552)) (by decide +kernel) rfl rfl)
  case next =>
    intro _ _
    exact boundary_ne_program hout (inProgram_of_textOffset 0x5b60 (by decide))
  count_advance_then (lea_r64_effect_step 0x105b60 0x48 (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d8 40)) (by decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x105b58 yyPlusXYSetupBytes 8 5
  case mid =>
    intro s t _ hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5b65 (by decide))
  count_advance_then (lea_r64_effect_step 0x105b65 0x48 (by simp [RexWPrefix]) 2 (.sib 4 none 0 (.d8 8)) (by decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x105b58 yyPlusXYSetupBytes 13 5
  case mid =>
    intro s t _ hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5b6a (by decide))
  count_advance_then (mov_r64_r64_effect_step 0x105b6a 0x48 0xef (by simp [RexWPrefix]) (by decide +kernel))
  case sub => exact codeRange_slice_subset 0x105b58 yyPlusXYSetupBytes 18 3
  case mid =>
    intro s t _ hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5b6d (by decide))
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ hH
  refine ⟨?_,?_,?_,?_⟩
  · x86_norm [yyPlusXYSetupEffect]
  · x86_norm [yyPlusXYSetupEffect]
    all_goals (repeat constructor <;> rfl)
  · intro i; cases i <;> x86_norm [yyPlusXYSetupEffect]
  · x86_norm [yyPlusXYSetupEffect]

theorem yzBXZ3_setup_block_timed [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip) :
    _root_.Crypto.TracedBlock (fun _ => some []) boundary (fun s => s.RIP = 0x105bda)
      (codeRange 0x105bda yzBXZ3SetupBytes) yzBXZ3SetupEffect 4 := by
  count_advance_begin (lea_r64_effect_step 0x105bda 0x4c (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d32 136)) (by decide +kernel) rfl rfl)
  case next =>
    intro _ _
    exact boundary_ne_program hout (inProgram_of_textOffset 0x5be2 (by decide))
  count_advance_then (lea_r64_effect_step 0x105be2 0x48 (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d8 40)) (by decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x105bda yzBXZ3SetupBytes 8 5
  case mid =>
    intro s t _ hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5be7 (by decide))
  count_advance_then (lea_r64_effect_step 0x105be7 0x48 (by simp [RexWPrefix]) 2 (.sib 4 none 0 (.d8 8)) (by decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x105bda yzBXZ3SetupBytes 13 5
  case mid =>
    intro s t _ hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5bec (by decide))
  count_advance_then (mov_r64_r64_effect_step 0x105bec 0x4c 0xf7 (by simp [RexWPrefix]) (by decide +kernel))
  case sub => exact codeRange_slice_subset 0x105bda yzBXZ3SetupBytes 18 3
  case mid =>
    intro s t _ hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5bef (by decide))
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ hH
  refine ⟨?_,?_,?_,?_⟩
  · x86_norm [yzBXZ3SetupEffect]
  · x86_norm [yzBXZ3SetupEffect]
    all_goals (repeat constructor <;> rfl)
  · intro i; cases i <;> x86_norm [yzBXZ3SetupEffect]
  · x86_norm [yzBXZ3SetupEffect]

theorem x_setup_block_timed [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip) :
    _root_.Crypto.TracedBlock (fun _ => some []) boundary (fun s => s.RIP = 0x105bf4)
      (codeRange 0x105bf4 xSetupBytes) xSetupEffect 3 := by
  count_advance_begin (lea_r64_effect_step 0x105bf4 0x48 (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d8 8)) (by decide +kernel) rfl rfl)
  case next =>
    intro _ _
    exact boundary_ne_program hout (inProgram_of_textOffset 0x5bf9 (by decide))
  count_advance_then (mov_r64_r64_effect_step 0x105bf9 0x48 0xee (by simp [RexWPrefix]) (by decide +kernel))
  case sub => exact codeRange_slice_subset 0x105bf4 xSetupBytes 5 3
  case mid =>
    intro s t _ hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5bfc (by decide))
  count_advance_then (mov_r64_r64_effect_step 0x105bfc 0x4c 0xf2 (by simp [RexWPrefix]) (by decide +kernel))
  case sub => exact codeRange_slice_subset 0x105bf4 xSetupBytes 8 3
  case mid =>
    intro s t _ hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5bff (by decide))
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ hH
  refine ⟨?_,?_,?_,?_⟩
  · x86_norm [xSetupEffect]
  · x86_norm [xSetupEffect]
    all_goals (repeat constructor <;> rfl)
  · intro i; cases i <;> x86_norm [xSetupEffect]
  · x86_norm [xSetupEffect]

theorem yyPlusMinus_setup_block_timed [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip) :
    _root_.Crypto.TracedBlock (fun _ => some []) boundary (fun s => s.RIP = 0x105c5b)
      (codeRange 0x105c5b yyPlusMinusSetupBytes) yyPlusMinusSetupEffect 4 := by
  count_advance_begin (lea_r64_effect_step 0x105c5b 0x4c (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d32 136)) (by decide +kernel) rfl rfl)
  case next =>
    intro _ _
    exact boundary_ne_program hout (inProgram_of_textOffset 0x5c63 (by decide))
  count_advance_then (lea_r64_effect_step 0x105c63 0x48 (by simp [RexWPrefix]) 2 (.sib 4 none 0 (.d8 8)) (by decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x105c5b yyPlusMinusSetupBytes 8 5
  case mid =>
    intro s t _ hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5c68 (by decide))
  count_advance_then (mov_r64_r64_effect_step 0x105c68 0x4c 0xf7 (by simp [RexWPrefix]) (by decide +kernel))
  case sub => exact codeRange_slice_subset 0x105c5b yyPlusMinusSetupBytes 13 3
  case mid =>
    intro s t _ hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5c6b (by decide))
  count_advance_then (lea_r64_effect_step 0x105c6b 0x48 (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d32 360)) (by decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x105c5b yyPlusMinusSetupBytes 16 8
  case mid =>
    intro s t _ hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5c73 (by decide))
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ hH
  refine ⟨?_,?_,?_,?_⟩
  · x86_norm [yyPlusMinusSetupEffect]
  · x86_norm [yyPlusMinusSetupEffect]
    all_goals (repeat constructor <;> rfl)
  · intro i; cases i <;> x86_norm [yyPlusMinusSetupEffect]
  · x86_norm [yyPlusMinusSetupEffect]

theorem xxMinusBXZ3_setup_block_timed [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip) :
    _root_.Crypto.TracedBlock (fun _ => some []) boundary (fun s => s.RIP = 0x105cac)
      (codeRange 0x105cac xxMinusBXZ3SetupBytes) xxMinusBXZ3SetupEffect 4 := by
  count_advance_begin (lea_r64_effect_step 0x105cac 0x4c (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d8 40)) (by decide +kernel) rfl rfl)
  case next =>
    intro _ _
    exact boundary_ne_program hout (inProgram_of_textOffset 0x5cb1 (by decide))
  count_advance_then (lea_r64_effect_step 0x105cb1 0x48 (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d8 8)) (by decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x105cac xxMinusBXZ3SetupBytes 5 5
  case mid =>
    intro s t _ hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5cb6 (by decide))
  count_advance_then (mov_r64_r64_effect_step 0x105cb6 0x4c 0xff (by simp [RexWPrefix]) (by decide +kernel))
  case sub => exact codeRange_slice_subset 0x105cac xxMinusBXZ3SetupBytes 10 3
  case mid =>
    intro s t _ hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5cb9 (by decide))
  count_advance_then (mov_r64_r64_effect_step 0x105cb9 0x4c 0xe2 (by simp [RexWPrefix]) (by decide +kernel))
  case sub => exact codeRange_slice_subset 0x105cac xxMinusBXZ3SetupBytes 13 3
  case mid =>
    intro s t _ hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5cbc (by decide))
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ hH
  refine ⟨?_,?_,?_,?_⟩
  · x86_norm [xxMinusBXZ3SetupEffect]
  · x86_norm [xxMinusBXZ3SetupEffect]
    all_goals (repeat constructor <;> rfl)
  · intro i; cases i <;> x86_norm [xxMinusBXZ3SetupEffect]
  · x86_norm [xxMinusBXZ3SetupEffect]

theorem y_setup_block_timed [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip) :
    _root_.Crypto.TracedBlock (fun _ => some []) boundary (fun s => s.RIP = 0x105cc1)
      (codeRange 0x105cc1 ySetupBytes) ySetupEffect 3 := by
  count_advance_begin (lea_r64_effect_step 0x105cc1 0x48 (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d8 8)) (by decide +kernel) rfl rfl)
  case next =>
    intro _ _
    exact boundary_ne_program hout (inProgram_of_textOffset 0x5cc6 (by decide))
  count_advance_then (mov_r64_r64_effect_step 0x105cc6 0x4c 0xf6 (by simp [RexWPrefix]) (by decide +kernel))
  case sub => exact codeRange_slice_subset 0x105cc1 ySetupBytes 5 3
  case mid =>
    intro s t _ hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5cc9 (by decide))
  count_advance_then (mov_r64_r64_effect_step 0x105cc9 0x4c 0xfa (by simp [RexWPrefix]) (by decide +kernel))
  case sub => exact codeRange_slice_subset 0x105cc1 ySetupBytes 8 3
  case mid =>
    intro s t _ hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5ccc (by decide))
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ hH
  refine ⟨?_,?_,?_,?_⟩
  · x86_norm [ySetupEffect]
  · x86_norm [ySetupEffect]
    all_goals (repeat constructor <;> rfl)
  · intro i; cases i <;> x86_norm [ySetupEffect]
  · x86_norm [ySetupEffect]

theorem yyMinusYZ_setup_block_timed [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip) :
    _root_.Crypto.TracedBlock (fun _ => some []) boundary (fun s => s.RIP = 0x105cf5)
      (codeRange 0x105cf5 yyMinusYZSetupBytes) yyMinusYZSetupEffect 4 := by
  count_advance_begin (lea_r64_effect_step 0x105cf5 0x4c (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d8 40)) (by decide +kernel) rfl rfl)
  case next =>
    intro _ _
    exact boundary_ne_program hout (inProgram_of_textOffset 0x5cfa (by decide))
  count_advance_then (mov_r64_r64_effect_step 0x105cfa 0x4c 0xf7 (by simp [RexWPrefix]) (by decide +kernel))
  case sub => exact codeRange_slice_subset 0x105cf5 yyMinusYZSetupBytes 5 3
  case mid =>
    intro s t _ hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5cfd (by decide))
  count_advance_then (lea_r64_effect_step 0x105cfd 0x48 (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d32 328)) (by decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x105cf5 yyMinusYZSetupBytes 8 8
  case mid =>
    intro s t _ hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5d05 (by decide))
  count_advance_then (lea_r64_effect_step 0x105d05 0x48 (by simp [RexWPrefix]) 2 (.sib 4 none 0 (.d32 264)) (by decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x105cf5 yyMinusYZSetupBytes 16 8
  case mid =>
    intro s t _ hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5d0d (by decide))
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ hH
  refine ⟨?_,?_,?_,?_⟩
  · x86_norm [yyMinusYZSetupEffect]
  · x86_norm [yyMinusYZSetupEffect]
    all_goals (repeat constructor <;> rfl)
  · intro i; cases i <;> x86_norm [yyMinusYZSetupEffect]
  · x86_norm [yyMinusYZSetupEffect]

theorem xyXXMinus_setup_block_timed [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip) :
    _root_.Crypto.TracedBlock (fun _ => some []) boundary (fun s => s.RIP = 0x105d12)
      (codeRange 0x105d12 xyXXMinusSetupBytes) xyXXMinusSetupEffect 4 := by
  count_advance_begin (lea_r64_effect_step 0x105d12 0x4c (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d8 8)) (by decide +kernel) rfl rfl)
  case next =>
    intro _ _
    exact boundary_ne_program hout (inProgram_of_textOffset 0x5d17 (by decide))
  count_advance_then (mov_r64_r64_effect_step 0x105d17 0x4c 0xff (by simp [RexWPrefix]) (by decide +kernel))
  case sub => exact codeRange_slice_subset 0x105d12 xyXXMinusSetupBytes 5 3
  case mid =>
    intro s t _ hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5d1a (by decide))
  count_advance_then (lea_r64_effect_step 0x105d1a 0x48 (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d32 232)) (by decide +kernel) rfl rfl)
  case sub => exact codeRange_slice_subset 0x105d12 xyXXMinusSetupBytes 8 8
  case mid =>
    intro s t _ hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5d22 (by decide))
  count_advance_then (mov_r64_r64_effect_step 0x105d22 0x4c 0xea (by simp [RexWPrefix]) (by decide +kernel))
  case sub => exact codeRange_slice_subset 0x105d12 xyXXMinusSetupBytes 16 3
  case mid =>
    intro s t _ hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5d25 (by decide))
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ hH
  refine ⟨?_,?_,?_,?_⟩
  · x86_norm [xyXXMinusSetupEffect]
  · x86_norm [xyXXMinusSetupEffect]
    all_goals (repeat constructor <;> rfl)
  · intro i; cases i <;> x86_norm [xyXXMinusSetupEffect]
  · x86_norm [xyXXMinusSetupEffect]

theorem z_setup_block_timed [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip) :
    _root_.Crypto.TracedBlock (fun _ => some []) boundary (fun s => s.RIP = 0x105d2a)
      (codeRange 0x105d2a zSetupBytes) zSetupEffect 3 := by
  count_advance_begin (lea_r64_effect_step 0x105d2a 0x48 (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d32 136)) (by decide +kernel) rfl rfl)
  case next =>
    intro _ _
    exact boundary_ne_program hout (inProgram_of_textOffset 0x5d32 (by decide))
  count_advance_then (mov_r64_r64_effect_step 0x105d32 0x4c 0xf6 (by simp [RexWPrefix]) (by decide +kernel))
  case sub => exact codeRange_slice_subset 0x105d2a zSetupBytes 8 3
  case mid =>
    intro s t _ hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5d35 (by decide))
  count_advance_then (mov_r64_r64_effect_step 0x105d35 0x4c 0xfa (by simp [RexWPrefix]) (by decide +kernel))
  case sub => exact codeRange_slice_subset 0x105d2a zSetupBytes 11 3
  case mid =>
    intro s t _ hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5d38 (by decide))
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ hH
  refine ⟨?_,?_,?_,?_⟩
  · x86_norm [zSetupEffect]
  · x86_norm [zSetupEffect]
    all_goals (repeat constructor <;> rfl)
  · intro i; cases i <;> x86_norm [zSetupEffect]
  · x86_norm [zSetupEffect]

end P256.Proofs.Projective.Add.Output
