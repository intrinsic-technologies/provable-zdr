import P256.Proofs.Projective.Add.Combinations.YYPlus
import P256.Proofs.Ecdh.CountSteps

set_option autoImplicit false
open P256.Proofs.Common.Field (AdvanceTriple)
namespace P256.Proofs.Projective.Add.Combinations
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Field
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem YYPlus_block_timed [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip) :
    _root_.Crypto.TracedBlock (fun _ => some []) boundary (SetupPre 0x1058e6) (codeRange 0x1058e6 YYPlusBytes) YYPlusEffect 3 := by
  count_advance_begin (lea_r64_effect_step 0x1058e6 0x48 (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d32 360)) (by decide) rfl rfl)
  case next => intro s hP; exact boundary_ne_program hout (inProgram_of_textOffset 0x58ee (by decide))
  count_advance_then (lea_r64_effect_step 0x1058ee 0x48 (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d32 168)) (by decide) rfl rfl)
  case sub => exact codeRange_slice_subset 0x1058e6 YYPlusBytes 8 8
  case mid =>
    intro s t hP hH hO
    exact ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program hout (inProgram_of_textOffset 0x58f6 (by decide))⟩
  count_advance_then (mov_r64_r64_effect_step 0x1058f6 0x4c 0xea (by simp [RexWPrefix]) (by decide))
  case sub => exact codeRange_slice_subset 0x1058e6 YYPlusBytes 16 3
  case mid =>
    intro s t hP hH hO
    exact ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program hout (inProgram_of_textOffset 0x58f9 (by decide))⟩
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t hP hH
  refine ⟨?_,?_,?_,?_⟩
  · x86_norm [YYPlusEffect]
    all_goals (repeat first | constructor | rfl)
  · x86_norm [YYPlusEffect]
    all_goals (repeat first | constructor | rfl)
  · intro i; cases i <;> x86_norm [YYPlusEffect]
  · x86_norm [YYPlusEffect]
    all_goals (repeat first | constructor | rfl)

end P256.Proofs.Projective.Add.Combinations
