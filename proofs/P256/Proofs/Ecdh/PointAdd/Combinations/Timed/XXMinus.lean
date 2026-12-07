import P256.Proofs.Projective.Add.Combinations.XXMinus
import P256.Proofs.Ecdh.CountSteps

set_option autoImplicit false
open P256.Proofs.Common.Field (AdvanceTriple)
namespace P256.Proofs.Projective.Add.Combinations
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Field
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem XXMinus_block_timed [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip) :
    _root_.Crypto.TracedBlock (fun _ => some []) boundary (SetupPre 0x105ada) (codeRange 0x105ada XXMinusBytes) XXMinusEffect 4 := by
  count_advance_begin (lea_r64_effect_step 0x105ada 0x4c (by simp [RexWPrefix]) 5 (.sib 4 none 0 (.d32 200)) (by decide) rfl rfl)
  case next => intro s hP; exact boundary_ne_program hout (inProgram_of_textOffset 0x5ae2 (by decide))
  count_advance_then (mov_r64_r64_effect_step 0x105ae2 0x4c 0xef (by simp [RexWPrefix]) (by decide))
  case sub => exact codeRange_slice_subset 0x105ada XXMinusBytes 8 3
  case mid =>
    intro s t hP hH hO
    exact ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program hout (inProgram_of_textOffset 0x5ae5 (by decide))⟩
  count_advance_then (mov_r64_r64_effect_step 0x105ae5 0x4c 0xfe (by simp [RexWPrefix]) (by decide))
  case sub => exact codeRange_slice_subset 0x105ada XXMinusBytes 11 3
  case mid =>
    intro s t hP hH hO
    exact ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program hout (inProgram_of_textOffset 0x5ae8 (by decide))⟩
  count_advance_then (mov_r64_r64_effect_step 0x105ae8 0x48 0xea (by simp [RexWPrefix]) (by decide))
  case sub => exact codeRange_slice_subset 0x105ada XXMinusBytes 14 3
  case mid =>
    intro s t hP hH hO
    exact ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _,
      boundary_ne_program hout (inProgram_of_textOffset 0x5aeb (by decide))⟩
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t hP hH
  refine ⟨?_,?_,?_,?_⟩
  · x86_norm [XXMinusEffect]
    all_goals (repeat first | constructor | rfl)
  · x86_norm [XXMinusEffect]
    all_goals (repeat first | constructor | rfl)
  · intro i; cases i <;> x86_norm [XXMinusEffect]
  · x86_norm [XXMinusEffect]
    all_goals (repeat first | constructor | rfl)

end P256.Proofs.Projective.Add.Combinations
