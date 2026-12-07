import P256.Proofs.Projective.Add.Products.Registers
import P256.Proofs.Ecdh.CountSteps

set_option autoImplicit false
open P256.Proofs.Common.Field (AdvanceTriple)
namespace P256.Proofs.Projective.Add.Products
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem xx_registers_timed [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip) :
    _root_.Crypto.TracedBlock (fun _ => some []) boundary (fun s => s.RIP = 0x10524d)
      (codeRange 0x10524d xxRegisterBytes) xxRegisterEffect 3 := by
  count_advance_begin (lea_r64_effect_step 0x10524d 0x48 (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d8 72)) (by decide) rfl rfl)
  case next =>
    intro _ _
    exact boundary_ne_program hout (inProgram_of_textOffset 0x5252 (by decide))
  count_advance_then (lea_r64_effect_step 0x105252 0x48 (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d8 40)) (by decide) rfl rfl)
  case sub => exact codeRange_slice_subset 0x10524d xxRegisterBytes 5 5
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip, ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5257 (by decide))
  count_advance_then (lea_r64_effect_step 0x105257 0x48 (by simp [RexWPrefix]) 2 (.sib 4 none 0 (.d8 8)) (by decide) rfl rfl)
  case sub => exact codeRange_slice_subset 0x10524d xxRegisterBytes 10 5
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip, ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x525c (by decide))
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ hH
  refine ⟨?_,?_,?_,?_⟩
  · x86_norm [xxRegisterEffect]
  · x86_norm [xxRegisterEffect]
    all_goals simp [stackPtr, Operand.read_reg64]
  · intro i; cases i <;> x86_norm [xxRegisterEffect]
  · x86_norm [xxRegisterEffect]

end P256.Proofs.Projective.Add.Products
