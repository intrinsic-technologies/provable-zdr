import P256.Proofs.Projective.Add.Products.Registers
import P256.Proofs.Ecdh.CountSteps

set_option autoImplicit false
open P256.Proofs.Common.Field (AdvanceTriple)
namespace P256.Proofs.Projective.Add.Products
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem zz_registers_timed [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip) :
    _root_.Crypto.TracedBlock (fun _ => some []) boundary (fun s => s.RIP = 0x105308)
      (codeRange 0x105308 zzRegisterBytes) zzRegisterEffect 4 := by
  count_advance_begin (lea_r64_effect_step 0x105308 0x48 (by simp [RexWPrefix]) 5 (.sib 4 none 0 (.d8 104)) (by decide) rfl rfl)
  case next =>
    intro _ _
    exact boundary_ne_program hout (inProgram_of_textOffset 0x530d (by decide))
  count_advance_then (lea_r64_effect_step 0x10530d 0x48 (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d8 40)) (by decide) rfl rfl)
  case sub => exact codeRange_slice_subset 0x105308 zzRegisterBytes 5 5
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip, ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5312 (by decide))
  count_advance_then (lea_r64_effect_step 0x105312 0x48 (by simp [RexWPrefix]) 2 (.sib 4 none 0 (.d8 8)) (by decide) rfl rfl)
  case sub => exact codeRange_slice_subset 0x105308 zzRegisterBytes 10 5
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip, ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x5317 (by decide))
  count_advance_then (mov_r64_r64_effect_step 0x105317 0x48 0xef (by simp [RexWPrefix]) (by decide))
  case sub => exact codeRange_slice_subset 0x105308 zzRegisterBytes 15 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip, ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x531a (by decide))
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ hH
  refine ⟨?_,?_,?_,?_⟩
  · x86_norm [zzRegisterEffect]
  · x86_norm [zzRegisterEffect]
    all_goals simp [stackPtr, Operand.read_reg64]
  · intro i; cases i <;> x86_norm [zzRegisterEffect]
  · x86_norm [zzRegisterEffect]

end P256.Proofs.Projective.Add.Products
