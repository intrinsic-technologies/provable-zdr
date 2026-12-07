import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Proofs.SecretKeyFromBytes.Scalar.Borrow
import P256.Proofs.Common.EffectCompose.Memory

set_option autoImplicit false

open P256.Proofs.Common.Field (AdvanceTriple)
open P256.Proofs.Program (boundary_ne_program inProgram_of_textOffset)

namespace P256.Proofs.SecretKeyFromBytes.Scalar.Entry

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

structure ZeroPre (s : RamState) : Prop where
  rip : s.RIP = 0x101aa2
  writable : ∀ off ∈ ([64,56,48,40] : List (BitVec 64)),
    P256.Proofs.Common.Instructions.CrossPageStore.Writable s (stackPtr s + off) 8
  codeApart : ∀ off ∈ ([64,56,48,40] : List (BitVec 64)), ∀ offset len : Nat,
    offset + len ≤ 118431 → RangeApart (stackPtr s + off) 8
      (Extracted.textAddress + BitVec.ofNat 64 offset) len

def zeroBytes : List UInt8 :=
  [72, 199, 68, 36, 64, 0, 0, 0, 0, 72, 199, 68, 36, 56, 0, 0, 0, 0, 72, 199, 68, 36, 48, 0, 0, 0, 0, 72, 199, 68, 36, 40, 0, 0, 0, 0]

def zeroEffect (s : RamState) : Effect :=
  { rip := 0x101ac6
    writes := [⟨(.mem (stackPtr s + 64) : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 56) : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 48) : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 40) : Operand 64), 0⟩] }

def zeroRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x101aa2 (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101aa2 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d8 64)) (by decide +kernel) rfl rfl 0),
   _root_.Crypto.BlockRow.ofStep 0x101aab (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101aab 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d8 56)) (by decide +kernel) rfl rfl 0),
   _root_.Crypto.BlockRow.ofStep 0x101ab4 (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101ab4 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d8 48)) (by decide +kernel) rfl rfl 0),
   _root_.Crypto.BlockRow.ofStep 0x101abd (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101abd 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d8 40)) (by decide +kernel) rfl rfl 0)]

theorem zero_correct_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode zeroRows) :
    _root_.Crypto.TracedBlock decode boundary ZeroPre (codeRange 0x101aa2 zeroBytes) zeroEffect 4 := by
  trace_advance_begin (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101aa2 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d8 64)) (by decide +kernel) rfl rfl 0) using (registered _ (List.getElem_mem (l := zeroRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre =>
    intro s h
    exact ⟨h.rip, h.writable 64 (by simp), h.codeApart 64 (by simp) 0x1aa2 9 (by decide)⟩
  case next =>
    intro s h
    exact boundary_ne_program hout (inProgram_of_textOffset 0x1aab (by decide))
  case av =>
    intro s h
    apply Effect.avoids_codeRange
    x86_norm [stackPtr]
    exact h.codeApart 64 (by simp) 0x1aa2 36 (by decide)
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101aab 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d8 56)) (by decide +kernel) rfl rfl 0) using (registered _ (List.getElem_mem (l := zeroRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101aa2 zeroBytes 9 9
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 56 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 56 (by simp) 0x1aab 9 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 56 (by simp) 0x1aa2 36 (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1ab4 (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101ab4 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d8 48)) (by decide +kernel) rfl rfl 0) using (registered _ (List.getElem_mem (l := zeroRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101aa2 zeroBytes 18 9
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 48 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 48 (by simp) 0x1ab4 9 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 48 (by simp) 0x1aa2 36 (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1abd (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101abd 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d8 40)) (by decide +kernel) rfl rfl 0) using (registered _ (List.getElem_mem (l := zeroRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101aa2 zeroBytes 27 9
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 40 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 40 (by simp) 0x1abd 9 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 40 (by simp) 0x1aa2 36 (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1ac6 (by decide))
  trace_advance_finish [zeroEffect, stackPtr, Operand.read_reg64]

end P256.Proofs.SecretKeyFromBytes.Scalar.Entry
