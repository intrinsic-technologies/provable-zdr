import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Proofs.SecretKeyFromBytes.Scalar.Borrow
import P256.Proofs.Common.EffectCompose.Memory

set_option autoImplicit false

open P256.Proofs.Common.Field (AdvanceTriple)
open P256.Proofs.Program (boundary_ne_program inProgram_of_textOffset)

namespace P256.Proofs.PublicKeyWrapper.Compute.Tag.Entry

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

structure ZeroPre (s : RamState) : Prop where
  rip : s.RIP = 0x101dd7
  writable : ∀ off ∈ ([192,184,176,168] : List (BitVec 64)),
    P256.Proofs.Common.Instructions.CrossPageStore.Writable s (stackPtr s + off) 8
  codeApart : ∀ off ∈ ([192,184,176,168] : List (BitVec 64)), ∀ offset len : Nat,
    offset + len ≤ 118431 → RangeApart (stackPtr s + off) 8
      (Extracted.textAddress + BitVec.ofNat 64 offset) len

def zeroBytes : List UInt8 :=
  [0x48,0xc7,0x84,0x24,0xc0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x48,0xc7,0x84,0x24,0xb8,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x48,0xc7,0x84,0x24,0xb0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x48,0xc7,0x84,0x24,0xa8,0x0,0x0,0x0,0x0,0x0,0x0,0x0]

def zeroEffect (s : RamState) : Effect :=
  { rip := 0x101e07
    writes := [⟨(.mem (stackPtr s + 192) : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 184) : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 176) : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 168) : Operand 64), 0⟩] }

def zeroRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x101dd7 (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101dd7 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d32 192)) (by decide +kernel) rfl rfl 0),
   _root_.Crypto.BlockRow.ofStep 0x101de3 (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101de3 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d32 184)) (by decide +kernel) rfl rfl 0),
   _root_.Crypto.BlockRow.ofStep 0x101def (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101def 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d32 176)) (by decide +kernel) rfl rfl 0),
   _root_.Crypto.BlockRow.ofStep 0x101dfb (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101dfb 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d32 168)) (by decide +kernel) rfl rfl 0)]

theorem zero_correct_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode zeroRows) :
    _root_.Crypto.TracedBlock decode boundary ZeroPre (codeRange 0x101dd7 zeroBytes) zeroEffect 4 := by
  trace_advance_begin (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101dd7 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d32 192)) (by decide +kernel) rfl rfl 0) using (registered _ (List.getElem_mem (l := zeroRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre =>
    intro s h
    exact ⟨h.rip, h.writable 192 (by simp), h.codeApart 192 (by simp) 0x1dd7 12 (by decide)⟩
  case next =>
    intro s h
    exact boundary_ne_program hout (inProgram_of_textOffset 0x1de3 (by decide))
  case av =>
    intro s h
    apply Effect.avoids_codeRange
    x86_norm [stackPtr]
    exact h.codeApart 192 (by simp) 0x1dd7 48 (by decide)
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101de3 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d32 184)) (by decide +kernel) rfl rfl 0) using (registered _ (List.getElem_mem (l := zeroRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101dd7 zeroBytes 12 12
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 184 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 184 (by simp) 0x1de3 12 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 184 (by simp) 0x1dd7 48 (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1def (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101def 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d32 176)) (by decide +kernel) rfl rfl 0) using (registered _ (List.getElem_mem (l := zeroRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101dd7 zeroBytes 24 12
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 176 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 176 (by simp) 0x1def 12 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 176 (by simp) 0x1dd7 48 (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1dfb (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101dfb 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d32 168)) (by decide +kernel) rfl rfl 0) using (registered _ (List.getElem_mem (l := zeroRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101dd7 zeroBytes 36 12
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 168 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 168 (by simp) 0x1dfb 12 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 168 (by simp) 0x1dd7 48 (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1e07 (by decide))
  trace_advance_finish [zeroEffect, stackPtr, Operand.read_reg64]

end P256.Proofs.PublicKeyWrapper.Compute.Tag.Entry
