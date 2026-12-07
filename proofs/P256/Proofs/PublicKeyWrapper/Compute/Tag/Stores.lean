import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Proofs.Common.EffectCompose.Memory
import P256.Proofs.Common.Field.Operations.Run.Compose
import P256.Proofs.SecretKeyFromBytes.Scalar.Borrow
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.RR.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Not.Generated.R.Triple
import X86Proofs.Instructions.Rol.Generated.R.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Xor.Generated.RM.Triple
import X86Proofs.Instructions.Xor.Generated.MR.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Movs.Triple
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.And.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple

set_option autoImplicit false

open P256.Proofs.Common.Field (AdvanceTriple)
open P256.Proofs.Program (boundary_ne_program inProgram_of_textOffset)

namespace P256.Proofs.PublicKeyWrapper.Compute.Tag.Prepare

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

structure StoresPre (s : RamState) : Prop where
  rip : s.RIP = 0x101f00
  writable : ∀ off ∈ ([72,80,88,96,24,16,8,0] : List (BitVec 64)),
    P256.Proofs.Common.Instructions.CrossPageStore.Writable s (stackPtr s + off) 8
  codeApart : ∀ off ∈ ([72,80,88,96,24,16,8,0] : List (BitVec 64)), ∀ offset len : Nat,
    offset + len ≤ 118431 → RangeApart (stackPtr s + off) 8
      (Extracted.textAddress + BitVec.ofNat 64 offset) len

def storesBytes : List UInt8 :=
  [0x4c,0x89,0x7c,0x24,0x48,0x4c,0x89,0x64,0x24,0x50,0x4c,0x89,0x6c,0x24,0x58,0x48,0x89,0x6c,0x24,0x60,0x48,0xc7,0x44,0x24,0x18,0x0,0x0,0x0,0x0,0x48,0xc7,0x44,0x24,0x10,0x0,0x0,0x0,0x0,0x48,0xc7,0x44,0x24,0x8,0x0,0x0,0x0,0x0,0x48,0xc7,0x4,0x24,0x0,0x0,0x0,0x0]

def storesEffect (s : RamState) : Effect :=
  { rip := 0x101f37
    writes := [ ⟨(.mem (stackPtr s + 72) : Operand 64), (Operand.reg 15 : Operand 64).read s⟩,
      ⟨(.mem (stackPtr s + 80) : Operand 64), (Operand.reg 12 : Operand 64).read s⟩,
      ⟨(.mem (stackPtr s + 88) : Operand 64), (Operand.reg 13 : Operand 64).read s⟩,
      ⟨(.mem (stackPtr s + 96) : Operand 64), (Operand.reg 5 : Operand 64).read s⟩,
      ⟨(.mem (stackPtr s + 24) : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 16) : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 8) : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 0) : Operand 64), 0⟩ ] }

def publicStoreRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x101f00 (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x101f00 0x4c
    (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d8 72)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101f05 (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x101f05 0x4c
    (by simp [RexWPrefix]) 4 (.sib 4 none 0 (.d8 80)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101f0a (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x101f0a 0x4c
    (by simp [RexWPrefix]) 5 (.sib 4 none 0 (.d8 88)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101f0f (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x101f0f 0x48
    (by simp [RexWPrefix]) 5 (.sib 4 none 0 (.d8 96)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101f14 (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101f14 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d8 24)) (by decide +kernel) rfl rfl 0),
   _root_.Crypto.BlockRow.ofStep 0x101f1d (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101f1d 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d8 16)) (by decide +kernel) rfl rfl 0),
   _root_.Crypto.BlockRow.ofStep 0x101f26 (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101f26 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d8 8)) (by decide +kernel) rfl rfl 0),
   _root_.Crypto.BlockRow.ofStep 0x101f2f (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101f2f 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 .none) (by decide +kernel) rfl rfl 0)]

set_option maxHeartbeats 800000 in
theorem stores_correct_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode publicStoreRows) :
    _root_.Crypto.TracedBlock decode boundary StoresPre (codeRange 0x101f00 storesBytes) storesEffect 8 := by
  trace_advance_begin (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x101f00 0x4c
    (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d8 72)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := publicStoreRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre =>
    intro s h
    exact ⟨h.rip, h.writable 72 (by simp), h.codeApart 72 (by simp) 0x1f00 5 (by decide)⟩
  case next =>
    intro s h
    exact boundary_ne_program hout (inProgram_of_textOffset 0x1f05 (by decide))
  case av =>
    intro s h
    apply Effect.avoids_codeRange
    x86_norm [stackPtr]
    exact h.codeApart 72 (by simp) 0x1f00 55 (by decide)
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x101f05 0x4c
    (by simp [RexWPrefix]) 4 (.sib 4 none 0 (.d8 80)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := publicStoreRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101f00 storesBytes 5 5
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 80 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 80 (by simp) 0x1f05 5 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 80 (by simp) 0x1f00 55 (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1f0a (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x101f0a 0x4c
    (by simp [RexWPrefix]) 5 (.sib 4 none 0 (.d8 88)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := publicStoreRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101f00 storesBytes 10 5
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 88 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 88 (by simp) 0x1f0a 5 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 88 (by simp) 0x1f00 55 (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1f0f (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x101f0f 0x48
    (by simp [RexWPrefix]) 5 (.sib 4 none 0 (.d8 96)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := publicStoreRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101f00 storesBytes 15 5
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 96 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 96 (by simp) 0x1f0f 5 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 96 (by simp) 0x1f00 55 (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1f14 (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101f14 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d8 24)) (by decide +kernel) rfl rfl 0) using (registered _ (List.getElem_mem (l := publicStoreRows) (n := 4) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101f00 storesBytes 20 9
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 24 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 24 (by simp) 0x1f14 9 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 24 (by simp) 0x1f00 55 (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1f1d (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101f1d 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d8 16)) (by decide +kernel) rfl rfl 0) using (registered _ (List.getElem_mem (l := publicStoreRows) (n := 5) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101f00 storesBytes 29 9
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 16 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 16 (by simp) 0x1f1d 9 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 16 (by simp) 0x1f00 55 (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1f26 (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101f26 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d8 8)) (by decide +kernel) rfl rfl 0) using (registered _ (List.getElem_mem (l := publicStoreRows) (n := 6) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101f00 storesBytes 38 9
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 8 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 8 (by simp) 0x1f26 9 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 8 (by simp) 0x1f00 55 (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1f2f (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101f2f 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 .none) (by decide +kernel) rfl rfl 0) using (registered _ (List.getElem_mem (l := publicStoreRows) (n := 7) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101f00 storesBytes 47 8
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 0 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 0 (by simp) 0x1f2f 8 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 0 (by simp) 0x1f00 55 (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1f37 (by decide))
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ h
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [storesEffect, stackPtr, Operand.read_reg64]
  · x86_norm [storesEffect, stackPtr, Operand.read_reg64]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro i
    cases i <;> x86_norm [storesEffect, stackPtr, Operand.read_reg64]
  · x86_norm [storesEffect, stackPtr, Operand.read_reg64]

end P256.Proofs.PublicKeyWrapper.Compute.Tag.Prepare
