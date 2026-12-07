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

namespace P256.Proofs.SecretKeyFromBytes.Scalar.Finish.Prepare

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

structure StoresPre (s : RamState) : Prop where
  rip : s.RIP = 0x101ba9
  writable : ∀ off ∈ ([104,112,120,128,24,16,8,0] : List (BitVec 64)),
    P256.Proofs.Common.Instructions.CrossPageStore.Writable s (stackPtr s + off) 8
  codeApart : ∀ off ∈ ([104,112,120,128,24,16,8,0] : List (BitVec 64)), ∀ offset len : Nat,
    offset + len ≤ 118431 → RangeApart (stackPtr s + off) 8
      (Extracted.textAddress + BitVec.ofNat 64 offset) len

def storesBytes : List UInt8 :=
  [0x4c,0x89,0x7c,0x24,0x68,0x4c,0x89,0x64,0x24,0x70,0x4c,0x89,0x6c,0x24,0x78,0x48,0x89,0xac,0x24,0x80,0x0,0x0,0x0,0x48,0xc7,0x44,0x24,0x18,0x0,0x0,0x0,0x0,0x48,0xc7,0x44,0x24,0x10,0x0,0x0,0x0,0x0,0x48,0xc7,0x44,0x24,0x8,0x0,0x0,0x0,0x0,0x48,0xc7,0x4,0x24,0x0,0x0,0x0,0x0]

def storesEffect (s : RamState) : Effect :=
  { rip := 0x101be3
    writes := [ ⟨(.mem (stackPtr s + 104) : Operand 64), (Operand.reg 15 : Operand 64).read s⟩,
      ⟨(.mem (stackPtr s + 112) : Operand 64), (Operand.reg 12 : Operand 64).read s⟩,
      ⟨(.mem (stackPtr s + 120) : Operand 64), (Operand.reg 13 : Operand 64).read s⟩,
      ⟨(.mem (stackPtr s + 128) : Operand 64), (Operand.reg 5 : Operand 64).read s⟩,
      ⟨(.mem (stackPtr s + 24) : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 16) : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 8) : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 0) : Operand 64), 0⟩ ] }

def storeRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x101ba9 (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x101ba9 0x4c
    (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d8 104)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101bae (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x101bae 0x4c
    (by simp [RexWPrefix]) 4 (.sib 4 none 0 (.d8 112)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101bb3 (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x101bb3 0x4c
    (by simp [RexWPrefix]) 5 (.sib 4 none 0 (.d8 120)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101bb8 (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x101bb8 0x48
    (by simp [RexWPrefix]) 5 (.sib 4 none 0 (.d32 128)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101bc0 (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101bc0 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d8 24)) (by decide +kernel) rfl rfl 0),
   _root_.Crypto.BlockRow.ofStep 0x101bc9 (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101bc9 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d8 16)) (by decide +kernel) rfl rfl 0),
   _root_.Crypto.BlockRow.ofStep 0x101bd2 (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101bd2 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d8 8)) (by decide +kernel) rfl rfl 0),
   _root_.Crypto.BlockRow.ofStep 0x101bdb (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101bdb 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 .none) (by decide +kernel) rfl rfl 0)]

set_option maxHeartbeats 800000 in
theorem stores_correct_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode storeRows) :
    _root_.Crypto.TracedBlock decode boundary StoresPre (codeRange 0x101ba9 storesBytes) storesEffect 8 := by
  trace_advance_begin (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x101ba9 0x4c
    (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d8 104)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := storeRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre =>
    intro s h
    exact ⟨h.rip, h.writable 104 (by simp), h.codeApart 104 (by simp) 0x1ba9 5 (by decide)⟩
  case next =>
    intro s h
    exact boundary_ne_program hout (inProgram_of_textOffset 0x1bae (by decide))
  case av =>
    intro s h
    apply Effect.avoids_codeRange
    x86_norm [stackPtr]
    exact h.codeApart 104 (by simp) 0x1ba9 58 (by decide)
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x101bae 0x4c
    (by simp [RexWPrefix]) 4 (.sib 4 none 0 (.d8 112)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := storeRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101ba9 storesBytes 5 5
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 112 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 112 (by simp) 0x1bae 5 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 112 (by simp) 0x1ba9 58 (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1bb3 (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x101bb3 0x4c
    (by simp [RexWPrefix]) 5 (.sib 4 none 0 (.d8 120)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := storeRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101ba9 storesBytes 10 5
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 120 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 120 (by simp) 0x1bb3 5 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 120 (by simp) 0x1ba9 58 (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1bb8 (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x101bb8 0x48
    (by simp [RexWPrefix]) 5 (.sib 4 none 0 (.d32 128)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := storeRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101ba9 storesBytes 15 8
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 128 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 128 (by simp) 0x1bb8 8 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 128 (by simp) 0x1ba9 58 (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1bc0 (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101bc0 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d8 24)) (by decide +kernel) rfl rfl 0) using (registered _ (List.getElem_mem (l := storeRows) (n := 4) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101ba9 storesBytes 23 9
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 24 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 24 (by simp) 0x1bc0 9 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 24 (by simp) 0x1ba9 58 (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1bc9 (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101bc9 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d8 16)) (by decide +kernel) rfl rfl 0) using (registered _ (List.getElem_mem (l := storeRows) (n := 5) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101ba9 storesBytes 32 9
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 16 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 16 (by simp) 0x1bc9 9 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 16 (by simp) 0x1ba9 58 (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1bd2 (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101bd2 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 (.d8 8)) (by decide +kernel) rfl rfl 0) using (registered _ (List.getElem_mem (l := storeRows) (n := 6) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101ba9 storesBytes 41 9
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 8 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 8 (by simp) 0x1bd2 9 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 8 (by simp) 0x1ba9 58 (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1bdb (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101bdb 0x48
    (by simp [RexWPrefix]) (.sib 4 none 0 .none) (by decide +kernel) rfl rfl 0) using (registered _ (List.getElem_mem (l := storeRows) (n := 7) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101ba9 storesBytes 50 8
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 0 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 0 (by simp) 0x1bdb 8 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 0 (by simp) 0x1ba9 58 (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1be3 (by decide))
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ h
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [storesEffect, stackPtr, Operand.read_reg64]
  · x86_norm [storesEffect, stackPtr, Operand.read_reg64]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro i
    cases i <;> x86_norm [storesEffect, stackPtr, Operand.read_reg64]
  · x86_norm [storesEffect, stackPtr, Operand.read_reg64]

end P256.Proofs.SecretKeyFromBytes.Scalar.Finish.Prepare
