import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Proofs.SecretKeyWrapper.Epilogue.State
import P256.Proofs.Common.Field.Operations.Run.Compose
import P256.Proofs.Common.EffectCompose.Memory
import P256.Proofs.Common.Instructions.CrossPageStore
import P256.Proofs.Common.Instructions.Bswap
import X86Proofs.Instructions.MovLoad.Triple

set_option autoImplicit false

namespace P256.Proofs.SecretKeyWrapper.Epilogue.Success

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open P256.Proofs.Common.Field (AdvanceTriple)
open P256.Proofs.Common.Instructions

structure SerializePre (s : RamState) : Prop where
  rip : s.RIP = 0x101c29
  writable : ∀ off ∈ ([8,16,24,32] : List Nat),
    CrossPageStore.Writable s ((Operand.reg 3 : Operand 64).read s + BitVec.ofNat 64 off) 8
  codeApart : ∀ off ∈ ([8,16,24,32] : List Nat), ∀ offset len : Nat,
    offset + len ≤ 118431 → RangeApart ((Operand.reg 3 : Operand 64).read s + BitVec.ofNat 64 off) 8
      (Extracted.textAddress + BitVec.ofNat 64 offset) len

def serializeBytes : List UInt8 :=
  [73, 15, 207, 73, 15, 204, 73, 15, 205, 72, 15, 205, 72, 137, 107, 8, 76, 137, 107, 16, 76, 137, 99, 24, 76, 137, 123, 32]

def serializeEffect (s : RamState) : Effect :=
  { rip := 0x101c45
    writes := [⟨(.reg 15 : Operand 64), bswap64 ((Operand.reg 15 : Operand 64).read s)⟩,
      ⟨(.reg 12 : Operand 64), bswap64 ((Operand.reg 12 : Operand 64).read s)⟩,
      ⟨(.reg 13 : Operand 64), bswap64 ((Operand.reg 13 : Operand 64).read s)⟩,
      ⟨(.reg 5 : Operand 64), bswap64 ((Operand.reg 5 : Operand 64).read s)⟩,
      ⟨(.mem ((Operand.reg 3 : Operand 64).read s + 8#64) : Operand 64), bswap64 ((Operand.reg 5 : Operand 64).read s)⟩,
      ⟨(.mem ((Operand.reg 3 : Operand 64).read s + 16#64) : Operand 64), bswap64 ((Operand.reg 13 : Operand 64).read s)⟩,
      ⟨(.mem ((Operand.reg 3 : Operand 64).read s + 24#64) : Operand 64), bswap64 ((Operand.reg 12 : Operand 64).read s)⟩,
      ⟨(.mem ((Operand.reg 3 : Operand 64).read s + 32#64) : Operand 64), bswap64 ((Operand.reg 15 : Operand 64).read s)⟩] }

def serializeRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x101c29 (bswap_r64_effect_step 0x101c29 15),
   _root_.Crypto.BlockRow.ofStep 0x101c2c (bswap_r64_effect_step 0x101c2c 12),
   _root_.Crypto.BlockRow.ofStep 0x101c2f (bswap_r64_effect_step 0x101c2f 13),
   _root_.Crypto.BlockRow.ofStep 0x101c32 (bswap_r64_effect_step 0x101c32 5),
   _root_.Crypto.BlockRow.ofStep 0x101c35 (CrossPageStore.mov_m64_r64_effect_step_any 0x101c35 0x48 (by simp [RexWPrefix]) 5
    (.base 3 (.d8 8)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101c39 (CrossPageStore.mov_m64_r64_effect_step_any 0x101c39 0x4c (by simp [RexWPrefix]) 13
    (.base 3 (.d8 16)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101c3d (CrossPageStore.mov_m64_r64_effect_step_any 0x101c3d 0x4c (by simp [RexWPrefix]) 12
    (.base 3 (.d8 24)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101c41 (CrossPageStore.mov_m64_r64_effect_step_any 0x101c41 0x4c (by simp [RexWPrefix]) 15
    (.base 3 (.d8 32)) (by decide +kernel) rfl rfl)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem serialize_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode serializeRows) :
    _root_.Crypto.TracedBlock decode boundary SerializePre (codeRange 0x101c29 serializeBytes) serializeEffect 8 := by
  trace_advance_begin (bswap_r64_effect_step 0x101c29 15) using (registered _ (List.getElem_mem (l := serializeRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next =>
    intro s h
    exact boundary_ne_program outside (inProgram_of_textOffset 0x1c2c (by decide))
  trace_advance_then (bswap_r64_effect_step 0x101c2c 12) using (registered _ (List.getElem_mem (l := serializeRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101c29 serializeBytes 3 3
  case mid =>
    intro s t hP hH hO
    refine ⟨?_, Effect.Avoids.of_noMem (by simp [P256.Proofs.Common.Instructions.bswapR64Effect, Effect.components, Component.Covers]) _, ?_⟩
    · exact hH.rip
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1c2f (by decide))
  trace_advance_then (bswap_r64_effect_step 0x101c2f 13) using (registered _ (List.getElem_mem (l := serializeRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101c29 serializeBytes 6 3
  case mid =>
    intro s t hP hH hO
    refine ⟨?_, Effect.Avoids.of_noMem (by simp [P256.Proofs.Common.Instructions.bswapR64Effect, Effect.components, Component.Covers]) _, ?_⟩
    · exact hH.rip
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1c32 (by decide))
  trace_advance_then (bswap_r64_effect_step 0x101c32 5) using (registered _ (List.getElem_mem (l := serializeRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101c29 serializeBytes 9 3
  case mid =>
    intro s t hP hH hO
    refine ⟨?_, Effect.Avoids.of_noMem (by simp [P256.Proofs.Common.Instructions.bswapR64Effect, Effect.components, Component.Covers]) _, ?_⟩
    · exact hH.rip
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1c35 (by decide))
  trace_advance_then (CrossPageStore.mov_m64_r64_effect_step_any 0x101c35 0x48 (by simp [RexWPrefix]) 5
    (.base 3 (.d8 8)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := serializeRows) (n := 4) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101c29 serializeBytes 12 4
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 8 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 8 (by simp) 0x1c35 4 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 8 (by simp) 0x1c29 28 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1c39 (by decide))
  trace_advance_then (CrossPageStore.mov_m64_r64_effect_step_any 0x101c39 0x4c (by simp [RexWPrefix]) 13
    (.base 3 (.d8 16)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := serializeRows) (n := 5) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101c29 serializeBytes 16 4
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 16 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 16 (by simp) 0x1c39 4 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 16 (by simp) 0x1c29 28 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1c3d (by decide))
  trace_advance_then (CrossPageStore.mov_m64_r64_effect_step_any 0x101c3d 0x4c (by simp [RexWPrefix]) 12
    (.base 3 (.d8 24)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := serializeRows) (n := 6) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101c29 serializeBytes 20 4
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 24 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 24 (by simp) 0x1c3d 4 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 24 (by simp) 0x1c29 28 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1c41 (by decide))
  trace_advance_then (CrossPageStore.mov_m64_r64_effect_step_any 0x101c41 0x4c (by simp [RexWPrefix]) 15
    (.base 3 (.d8 32)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := serializeRows) (n := 7) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101c29 serializeBytes 24 4
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 32 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 32 (by simp) 0x1c41 4 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 32 (by simp) 0x1c29 28 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1c45 (by decide))
  trace_advance_finish [serializeEffect, stackPtr, Operand.read_reg64, State.regValue]

end P256.Proofs.SecretKeyWrapper.Epilogue.Success
