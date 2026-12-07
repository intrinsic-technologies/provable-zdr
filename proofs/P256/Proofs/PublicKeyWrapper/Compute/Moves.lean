import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Proofs.PublicKeyWrapper.State
import P256.Proofs.Common.Field.Operations.Run.Compose
import P256.Proofs.Common.EffectCompose.Memory
import P256.Proofs.Common.Instructions.CrossPageStore
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Lea.Triple

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Compute

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program
open P256.Proofs.Common.Field (AdvanceTriple)
open P256.Proofs.Common.Instructions

structure MovesPre (s : RamState) : Prop where
  rip : s.RIP = 0x101f60
  readable : ∀ off ∈ ([72,80,88,96] : List Nat),
    MemReadable s (stackPtr s + BitVec.ofNat 64 off) 8
  writable : ∀ off ∈ ([0,8,16,24,104,112,120,128] : List Nat),
    CrossPageStore.Writable s (stackPtr s + BitVec.ofNat 64 off) 8
  codeApart : ∀ off ∈ ([0,8,16,24,104,112,120,128] : List Nat), ∀ offset len : Nat,
    offset+len ≤ 118431 → RangeApart (stackPtr s + BitVec.ofNat 64 off) 8
      (Extracted.textAddress + BitVec.ofNat 64 offset) len

def movesBytes : List UInt8 :=
  [0x48,0x8b,0x44,0x24,0x60,0x48,0x89,0x84,0x24,0x80,0x0,0x0,0x0,0x48,0x8b,0x4c,0x24,0x58,0x48,0x89,0x4c,0x24,0x78,0x48,0x8b,0x54,0x24,0x48,0x48,0x8b,0x74,0x24,0x50,0x48,0x89,0x74,0x24,0x70,0x48,0x89,0x54,0x24,0x68,0x48,0x89,0x44,0x24,0x18,0x48,0x89,0x4c,0x24,0x10,0x48,0x89,0x74,0x24,0x8,0x48,0x89,0x14,0x24,0x4c,0x8d,0xbc,0x24,0xe0,0x0,0x0,0x0,0x48,0x89,0xe6,0x4c,0x89,0xff]

def movesEffect (s : RamState) : Effect :=
  { rip := 0x101fac
    writes := [
      ⟨(.reg 0 : Operand 64),memLoad s.external (stackPtr s+96) 64⟩,
      ⟨(.reg 1 : Operand 64),memLoad s.external (stackPtr s+88) 64⟩,
      ⟨(.reg 2 : Operand 64),memLoad s.external (stackPtr s+72) 64⟩,
      ⟨(.reg 6 : Operand 64),stackPtr s+0⟩,
      ⟨(.reg 15 : Operand 64),stackPtr s+224⟩,
      ⟨(.reg 7 : Operand 64),stackPtr s+224⟩,
      ⟨(.mem (stackPtr s+128) : Operand 64),memLoad s.external (stackPtr s+96) 64⟩,
      ⟨(.mem (stackPtr s+120) : Operand 64),memLoad s.external (stackPtr s+88) 64⟩,
      ⟨(.mem (stackPtr s+112) : Operand 64),memLoad s.external (stackPtr s+80) 64⟩,
      ⟨(.mem (stackPtr s+104) : Operand 64),memLoad s.external (stackPtr s+72) 64⟩,
      ⟨(.mem (stackPtr s+24) : Operand 64),memLoad s.external (stackPtr s+96) 64⟩,
      ⟨(.mem (stackPtr s+16) : Operand 64),memLoad s.external (stackPtr s+88) 64⟩,
      ⟨(.mem (stackPtr s+8) : Operand 64),memLoad s.external (stackPtr s+80) 64⟩,
      ⟨(.mem (stackPtr s+0) : Operand 64),memLoad s.external (stackPtr s+72) 64⟩] }

def pointMoveRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x101f60 (mov_r64_m64_effect_step 0x101f60 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 96)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101f65 (CrossPageStore.mov_m64_r64_effect_step_any 0x101f65 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d32 128)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101f6d (mov_r64_m64_effect_step 0x101f6d 0x48 (by simp [RexWPrefix]) 1
    (.sib 4 none 0 (.d8 88)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101f72 (CrossPageStore.mov_m64_r64_effect_step_any 0x101f72 0x48 (by simp [RexWPrefix]) 1
    (.sib 4 none 0 (.d8 120)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101f77 (mov_r64_m64_effect_step 0x101f77 0x48 (by simp [RexWPrefix]) 2
    (.sib 4 none 0 (.d8 72)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101f7c (mov_r64_m64_effect_step 0x101f7c 0x48 (by simp [RexWPrefix]) 6
    (.sib 4 none 0 (.d8 80)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101f81 (CrossPageStore.mov_m64_r64_effect_step_any 0x101f81 0x48 (by simp [RexWPrefix]) 6
    (.sib 4 none 0 (.d8 112)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101f86 (CrossPageStore.mov_m64_r64_effect_step_any 0x101f86 0x48 (by simp [RexWPrefix]) 2
    (.sib 4 none 0 (.d8 104)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101f8b (CrossPageStore.mov_m64_r64_effect_step_any 0x101f8b 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 24)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101f90 (CrossPageStore.mov_m64_r64_effect_step_any 0x101f90 0x48 (by simp [RexWPrefix]) 1
    (.sib 4 none 0 (.d8 16)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101f95 (CrossPageStore.mov_m64_r64_effect_step_any 0x101f95 0x48 (by simp [RexWPrefix]) 6
    (.sib 4 none 0 (.d8 8)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101f9a (CrossPageStore.mov_m64_r64_effect_step_any 0x101f9a 0x48 (by simp [RexWPrefix]) 2
    (.sib 4 none 0 .none) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101f9e (lea_r64_effect_step 0x101f9e 0x4c (by simp [RexWPrefix]) 15
    (.sib 4 none 0 (.d32 224)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101fa6 (mov_r64_r64_effect_step 0x101fa6 0x48 0xe6 (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x101fa9 (mov_r64_r64_effect_step 0x101fa9 0x4c 0xff (by simp [RexWPrefix]) rfl)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem moves_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode pointMoveRows) :
    _root_.Crypto.TracedBlock decode boundary MovesPre (codeRange 0x101f60 movesBytes) movesEffect 15 := by
  trace_advance_begin (mov_r64_m64_effect_step 0x101f60 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 96)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := pointMoveRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre =>
    intro s h
    exact ⟨h.rip,h.readable 96 (by simp)⟩
  case next =>
    intro s h
    exact boundary_ne_program outside (inProgram_of_textOffset 0x1f65 (by decide))
  trace_advance_then (CrossPageStore.mov_m64_r64_effect_step_any 0x101f65 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d32 128)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := pointMoveRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101f60 movesBytes 5 8
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_,?_,?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 128 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 128 (by simp) 0x1f65 8 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 128 (by simp) 0x1f60 76 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1f6d (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x101f6d 0x48 (by simp [RexWPrefix]) 1
    (.sib 4 none 0 (.d8 88)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := pointMoveRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101f60 movesBytes 13 5
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_,
      Effect.Avoids.of_noMem (by simp [Component.Covers]) _,?_⟩
    · x86_norm [stackPtr]
      exact hP.readable 88 (by simp)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1f72 (by decide))
  trace_advance_then (CrossPageStore.mov_m64_r64_effect_step_any 0x101f72 0x48 (by simp [RexWPrefix]) 1
    (.sib 4 none 0 (.d8 120)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := pointMoveRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101f60 movesBytes 18 5
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_,?_,?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 120 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 120 (by simp) 0x1f72 5 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 120 (by simp) 0x1f60 76 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1f77 (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x101f77 0x48 (by simp [RexWPrefix]) 2
    (.sib 4 none 0 (.d8 72)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := pointMoveRows) (n := 4) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101f60 movesBytes 23 5
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_,
      Effect.Avoids.of_noMem (by simp [Component.Covers]) _,?_⟩
    · x86_norm [stackPtr]
      exact hP.readable 72 (by simp)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1f7c (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x101f7c 0x48 (by simp [RexWPrefix]) 6
    (.sib 4 none 0 (.d8 80)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := pointMoveRows) (n := 5) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101f60 movesBytes 28 5
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_,
      Effect.Avoids.of_noMem (by simp [Component.Covers]) _,?_⟩
    · x86_norm [stackPtr]
      exact hP.readable 80 (by simp)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1f81 (by decide))
  trace_advance_then (CrossPageStore.mov_m64_r64_effect_step_any 0x101f81 0x48 (by simp [RexWPrefix]) 6
    (.sib 4 none 0 (.d8 112)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := pointMoveRows) (n := 6) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101f60 movesBytes 33 5
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_,?_,?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 112 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 112 (by simp) 0x1f81 5 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 112 (by simp) 0x1f60 76 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1f86 (by decide))
  trace_advance_then (CrossPageStore.mov_m64_r64_effect_step_any 0x101f86 0x48 (by simp [RexWPrefix]) 2
    (.sib 4 none 0 (.d8 104)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := pointMoveRows) (n := 7) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101f60 movesBytes 38 5
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_,?_,?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 104 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 104 (by simp) 0x1f86 5 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 104 (by simp) 0x1f60 76 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1f8b (by decide))
  trace_advance_then (CrossPageStore.mov_m64_r64_effect_step_any 0x101f8b 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 24)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := pointMoveRows) (n := 8) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101f60 movesBytes 43 5
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_,?_,?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 24 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 24 (by simp) 0x1f8b 5 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 24 (by simp) 0x1f60 76 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1f90 (by decide))
  trace_advance_then (CrossPageStore.mov_m64_r64_effect_step_any 0x101f90 0x48 (by simp [RexWPrefix]) 1
    (.sib 4 none 0 (.d8 16)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := pointMoveRows) (n := 9) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101f60 movesBytes 48 5
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_,?_,?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 16 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 16 (by simp) 0x1f90 5 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 16 (by simp) 0x1f60 76 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1f95 (by decide))
  trace_advance_then (CrossPageStore.mov_m64_r64_effect_step_any 0x101f95 0x48 (by simp [RexWPrefix]) 6
    (.sib 4 none 0 (.d8 8)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := pointMoveRows) (n := 10) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101f60 movesBytes 53 5
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_,?_,?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 8 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 8 (by simp) 0x1f95 5 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 8 (by simp) 0x1f60 76 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1f9a (by decide))
  trace_advance_then (CrossPageStore.mov_m64_r64_effect_step_any 0x101f9a 0x48 (by simp [RexWPrefix]) 2
    (.sib 4 none 0 .none) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := pointMoveRows) (n := 11) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101f60 movesBytes 58 4
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_,?_,?_⟩
    · x86_norm [stackPtr]
      exact hP.writable 0 (by simp)
    · x86_norm [stackPtr]
      exact hP.codeApart 0 (by simp) 0x1f9a 4 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      exact hP.codeApart 0 (by simp) 0x1f60 76 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1f9e (by decide))
  trace_advance_then (lea_r64_effect_step 0x101f9e 0x4c (by simp [RexWPrefix]) 15
    (.sib 4 none 0 (.d32 224)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := pointMoveRows) (n := 12) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101f60 movesBytes 62 8
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm),Effect.Avoids.of_noMem (by simp [Component.Covers]) _,?_⟩
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1fa6 (by decide))
  trace_advance_then (mov_r64_r64_effect_step 0x101fa6 0x48 0xe6 (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := pointMoveRows) (n := 13) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101f60 movesBytes 70 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm),Effect.Avoids.of_noMem (by simp [Component.Covers]) _,?_⟩
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1fa9 (by decide))
  trace_advance_then (mov_r64_r64_effect_step 0x101fa9 0x4c 0xff (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := pointMoveRows) (n := 14) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101f60 movesBytes 73 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm),Effect.Avoids.of_noMem (by simp [Component.Covers]) _,?_⟩
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1fac (by decide))
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ hH
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [movesEffect,stackPtr,Operand.read_reg64,State.regValue,gprNumber,rexR,rexB,modrmReg,modrmRm]
    all_goals try simp only [BitVec.add_zero]
    all_goals simp [gprIndex]
  · x86_norm [movesEffect,stackPtr,Operand.read_reg64,State.regValue,gprNumber,rexR,rexB,modrmReg,modrmRm]
    all_goals try simp only [BitVec.add_zero]
    all_goals simp [gprIndex]
  · intro i; cases i <;> x86_norm [movesEffect,stackPtr,Operand.read_reg64,State.regValue,gprNumber,rexR,rexB,modrmReg,modrmRm]
    all_goals try simp only [BitVec.add_zero]
    all_goals simp [gprIndex]
  · x86_norm [movesEffect,stackPtr,Operand.read_reg64,State.regValue,gprNumber,rexR,rexB,modrmReg,modrmRm]
    all_goals try simp only [BitVec.add_zero]
    all_goals simp [gprIndex]

end P256.Proofs.PublicKeyWrapper.Compute
