import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Spec
import P256.Proofs.Program.Arena
import P256.Proofs.Common.Field.Operations.Run.Compose
import P256.Proofs.Common.EffectCompose.Advance
import P256.Proofs.Common.EffectCompose.Memory
import P256.Proofs.Common.Instructions.CrossPageStore.Immediate
import X86Proofs.Instructions.MovLoad.Triple

set_option autoImplicit false

namespace P256.Proofs.Sec1.Wrapper

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open P256.Proofs.Common.Field (AdvanceTriple)
open P256.Proofs.Common.Instructions.CrossPageStore (Writable)

attribute [local x86_compose] memLoad_after memLoad_memStore_constants

structure ArenaPre (s : RamState) : Prop where
  rip : s.RIP = 0x1017dc
  heapLength : MemReadable s (stackPtr s + 240) 8
  writable : ∀ off ∈ ([0,8,16,24,32] : List Nat),
    Writable s (0x300000 + BitVec.ofNat 64 off) 8

def arenaBytes : List UInt8 :=
  [0x48,0x8b,0x84,0x24,0xf0,0x0,0x0,0x0,0x4c,0x89,0xd,0x15,0xe8,0x1f,0x0,0x48,0x89,0x5,0x16,0xe8,0x1f,0x0,0x48,0xc7,0x5,0x13,0xe8,0x1f,0x0,0x0,0x0,0x0,0x0,0x48,0xc7,0x5,0x10,0xe8,0x1f,0x0,0x1,0x0,0x0,0x0,0x48,0xc7,0x5,0xd,0xe8,0x1f,0x0,0x0,0x0,0x0,0x0]

def arenaEffect (s : RamState) : Effect :=
  { rip := 0x101813
    writes := [⟨(.reg 0 : Operand 64), (Operand.mem (stackPtr s + 240) : Operand 64).read s⟩,
      ⟨(.mem 0x300000 : Operand 64), s.regValue .r9⟩,
      ⟨(.mem 0x300008 : Operand 64), (Operand.mem (stackPtr s + 240) : Operand 64).read s⟩,
      ⟨(.mem 0x300010 : Operand 64), 0⟩,
      ⟨(.mem 0x300018 : Operand 64), 1⟩,
      ⟨(.mem 0x300020 : Operand 64), 0⟩] }

def arenaRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x1017dc (mov_r64_m64_effect_step 0x1017dc 0x48 (by simp [RexWPrefix])
    0 (.sib 4 none 0 (.d32 240)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x1017e4 (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x1017e4 0x4c (by simp [RexWPrefix]) 1
    (.rip 0x1fe815) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x1017eb (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x1017eb 0x48 (by simp [RexWPrefix]) 0
    (.rip 0x1fe816) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x1017f2 (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x1017f2 0x48 (by simp [RexWPrefix])
    (.rip 0x1fe813) (by decide +kernel) rfl rfl 0),
   _root_.Crypto.BlockRow.ofStep 0x1017fd (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x1017fd 0x48 (by simp [RexWPrefix])
    (.rip 0x1fe810) (by decide +kernel) rfl rfl 1),
   _root_.Crypto.BlockRow.ofStep 0x101808 (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101808 0x48 (by simp [RexWPrefix])
    (.rip 0x1fe80d) (by decide +kernel) rfl rfl 0)]

theorem arena_correct_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode arenaRows) :
    _root_.Crypto.TracedBlock decode boundary ArenaPre (codeRange 0x1017dc arenaBytes) arenaEffect 6 := by
  trace_advance_begin (mov_r64_m64_effect_step 0x1017dc 0x48 (by simp [RexWPrefix])
    0 (.sib 4 none 0 (.d32 240)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := arenaRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre =>
    intro s h
    exact ⟨h.rip, h.heapLength⟩
  case next =>
    intro s h
    exact boundary_ne_program hout (inProgram_of_textOffset 0x17e4 (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x1017e4 0x4c (by simp [RexWPrefix]) 1
    (.rip 0x1fe815) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := arenaRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x1017dc arenaBytes 8 7
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true)
      (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm
      exact hP.writable 0 (by simp)
    · x86_norm
      exact static_code_apart 0 0x17e4 7 (by decide) (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      exact static_code_apart 0 0x17dc 55 (by decide) (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x17eb (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any 0x1017eb 0x48 (by simp [RexWPrefix]) 0
    (.rip 0x1fe816) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := arenaRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x1017dc arenaBytes 15 7
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true)
      (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm
      exact hP.writable 8 (by simp)
    · x86_norm
      exact static_code_apart 8 0x17eb 7 (by decide) (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      exact static_code_apart 8 0x17dc 55 (by decide) (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x17f2 (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x1017f2 0x48 (by simp [RexWPrefix])
    (.rip 0x1fe813) (by decide +kernel) rfl rfl 0) using (registered _ (List.getElem_mem (l := arenaRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x1017dc arenaBytes 22 11
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true)
      (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm
      exact hP.writable 16 (by simp)
    · x86_norm
      exact static_code_apart 16 0x17f2 11 (by decide) (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      exact static_code_apart 16 0x17dc 55 (by decide) (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x17fd (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x1017fd 0x48 (by simp [RexWPrefix])
    (.rip 0x1fe810) (by decide +kernel) rfl rfl 1) using (registered _ (List.getElem_mem (l := arenaRows) (n := 4) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x1017dc arenaBytes 33 11
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true)
      (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm
      exact hP.writable 24 (by simp)
    · x86_norm
      exact static_code_apart 24 0x17fd 11 (by decide) (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      exact static_code_apart 24 0x17dc 55 (by decide) (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1808 (by decide))
  trace_advance_then (P256.Proofs.Common.Instructions.CrossPageStore.mov_m64_imm32_effect_step_any 0x101808 0x48 (by simp [RexWPrefix])
    (.rip 0x1fe80d) (by decide +kernel) rfl rfl 0) using (registered _ (List.getElem_mem (l := arenaRows) (n := 5) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x1017dc arenaBytes 44 11
  case mid =>
    intro s t hP hH hO
    refine ⟨P256.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true)
      (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm
      exact hP.writable 32 (by simp)
    · x86_norm
      exact static_code_apart 32 0x1808 11 (by decide) (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      exact static_code_apart 32 0x17dc 55 (by decide) (by decide)
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1813 (by decide))
  trace_advance_finish [arenaEffect, stackPtr, Operand.read_reg64, State.regValue, gprNumber, rexR, rexB, UInt8.toBitVec_ofNat,
    BitVec.reduceExtractLsb', BitVec.reduceToNat]

end P256.Proofs.Sec1.Wrapper
