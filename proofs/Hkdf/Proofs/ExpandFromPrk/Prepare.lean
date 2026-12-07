import Hkdf.Proofs.Common.Field.Operations.Run.Trace
import Hkdf.Proofs.Common.Field.Operations.Run.Compose
import Hkdf.Proofs.Common.Machine.Code
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Lea.Triple

set_option autoImplicit false

namespace Hkdf.Proofs.ExpandFromPrk

open Hkdf.Spec.Program Hkdf.Proofs.Common.Machine Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common.Field (AdvanceTriple)

def prepareBytes : List UInt8 := [0x49,0x89,0xcf, 0x48,0x89,0xfe,
  0x4c,0x89,0x44,0x24,0x58, 0x4c,0x89,0x4c,0x24,0x60, 0x48,0x8d,0xbc,0x24,0xb8,0,0,0]

structure PreparePre (s : RamState) : Prop where
  rip : s.RIP = 0x20001246
  writable : ∀ i ∈ ([88,96] : List Nat), MemWritable s (rspOf s + BitVec.ofNat 64 i) 8
  apart : ∀ i ∈ ([88,96] : List Nat), RangeApart (rspOf s + BitVec.ofNat 64 i) 8 0x20001246 24

def prepareEffect (s : RamState) : Effect where
  rip := 0x2000125e
  writes := [
    ⟨(.reg 15 : Operand 64), s.regValue .rcx⟩,
    ⟨(.reg 6 : Operand 64), s.regValue .rdi⟩,
    ⟨(.mem (rspOf s + 88) : Operand 64), s.regValue .r8⟩,
    ⟨(.mem (rspOf s + 96) : Operand 64), s.regValue .r9⟩,
    ⟨(.reg 7 : Operand 64), rspOf s + 184⟩]

local macro "prepare_next " outside:term "," offset:term : tactic =>
  `(tactic| exact boundary_ne_program $outside (inProgram_of_textOffset $offset (by decide)))

local macro "prepare_store " slot:term "," offset:term "," next:term "," outside:term : tactic => `(tactic| (
  intro s t hp hh ho
  refine ⟨StorePre.of_holds hh (ho true) (by x86_norm) (by x86_addr_obs) ?_ ?_, ?_, ?_⟩
  · x86_norm
    exact hp.writable $slot (by simp)
  · x86_norm
    exact (hp.apart $slot (by simp)).sub $offset 5 (by decide)
  · apply Effect.Local.avoids (by x86_local) (ho true)
    apply Effect.avoids_codeRange
    x86_norm
    exact hp.apart $slot (by simp)
  · prepare_next $outside, $next))

private theorem moveArgCount [Bindings] (p : BitVec 64) :
    StepEffect (σ := Ram) (fun s => s.RIP = p) (codeRange p [0x49,0x89,0xcf]) (movR64R64Effect p 15 1) :=
  mov_r64_r64_effect_step p 0x49 0xcf (by simp [RexWPrefix]) rfl

def prepareKeyCallRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x20001246 (moveArgCount 0x20001246),
   _root_.Crypto.BlockRow.ofStep 0x20001249 (mov_r64_r64_effect_step 0x20001249 0x48 0xfe (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000124c (mov_m64_r64_effect_step 0x2000124c 0x4c (by simp [RexWPrefix]) 8
    (.sib 4 none 0 (.d8 88)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x20001251 (mov_m64_r64_effect_step 0x20001251 0x4c (by simp [RexWPrefix]) 9
    (.sib 4 none 0 (.d8 96)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x20001256 (lea_r64_effect_step 0x20001256 0x48 (by simp [RexWPrefix]) 7
    (.sib 4 none 0 (.d32 184)) (by decide +kernel) rfl rfl)]

section

theorem prepareKeyCall_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode prepareKeyCallRows) :
    _root_.Crypto.TracedBlock decode boundary PreparePre (codeRange 0x20001246 prepareBytes) prepareEffect 5 := by
  trace_advance_begin (moveArgCount 0x20001246) using (registered _ (List.getElem_mem (l := prepareKeyCallRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next => intro s hp; prepare_next outside, 0x1249
  trace_advance_then (mov_r64_r64_effect_step 0x20001249 0x48 0xfe (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := prepareKeyCallRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20001246 prepareBytes 3 3
  case mid =>
    intro s t hp hh ho
    refine ⟨hh.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _, ?_⟩
    prepare_next outside, 0x124c
  trace_advance_then (mov_m64_r64_effect_step 0x2000124c 0x4c (by simp [RexWPrefix]) 8
    (.sib 4 none 0 (.d8 88)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := prepareKeyCallRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20001246 prepareBytes 6 5
  case mid => prepare_store 88, 6, 0x1251, outside
  trace_advance_then (mov_m64_r64_effect_step 0x20001251 0x4c (by simp [RexWPrefix]) 9
    (.sib 4 none 0 (.d8 96)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := prepareKeyCallRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20001246 prepareBytes 11 5
  case mid => prepare_store 96, 11, 0x1256, outside
  trace_advance_then (lea_r64_effect_step 0x20001256 0x48 (by simp [RexWPrefix]) 7
    (.sib 4 none 0 (.d32 184)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := prepareKeyCallRows) (n := 4) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20001246 prepareBytes 16 8
  case mid =>
    intro s t hp hh ho
    refine ⟨hh.rip_of (by x86_norm), Effect.Avoids.of_noMem (by simp [Component.Covers]) _, ?_⟩
    prepare_next outside, 0x125e
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ hH
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [prepareEffect, rspOf]
    all_goals solve_by_elim (maxDepth := 20) only [And.intro, Or.inl, Or.inr, Eq.refl]
  · x86_norm [prepareEffect, rspOf]
    all_goals solve_by_elim (maxDepth := 20) only [And.intro, Or.inl, Or.inr, Eq.refl]
  · intro f; cases f <;> x86_norm [prepareEffect]
  · x86_norm [prepareEffect, rspOf]

end

end Hkdf.Proofs.ExpandFromPrk
