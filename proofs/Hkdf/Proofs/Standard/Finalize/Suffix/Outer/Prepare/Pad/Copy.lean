import Hkdf.Proofs.Common.Field.Operations.Run.Trace
import Hkdf.Proofs.Common.Machine.Code
import Hkdf.Proofs.Common.EffectCompose.Memory
import Hkdf.Proofs.Common.EffectCompose.Advance
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Lea.Triple

set_option autoImplicit false

namespace Hkdf.Proofs.Standard.Finalize.Suffix.Outer.Prepare.Pad.Copy

open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Spec.Program Hkdf.Proofs.Common.Machine
open Hkdf.Proofs.Common.Field (AdvanceTriple)
open Hkdf.Proofs.Common.Instructions.CrossPageStore (Writable)

structure Pre (s : RamState) : Prop where
  rip : s.RIP = 0x2000dfc6
  readable : ∀ i ∈ ([72,80,88,96,104,112,120] : List Nat),
    MemReadable s (rspOf s + BitVec.ofNat 64 i) 8
  writable : ∀ i ∈ ([8,16,24,32,40,48,56,64] : List Nat),
    Writable s (rspOf s + BitVec.ofNat 64 i) 8
  codeApart : ∀ i ∈ ([8,16,24,32,40,48,56,64] : List Nat),
    ∀ offset len : Nat, offset + len ≤ 85 →
      RangeApart (rspOf s + BitVec.ofNat 64 i) 8
        (0x2000dfc6 + BitVec.ofNat 64 offset) len

def bytes : List UInt8 :=
  [0x48, 0x89, 0x44, 0x24, 0x40, 0x48, 0x8b, 0x44, 0x24, 0x78, 0x48, 0x89, 0x44, 0x24, 0x38, 0x48, 0x8b, 0x44, 0x24, 0x70, 0x48, 0x89, 0x44, 0x24, 0x30, 0x48, 0x8b, 0x44, 0x24, 0x68, 0x48, 0x89, 0x44, 0x24, 0x28, 0x48, 0x8b, 0x44, 0x24, 0x60, 0x48, 0x89, 0x44, 0x24, 0x20, 0x48, 0x8b, 0x44, 0x24, 0x58, 0x48, 0x89, 0x44, 0x24, 0x18, 0x48, 0x8b, 0x44, 0x24, 0x50, 0x48, 0x89, 0x44, 0x24, 0x10, 0x48, 0x8b, 0x44, 0x24, 0x48, 0x48, 0x89, 0x44, 0x24, 0x08, 0x48, 0x8d, 0x74, 0x24, 0x08, 0xba, 0x01, 0x00, 0x00, 0x00]

def effect (s : RamState) : Effect :=
  { rip := 0x2000e01b
    writes := [⟨(.reg 0 : Operand 64), memLoad s.external (rspOf s + 72) 64⟩,
      ⟨(.reg 6 : Operand 64), rspOf s + 8⟩,
      ⟨(.reg 2 : Operand 64), 1⟩,
      ⟨(.mem (rspOf s + 64) : Operand 64), (.reg 0 : Operand 64).read s⟩] ++
      ([56,48,40,32,24,16,8] : List Nat).map fun i =>
        ⟨(.mem (rspOf s + BitVec.ofNat 64 i) : Operand 64),
          memLoad s.external (rspOf s + BitVec.ofNat 64 (i+64)) 64⟩ }

def runRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x2000dfc6 (Hkdf.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any
    0x2000dfc6 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 64))
    (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000dfcb (mov_r64_m64_effect_step
    0x2000dfcb 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 120))
    (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000dfd0 (Hkdf.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any
    0x2000dfd0 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 56))
    (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000dfd5 (mov_r64_m64_effect_step
    0x2000dfd5 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 112))
    (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000dfda (Hkdf.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any
    0x2000dfda 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 48))
    (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000dfdf (mov_r64_m64_effect_step
    0x2000dfdf 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 104))
    (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000dfe4 (Hkdf.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any
    0x2000dfe4 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 40))
    (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000dfe9 (mov_r64_m64_effect_step
    0x2000dfe9 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 96))
    (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000dfee (Hkdf.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any
    0x2000dfee 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 32))
    (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000dff3 (mov_r64_m64_effect_step
    0x2000dff3 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 88))
    (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000dff8 (Hkdf.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any
    0x2000dff8 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 24))
    (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000dffd (mov_r64_m64_effect_step
    0x2000dffd 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 80))
    (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000e002 (Hkdf.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any
    0x2000e002 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 16))
    (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000e007 (mov_r64_m64_effect_step
    0x2000e007 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 72))
    (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000e00c (Hkdf.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any
    0x2000e00c 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 8))
    (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000e011 (lea_r64_effect_step 0x2000e011 0x48 (by simp [RexWPrefix])
    6 (.sib 4 none 0 (.d8 8)) (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000e016 (mov_r32_imm32_effect_step 0x2000e016 0xba (by decide) 1)]

set_option maxHeartbeats 3000000 in
theorem run_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode runRows) :
    _root_.Crypto.TracedBlock decode boundary Pre (codeRange 0x2000dfc6 bytes) effect 17 := by
  trace_advance_begin (Hkdf.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any
    0x2000dfc6 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 64))
    (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre =>
    intro s h
    exact ⟨h.rip, h.writable 64 (by decide), h.codeApart 64 (by decide) 0 5 (by decide)⟩
  case av =>
    intro s h
    apply Effect.avoids_codeRange
    x86_norm
    exact h.codeApart 64 (by decide) 0 85 (by decide)
  case next => exact fun _ _ => boundary_ne_program outside (inProgram_of_textOffset 0xdfcb (by decide))
  trace_advance_then (mov_r64_m64_effect_step
    0x2000dfcb 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 120))
    (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000dfc6 bytes 5 5
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      exact hP.readable 120 (by decide)
    · apply Effect.Avoids.of_noMem
      x86_norm
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0xdfd0 (by decide))
  trace_advance_then (Hkdf.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any
    0x2000dfd0 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 56))
    (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000dfc6 bytes 10 5
  case mid =>
    intro s t hP hH hO
    refine ⟨Hkdf.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm
      exact hP.writable 56 (by decide)
    · x86_norm
      exact hP.codeApart 56 (by decide) 10 5 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      exact hP.codeApart 56 (by decide) 0 85 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0xdfd5 (by decide))
  trace_advance_then (mov_r64_m64_effect_step
    0x2000dfd5 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 112))
    (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000dfc6 bytes 15 5
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      exact hP.readable 112 (by decide)
    · apply Effect.Avoids.of_noMem
      x86_norm
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0xdfda (by decide))
  trace_advance_then (Hkdf.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any
    0x2000dfda 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 48))
    (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 4) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000dfc6 bytes 20 5
  case mid =>
    intro s t hP hH hO
    refine ⟨Hkdf.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm
      exact hP.writable 48 (by decide)
    · x86_norm
      exact hP.codeApart 48 (by decide) 20 5 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      exact hP.codeApart 48 (by decide) 0 85 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0xdfdf (by decide))
  trace_advance_then (mov_r64_m64_effect_step
    0x2000dfdf 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 104))
    (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 5) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000dfc6 bytes 25 5
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      exact hP.readable 104 (by decide)
    · apply Effect.Avoids.of_noMem
      x86_norm
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0xdfe4 (by decide))
  trace_advance_then (Hkdf.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any
    0x2000dfe4 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 40))
    (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 6) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000dfc6 bytes 30 5
  case mid =>
    intro s t hP hH hO
    refine ⟨Hkdf.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm
      exact hP.writable 40 (by decide)
    · x86_norm
      exact hP.codeApart 40 (by decide) 30 5 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      exact hP.codeApart 40 (by decide) 0 85 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0xdfe9 (by decide))
  trace_advance_then (mov_r64_m64_effect_step
    0x2000dfe9 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 96))
    (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 7) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000dfc6 bytes 35 5
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      exact hP.readable 96 (by decide)
    · apply Effect.Avoids.of_noMem
      x86_norm
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0xdfee (by decide))
  trace_advance_then (Hkdf.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any
    0x2000dfee 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 32))
    (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 8) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000dfc6 bytes 40 5
  case mid =>
    intro s t hP hH hO
    refine ⟨Hkdf.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm
      exact hP.writable 32 (by decide)
    · x86_norm
      exact hP.codeApart 32 (by decide) 40 5 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      exact hP.codeApart 32 (by decide) 0 85 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0xdff3 (by decide))
  trace_advance_then (mov_r64_m64_effect_step
    0x2000dff3 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 88))
    (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 9) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000dfc6 bytes 45 5
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      exact hP.readable 88 (by decide)
    · apply Effect.Avoids.of_noMem
      x86_norm
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0xdff8 (by decide))
  trace_advance_then (Hkdf.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any
    0x2000dff8 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 24))
    (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 10) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000dfc6 bytes 50 5
  case mid =>
    intro s t hP hH hO
    refine ⟨Hkdf.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm
      exact hP.writable 24 (by decide)
    · x86_norm
      exact hP.codeApart 24 (by decide) 50 5 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      exact hP.codeApart 24 (by decide) 0 85 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0xdffd (by decide))
  trace_advance_then (mov_r64_m64_effect_step
    0x2000dffd 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 80))
    (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 11) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000dfc6 bytes 55 5
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      exact hP.readable 80 (by decide)
    · apply Effect.Avoids.of_noMem
      x86_norm
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0xe002 (by decide))
  trace_advance_then (Hkdf.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any
    0x2000e002 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 16))
    (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 12) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000dfc6 bytes 60 5
  case mid =>
    intro s t hP hH hO
    refine ⟨Hkdf.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm
      exact hP.writable 16 (by decide)
    · x86_norm
      exact hP.codeApart 16 (by decide) 60 5 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      exact hP.codeApart 16 (by decide) 0 85 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0xe007 (by decide))
  trace_advance_then (mov_r64_m64_effect_step
    0x2000e007 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 72))
    (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 13) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000dfc6 bytes 65 5
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm
      exact hP.readable 72 (by decide)
    · apply Effect.Avoids.of_noMem
      x86_norm
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0xe00c (by decide))
  trace_advance_then (Hkdf.Proofs.Common.Instructions.CrossPageStore.mov_m64_r64_effect_step_any
    0x2000e00c 0x48 (by simp [RexWPrefix]) 0 (.sib 4 none 0 (.d8 8))
    (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 14) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000dfc6 bytes 70 5
  case mid =>
    intro s t hP hH hO
    refine ⟨Hkdf.Proofs.Common.Instructions.CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm
      exact hP.writable 8 (by decide)
    · x86_norm
      exact hP.codeApart 8 (by decide) 70 5 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm
      exact hP.codeApart 8 (by decide) 0 85 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0xe011 (by decide))
  trace_advance_then (lea_r64_effect_step 0x2000e011 0x48 (by simp [RexWPrefix])
    6 (.sib 4 none 0 (.d8 8)) (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 15) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000dfc6 bytes 75 5
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem ?_ _, ?_⟩
    · simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0xe016 (by decide))
  trace_advance_then (mov_r32_imm32_effect_step 0x2000e016 0xba (by decide) 1) using (registered _ (List.getElem_mem (l := runRows) (n := 16) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000dfc6 bytes 80 5
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), Effect.Avoids.of_noMem ?_ _, ?_⟩
    · simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0xe01b (by decide))
  trace_advance_finish [effect, List.map_cons, List.map_nil]

end Hkdf.Proofs.Standard.Finalize.Suffix.Outer.Prepare.Pad.Copy
