import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Proofs.PublicPoint.Normalize.State
import P256.Proofs.Program.Code
import P256.Proofs.Common.EffectCompose.Advance
import P256.Proofs.Common.EffectCompose.Memory
import X86Proofs.Instructions.Lea.Triple

set_option autoImplicit false
open P256.Proofs.Common.Field (AdvanceTriple)
namespace P256.Proofs.PublicPoint.Normalize.Coordinates
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program Program.ScalarFrame

def xBytes : List UInt8 := [76, 141, 188, 36, 8, 4, 0, 0, 72, 141, 180, 36, 8, 1, 0, 0, 76, 137, 255, 76, 137, 242]

def xEffect (s : RamState) : Effect :=
  { rip := 0x10e9f7
    writes := [⟨(Operand.reg 15 : Operand 64), stackPtr s + 1032⟩,
      ⟨(Operand.reg 6 : Operand 64), stackPtr s + 264⟩,
      ⟨(Operand.reg 7 : Operand 64), stackPtr s + 1032⟩,
      ⟨(Operand.reg 2 : Operand 64), s.regValue .r14⟩] }

def xArgumentRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x10e9e1 (lea_r64_effect_step 0x10e9e1 0x4c (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d32 1032)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x10e9e9 (lea_r64_effect_step 0x10e9e9 0x48 (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d32 264)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x10e9f1 (mov_r64_r64_effect_step 0x10e9f1 0x4c 0xff (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x10e9f4 (mov_r64_r64_effect_step 0x10e9f4 0x4c 0xf2 (by simp [RexWPrefix]) rfl)]

theorem x_registers_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode xArgumentRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s => s.RIP = 0x10e9e1)
      (codeRange 0x10e9e1 xBytes) xEffect 4 := by
  trace_advance_begin (lea_r64_effect_step 0x10e9e1 0x4c (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d32 1032)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := xArgumentRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next =>
    intro _ _
    exact boundary_ne_program hout (inProgram_of_textOffset 0xe9e9 (by decide))
  trace_advance_then (lea_r64_effect_step 0x10e9e9 0x48 (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d32 264)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := xArgumentRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10e9e1 xBytes 8 8
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0xe9f1 (by decide))
  trace_advance_then (mov_r64_r64_effect_step 0x10e9f1 0x4c 0xff (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := xArgumentRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10e9e1 xBytes 16 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0xe9f4 (by decide))
  trace_advance_then (mov_r64_r64_effect_step 0x10e9f4 0x4c 0xf2 (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := xArgumentRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10e9e1 xBytes 19 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0xe9f7 (by decide))
  trace_advance_finish [xEffect]

theorem x_setup_exact [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    (state : FrameState s t 65 3352 1944) (hout : ¬ InProgram boundary.rip)
    (rip : t.RIP = 0x10e9e1) :
    ∃ u, Advances boundary 4 t u ∧ FrameState s u 65 3352 1944 ∧
      (xEffect t).Holds t u ∧ u.external = t.external := by
  obtain ⟨u,run,ready,_,effect,_⟩ := x_registers_checked boundary hout _
    (_root_.Crypto.BlockRow.ignore xArgumentRows).checked t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0xe9e1 xBytes
      (by decide) (by decide +kernel)) rip
  have hm : ∀ c ∈ (xEffect t).components, ∀ a, ¬ c.Covers a := by
    simp [xEffect, Effect.components, Component.Covers]
  exact ⟨u,run,state.after_registers ready effect.agrees hm
    (by simp [xEffect, Effect.components]),effect,effect.agrees.external hm⟩

def yBytes : List UInt8 := [72, 141, 124, 36, 32, 72, 141, 180, 36, 8, 1, 0, 0, 76, 137, 242]

def yEffect (s : RamState) : Effect :=
  { rip := 0x10ea40
    writes := [⟨(Operand.reg 7 : Operand 64), stackPtr s + 32⟩,
      ⟨(Operand.reg 6 : Operand 64), stackPtr s + 264⟩,
      ⟨(Operand.reg 2 : Operand 64), s.regValue .r14⟩] }

def yArgumentRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x10ea30 (lea_r64_effect_step 0x10ea30 0x48 (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d8 32)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x10ea35 (lea_r64_effect_step 0x10ea35 0x48 (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d32 264)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x10ea3d (mov_r64_r64_effect_step 0x10ea3d 0x4c 0xf2 (by simp [RexWPrefix]) rfl)]

theorem y_registers_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode yArgumentRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s => s.RIP = 0x10ea30)
      (codeRange 0x10ea30 yBytes) yEffect 3 := by
  trace_advance_begin (lea_r64_effect_step 0x10ea30 0x48 (by simp [RexWPrefix]) 7 (.sib 4 none 0 (.d8 32)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := yArgumentRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next =>
    intro _ _
    exact boundary_ne_program hout (inProgram_of_textOffset 0xea35 (by decide))
  trace_advance_then (lea_r64_effect_step 0x10ea35 0x48 (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d32 264)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := yArgumentRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10ea30 yBytes 5 8
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0xea3d (by decide))
  trace_advance_then (mov_r64_r64_effect_step 0x10ea3d 0x4c 0xf2 (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := yArgumentRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10ea30 yBytes 13 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0xea40 (by decide))
  trace_advance_finish [yEffect]

theorem y_setup_exact [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    (state : FrameState s t 65 3352 1944) (hout : ¬ InProgram boundary.rip)
    (rip : t.RIP = 0x10ea30) :
    ∃ u, Advances boundary 3 t u ∧ FrameState s u 65 3352 1944 ∧
      (yEffect t).Holds t u ∧ u.external = t.external := by
  obtain ⟨u,run,ready,_,effect,_⟩ := y_registers_checked boundary hout _
    (_root_.Crypto.BlockRow.ignore yArgumentRows).checked t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0xea30 yBytes
      (by decide) (by decide +kernel)) rip
  have hm : ∀ c ∈ (yEffect t).components, ∀ a, ¬ c.Covers a := by
    simp [yEffect, Effect.components, Component.Covers]
  exact ⟨u,run,state.after_registers ready effect.agrees hm
    (by simp [yEffect, Effect.components]),effect,effect.agrees.external hm⟩

end P256.Proofs.PublicPoint.Normalize.Coordinates
