import Hkdf.Proofs.Common.Field.Operations.Run.Trace
import Crypto.Compat.Ram
import Hkdf.Proofs.Common.Field.Operations.Run.Compose
import Hkdf.Proofs.Common.Machine.Code
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Add.Generated.MR.Triple
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Inc.Generated.M.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple

set_option autoImplicit false

namespace Hkdf.Proofs.NewExpand.Expand.Info

open Hkdf.Spec.Program Hkdf.Proofs.Common.Machine
open Hkdf.Proofs.Common.Field (AdvanceTriple)
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

local macro "control_next " offset:num " against " outside:term : tactic => `(tactic| (
  case mid =>
    intro s t hp hh ho
    exact ⟨hh.rip_of (by x86_norm), by x86_avoid,
      boundary_ne_program $outside (inProgram_of_textOffset $offset (by decide))⟩))

private def fillBytes : List UInt8 :=
  [0x48,0x8d,0x2c,0x13, 0x4a,0x8d,0x3c,0x34, 0x48,0x81,0xc7,0x10,1,0,0, 0x48,0x89,0xde]

def fillEffect (s : RamState) : Effect :=
  let base := rspOf s + (Operand.reg 14 : Operand 64).read s
  let source := (Operand.reg 3 : Operand 64).read s
  { rip := 0x2000f75d
    writes := [⟨(.reg 5 : Operand 64), source + (Operand.reg 2 : Operand 64).read s⟩,
      ⟨(.reg 7 : Operand 64), base + 272⟩, ⟨(.reg 6 : Operand 64), source⟩]
    flags := some (.ofStatusFlags (addSpec base 272).2) }

def fillControlRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x2000f74b (lea_r64_effect_step 0x2000f74b 0x48 (by simp [RexWPrefix]) 5
    (.sib 3 (some 2) 0 .none) (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000f74f (lea_r64_effect_step 0x2000f74f 0x4a (by simp [RexWPrefix]) 7
    (.sib 4 (some 14) 0 .none) (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000f753 (add_r64_imm32_effect_step 0x2000f753 0x48 0xc7 272 (by simp [RexWPrefix]) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000f75a (mov_r64_r64_effect_step 0x2000f75a 0x48 0xde (by simp [RexWPrefix]) rfl)]

private theorem fillRun_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode fillControlRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s ↦ s.RIP = 0x2000f74b) (codeRange 0x2000f74b fillBytes) fillEffect 4 := by
  trace_advance_begin (lea_r64_effect_step 0x2000f74b 0x48 (by simp [RexWPrefix]) 5
    (.sib 3 (some 2) 0 .none) (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := fillControlRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next => exact fun _ _ ↦ boundary_ne_program outside (inProgram_of_textOffset 0xf74f (by decide))
  trace_advance_then (lea_r64_effect_step 0x2000f74f 0x4a (by simp [RexWPrefix]) 7
    (.sib 4 (some 14) 0 .none) (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := fillControlRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000f74b fillBytes 4 4
  control_next 0xf753 against outside
  trace_advance_then (add_r64_imm32_effect_step 0x2000f753 0x48 0xc7 272 (by simp [RexWPrefix]) rfl rfl) using (registered _ (List.getElem_mem (l := fillControlRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000f74b fillBytes 8 7
  control_next 0xf75a against outside
  trace_advance_then (mov_r64_r64_effect_step 0x2000f75a 0x48 0xde (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := fillControlRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000f74b fillBytes 15 3
  control_next 0xf75d against outside
  trace_advance_finish [fillEffect, BitVec.shiftLeft_zero, BitVec.add_zero, BitVec.add_assoc]

theorem fillArgumentsExact [Bindings] {s : RamState} {boundary : ReturnBoundary}
    (ready : ReadyToStep s) (loaded : ProgramLoaded s) (outside : ¬ InProgram boundary.rip)
    (pc : s.RIP = 0x2000f74b) :
    ∃ t, Advances boundary 4 s t ∧ ReadyToStep t ∧ (fillEffect s).Holds s t := by
  have code := programText_slice (programLoaded_codeIn loaded) 0xf74b fillBytes
    (by decide) (by decide +kernel)
  obtain ⟨t, run, rt, _, effect, _⟩ := fillRun_checked boundary outside _ (_root_.Crypto.BlockRow.ignore fillControlRows).checked s ready code pc
  exact ⟨t, run, rt, effect⟩

private def filledBytes : List UInt8 :=
  [0x48,0xff,0x84,0x24,0x70,1,0,0, 0xba,1,0,0,0,
    0x48,0x8d,0xbc,0x24,0x50,1,0,0, 0x48,0x8d,0xb4,0x24,0x10,1,0,0]

def filledEffect (s : RamState) : Effect :=
  let addr := rspOf s + 368
  let old := (Operand.mem addr : Operand 64).read s
  { rip := 0x2000f77d
    writes := [⟨(.mem addr : Operand 64), old + 1⟩,
      ⟨(.reg 2 : Operand 64), 1⟩, ⟨(.reg 7 : Operand 64), rspOf s + 336⟩,
      ⟨(.reg 6 : Operand 64), rspOf s + 272⟩]
    flags := some (.ofStatusFlags (incSpec (StatusFlags.ofRFLAGS s.RFLAGS) old).2) }

def filledControlRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x2000f760 (inc_m64_effect_step 0x2000f760 0x48 (by simp [RexWPrefix])
    (.sib 4 none 0 (.d32 368)) (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000f768 (mov_r32_imm32_effect_step 0x2000f768 0xba (by decide) 1),
   _root_.Crypto.BlockRow.ofStep 0x2000f76d (lea_r64_effect_step 0x2000f76d 0x48 (by simp [RexWPrefix]) 7
    (.sib 4 none 0 (.d32 336)) (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000f775 (lea_r64_effect_step 0x2000f775 0x48 (by simp [RexWPrefix]) 6
    (.sib 4 none 0 (.d32 272)) (by decide) rfl rfl)]

private theorem filledRun_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode filledControlRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s ↦ s.RIP = 0x2000f760 ∧ MemWritable s (rspOf s + 368) 8 ∧
      RangeApart (rspOf s + 368) 8 0x2000f760 29) (codeRange 0x2000f760 filledBytes) filledEffect 4 := by
  trace_advance_begin (inc_m64_effect_step 0x2000f760 0x48 (by simp [RexWPrefix])
    (.sib 4 none 0 (.d32 368)) (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := filledControlRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre =>
    intro s h
    exact ⟨h.1, h.2.1, h.2.2.sub0 8 (by decide)⟩
  case av =>
    intro s h
    have apart := h.2.2
    x86_avoid
  case next => exact fun _ _ ↦ boundary_ne_program outside (inProgram_of_textOffset 0xf768 (by decide))
  trace_advance_then (mov_r32_imm32_effect_step 0x2000f768 0xba (by decide) 1) using (registered _ (List.getElem_mem (l := filledControlRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000f760 filledBytes 8 5
  control_next 0xf76d against outside
  trace_advance_then (lea_r64_effect_step 0x2000f76d 0x48 (by simp [RexWPrefix]) 7
    (.sib 4 none 0 (.d32 336)) (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := filledControlRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000f760 filledBytes 13 8
  control_next 0xf775 against outside
  trace_advance_then (lea_r64_effect_step 0x2000f775 0x48 (by simp [RexWPrefix]) 6
    (.sib 4 none 0 (.d32 272)) (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := filledControlRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000f760 filledBytes 21 8
  control_next 0xf77d against outside
  trace_advance_finish [filledEffect, incMEffect, BitVec.add_zero]

theorem filledArgumentsExact [Bindings] {s : RamState} {boundary : ReturnBoundary}
    (ready : ReadyToStep s) (loaded : ProgramLoaded s) (outside : ¬ InProgram boundary.rip)
    (pc : s.RIP = 0x2000f760) (writable : MemWritable s (rspOf s + 368) 8)
    (apart : RangeApart (rspOf s + 368) 8 0x2000f760 29) :
    ∃ t, Advances boundary 4 s t ∧ ReadyToStep t ∧ (filledEffect s).Holds s t := by
  have code := programText_slice (programLoaded_codeIn loaded) 0xf760 filledBytes
    (by decide) (by decide +kernel)
  obtain ⟨t, run, rt, _, effect, _⟩ :=
    filledRun_checked boundary outside _ (_root_.Crypto.BlockRow.ignore filledControlRows).checked s ready code ⟨pc, writable, apart⟩
  exact ⟨t, run, rt, effect⟩

private def bulkBytes : List UInt8 :=
  [0x48,0x01,0x94,0x24,0x70,1,0,0, 0x48,0x8d,0xbc,0x24,0x50,1,0,0, 0x48,0x89,0xde]

def bulkEffect (s : RamState) : Effect :=
  let addr := rspOf s + 368
  let old := (Operand.mem addr : Operand 64).read s
  { rip := 0x2000f7a9
    writes := [⟨(.mem addr : Operand 64), old + (Operand.reg 2 : Operand 64).read s⟩,
      ⟨(.reg 7 : Operand 64), rspOf s + 336⟩, ⟨(.reg 6 : Operand 64), (Operand.reg 3 : Operand 64).read s⟩]
    flags := some (.ofStatusFlags (addSpec old ((Operand.reg 2 : Operand 64).read s)).2) }

def bulkControlRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x2000f796 (add_m64_r64_effect_step 0x2000f796 0x48 (by simp [RexWPrefix]) 2
    (.sib 4 none 0 (.d32 368)) (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000f79e (lea_r64_effect_step 0x2000f79e 0x48 (by simp [RexWPrefix]) 7
    (.sib 4 none 0 (.d32 336)) (by decide) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000f7a6 (mov_r64_r64_effect_step 0x2000f7a6 0x48 0xde (by simp [RexWPrefix]) rfl)]

private theorem bulkRun_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode bulkControlRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s ↦ s.RIP = 0x2000f796 ∧ MemWritable s (rspOf s + 368) 8 ∧
      RangeApart (rspOf s + 368) 8 0x2000f796 19) (codeRange 0x2000f796 bulkBytes) bulkEffect 3 := by
  trace_advance_begin (add_m64_r64_effect_step 0x2000f796 0x48 (by simp [RexWPrefix]) 2
    (.sib 4 none 0 (.d32 368)) (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := bulkControlRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre =>
    intro s h
    exact ⟨h.1, h.2.1, h.2.2.sub0 8 (by decide)⟩
  case av =>
    intro s h
    have apart := h.2.2
    x86_avoid
  case next => exact fun _ _ ↦ boundary_ne_program outside (inProgram_of_textOffset 0xf79e (by decide))
  trace_advance_then (lea_r64_effect_step 0x2000f79e 0x48 (by simp [RexWPrefix]) 7
    (.sib 4 none 0 (.d32 336)) (by decide) rfl rfl) using (registered _ (List.getElem_mem (l := bulkControlRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000f796 bulkBytes 8 8
  control_next 0xf7a6 against outside
  trace_advance_then (mov_r64_r64_effect_step 0x2000f7a6 0x48 0xde (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := bulkControlRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000f796 bulkBytes 16 3
  control_next 0xf7a9 against outside
  trace_advance_finish [bulkEffect, addMREffect, BitVec.add_zero]

theorem bulkArgumentsExact [Bindings] {s : RamState} {boundary : ReturnBoundary}
    (ready : ReadyToStep s) (loaded : ProgramLoaded s) (outside : ¬ InProgram boundary.rip)
    (pc : s.RIP = 0x2000f796) (writable : MemWritable s (rspOf s + 368) 8)
    (apart : RangeApart (rspOf s + 368) 8 0x2000f796 19) :
    ∃ t, Advances boundary 3 s t ∧ ReadyToStep t ∧ (bulkEffect s).Holds s t := by
  have code := programText_slice (programLoaded_codeIn loaded) 0xf796 bulkBytes
    (by decide) (by decide +kernel)
  obtain ⟨t, run, rt, _, effect, _⟩ :=
    bulkRun_checked boundary outside _ (_root_.Crypto.BlockRow.ignore bulkControlRows).checked s ready code ⟨pc, writable, apart⟩
  exact ⟨t, run, rt, effect⟩

private theorem zeroBlocks (n : BitVec 64) : ((n >>> 6) == 0) = decide (n.toNat < 64) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  change n.toNat / 64 = 0 ↔ n.toNat < 64
  omega

private def bufferedBytes : List UInt8 :=
  [0xc6,0x84,0x24,0x4f,1,0,0,0, 0x48,0x89,0xeb, 0x4c,0x89,0xfa, 0x48,0xc1,0xea,6, 0x74,0x18]

def bufferedEffect (s : RamState) : Effect :=
  let n := (Operand.reg 15 : Operand 64).read s
  { rip := if n.toNat < 64 then 0x2000f7ae else 0x2000f796
    writes := [⟨(.mem (rspOf s + 335) : Operand 8), 0⟩,
      ⟨(.reg 3 : Operand 64), (Operand.reg 5 : Operand 64).read s⟩,
      ⟨(.reg 2 : Operand 64), n >>> 6⟩]
    flags := some (shrFlags (StatusFlags.ofRFLAGS s.RFLAGS) 6 n) }

def bufferedControlRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x2000f782 (mov_m8_imm8_effect_step 0x2000f782 (.sib 4 none 0 (.d32 335)) (by decide) rfl rfl 0),
   _root_.Crypto.BlockRow.ofStep 0x2000f78a (mov_r64_r64_effect_step 0x2000f78a 0x48 0xeb (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000f78d (mov_r64_r64_effect_step 0x2000f78d 0x4c 0xfa (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000f790 (shr_r64_imm8_effect_step 0x2000f790 0x48 0xea 6 (by simp [RexWPrefix]) rfl rfl)]

private theorem bufferedRun_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode bufferedControlRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s ↦ s.RIP = 0x2000f782 ∧ MemWritable s (rspOf s + 335) 1 ∧
      RangeApart (rspOf s + 335) 1 0x2000f782 20) (codeRange 0x2000f782 bufferedBytes) (fun s ↦ { bufferedEffect s with rip := 0x2000f794 }) 4 := by
  trace_advance_begin (mov_m8_imm8_effect_step 0x2000f782 (.sib 4 none 0 (.d32 335)) (by decide) rfl rfl 0) using (registered _ (List.getElem_mem (l := bufferedControlRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre =>
    intro s h
    exact ⟨h.1, h.2.1, h.2.2.sub0 8 (by decide)⟩
  case av =>
    intro s h
    have apart := h.2.2
    x86_avoid
  case next => exact fun _ _ ↦ boundary_ne_program outside (inProgram_of_textOffset 0xf78a (by decide))
  trace_advance_then (mov_r64_r64_effect_step 0x2000f78a 0x48 0xeb (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := bufferedControlRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000f782 bufferedBytes 8 3
  control_next 0xf78d against outside
  trace_advance_then (mov_r64_r64_effect_step 0x2000f78d 0x4c 0xfa (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := bufferedControlRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000f782 bufferedBytes 11 3
  control_next 0xf790 against outside
  trace_advance_then (shr_r64_imm8_effect_step 0x2000f790 0x48 0xea 6 (by simp [RexWPrefix]) rfl rfl) using (registered _ (List.getElem_mem (l := bufferedControlRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000f782 bufferedBytes 14 4
  control_next 0xf794 against outside
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ held
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [bufferedEffect]
  · x86_norm [bufferedEffect]
    exact ⟨Or.inr rfl, Or.inr rfl⟩
  · intro i
    cases i <;> x86_norm [bufferedEffect] <;> rfl
  · x86_norm [bufferedEffect] <;> rfl

theorem bufferedDispatchExact [Bindings] {s : RamState} {boundary : ReturnBoundary}
    (ready : ReadyToStep s) (loaded : ProgramLoaded s) (outside : ¬ InProgram boundary.rip)
    (pc : s.RIP = 0x2000f782) (writable : MemWritable s (rspOf s + 335) 1)
    (apart : RangeApart (rspOf s + 335) 1 0x2000f782 20) :
    ∃ t, Advances boundary 5 s t ∧ ReadyToStep t ∧ (bufferedEffect s).Holds s t := by
  have code := programText_slice (programLoaded_codeIn loaded) 0xf782 bufferedBytes
    (by decide) (by decide +kernel)
  obtain ⟨u, run, ru, codeU, effect, _⟩ :=
    bufferedRun_checked boundary outside _ (_root_.Crypto.BlockRow.ignore bufferedControlRows).checked s ready code ⟨pc, writable, apart⟩
  obtain ⟨t, step, rt, branch⟩ := jcc_rel8_effect_step 0x2000f794 4 0x18 u ru
    (codeU.mono (codeRange_slice_subset 0x2000f782 bufferedBytes 18 2))
    ⟨effect.rip, fun _ ↦ by crypto_decide_ram⟩
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      (((Operand.reg 15 : Operand 64).read s >>> 6) == 0) := effect.flags.2.2.2.1
  have target : t.RIP = (bufferedEffect s).rip := by
    rw [branch.rip]
    simp only [jccEffect, branchEffect, condHolds_4, zf, zeroBlocks, decide_eq_true_eq]
    rfl
  have next : t.RIP ≠ boundary.rip := by
    rw [target]
    change (if ((Operand.reg 15 : Operand 64).read s).toNat < 64 then 0x2000f7ae else 0x2000f796) ≠
      boundary.rip
    split
    · exact boundary_ne_program outside (inProgram_of_textOffset 0xf7ae (by decide))
    · exact boundary_ne_program outside (inProgram_of_textOffset 0xf796 (by decide))
  have ag : AgreesExcept [.rip] u t := branch.agrees
  have ext := ag.external (by simp [Component.Covers])
  have flags := ag.rflags (by decide) (by decide)
  have buffer : (Operand.mem (rspOf s + 335) : Operand 8).read t =
      (Operand.mem (rspOf s + 335) : Operand 8).read u := congrArg (fun m ↦ memLoad m _ 8) ext
  refine ⟨t, run.trans (Advances.of_step step (.inl next)), rt, target, ?_, ?_, ?_⟩
  · exact ⟨buffer.trans effect.writes.1, (ag.read (by decide)).trans effect.writes.2.1,
      (ag.read (by decide)).trans effect.writes.2.2⟩
  · change (bufferedEffect s).FlagsHold t
    unfold Effect.FlagsHold
    rw [flags]
    exact effect.flags
  · exact (effect.agrees.trans ag).mono (by simp [bufferedEffect, Effect.components])

private def alignedBytes : List UInt8 :=
  [0x49,0x89,0xef, 0x4c,0x89,0xfa, 0x48,0xc1,0xea,6, 0x75,0x95]

def alignedEffect (s : RamState) : Effect :=
  let n := (Operand.reg 5 : Operand 64).read s
  { rip := 0x2000f796
    writes := [⟨(.reg 15 : Operand 64), n⟩, ⟨(.reg 2 : Operand 64), n >>> 6⟩]
    flags := some (shrFlags (StatusFlags.ofRFLAGS s.RFLAGS) 6 n) }

def alignedControlRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x2000f7f5 (mov_r64_r64_effect_step 0x2000f7f5 0x49 0xef (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000f7f8 (mov_r64_r64_effect_step 0x2000f7f8 0x4c 0xfa (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000f7fb (shr_r64_imm8_effect_step 0x2000f7fb 0x48 0xea 6 (by simp [RexWPrefix]) rfl rfl)]

private theorem alignedRun_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode alignedControlRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s ↦ s.RIP = 0x2000f7f5) (codeRange 0x2000f7f5 alignedBytes) (fun s ↦ { alignedEffect s with rip := 0x2000f7ff }) 3 := by
  trace_advance_begin (mov_r64_r64_effect_step 0x2000f7f5 0x49 0xef (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := alignedControlRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next => exact fun _ _ ↦ boundary_ne_program outside (inProgram_of_textOffset 0xf7f8 (by decide))
  trace_advance_then (mov_r64_r64_effect_step 0x2000f7f8 0x4c 0xfa (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := alignedControlRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000f7f5 alignedBytes 3 3
  control_next 0xf7fb against outside
  trace_advance_then (shr_r64_imm8_effect_step 0x2000f7fb 0x48 0xea 6 (by simp [RexWPrefix]) rfl rfl) using (registered _ (List.getElem_mem (l := alignedControlRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x2000f7f5 alignedBytes 6 4
  control_next 0xf7ff against outside
  trace_advance_finish [alignedEffect]

theorem alignedDispatchExact [Bindings] {s : RamState} {boundary : ReturnBoundary}
    (ready : ReadyToStep s) (loaded : ProgramLoaded s) (outside : ¬ InProgram boundary.rip)
    (pc : s.RIP = 0x2000f7f5) (long : 64 ≤ (s.regValue .rbp).toNat) :
    ∃ t, Advances boundary 4 s t ∧ ReadyToStep t ∧ (alignedEffect s).Holds s t := by
  have code := programText_slice (programLoaded_codeIn loaded) 0xf7f5 alignedBytes
    (by decide) (by decide +kernel)
  obtain ⟨u, run, ru, codeU, effect, _⟩ := alignedRun_checked boundary outside _ (_root_.Crypto.BlockRow.ignore alignedControlRows).checked s ready code pc
  obtain ⟨t, step, rt, branch⟩ := jcc_rel8_effect_step 0x2000f7ff 5 0x95 u ru
    (codeU.mono (codeRange_slice_subset 0x2000f7f5 alignedBytes 10 2))
    ⟨effect.rip, fun _ ↦ by crypto_decide_ram⟩
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      (((Operand.reg 5 : Operand 64).read s >>> 6) == 0) := effect.flags.2.2.2.1
  have notSmall : ¬ ((Operand.reg 5 : Operand 64).read s).toNat < 64 :=
    Nat.not_lt.mpr long
  have target : t.RIP = 0x2000f796 := by
    rw [branch.rip]
    simp only [jccEffect, branchEffect, condHolds_5, zf, zeroBlocks, notSmall,
      decide_false, Bool.not_false, ↓reduceIte]
    rfl
  have next : t.RIP ≠ boundary.rip :=
    target ▸ boundary_ne_program outside (inProgram_of_textOffset 0xf796 (by decide))
  have ag : AgreesExcept [.rip] u t := branch.agrees
  have flags := ag.rflags (by decide) (by decide)
  refine ⟨t, run.trans (Advances.of_step step (.inl next)), rt, target, ?_, ?_, ?_⟩
  · exact ⟨(ag.read (by decide)).trans effect.writes.1, (ag.read (by decide)).trans effect.writes.2⟩
  · change (alignedEffect s).FlagsHold t
    unfold Effect.FlagsHold
    rw [flags]
    exact effect.flags
  · exact (effect.agrees.trans ag).mono (by simp [alignedEffect, Effect.components])

end Hkdf.Proofs.NewExpand.Expand.Info
