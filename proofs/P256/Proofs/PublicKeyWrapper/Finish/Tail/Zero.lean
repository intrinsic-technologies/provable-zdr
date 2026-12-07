import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Proofs.Program.Code
import P256.Proofs.Common.Field.Operations.Run.Compose
import P256.Proofs.Common.EffectCompose.Memory
import P256.Proofs.Common.Instructions.CrossPageStore
import X86Proofs.Instructions.MovLoad.Triple

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Finish.Tail

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open P256.Proofs.Common.Field (AdvanceTriple)
open P256.Proofs.Common.Instructions

structure ZeroPre (s : RamState) : Prop where
  rip : s.RIP = 0x10202b
  writable : ∀ off ∈ ([0,8,16,24,104,112,120,128] : List Nat),
    CrossPageStore.Writable s (stackPtr s + BitVec.ofNat 64 off) 8
  codeApart : ∀ off ∈ ([0,8,16,24,104,112,120,128] : List Nat), ∀ offset len : Nat,
    offset + len ≤ 118431 → RangeApart (stackPtr s + BitVec.ofNat 64 off) 8
      (Extracted.textAddress + BitVec.ofNat 64 offset) len

def zeroBytes : List UInt8 :=
  [0x48,0xc7,0x4,0x24,0x0,0x0,0x0,0x0,0x48,0xc7,0x44,0x24,0x8,0x0,0x0,0x0,0x0,0x48,0xc7,0x44,0x24,0x10,0x0,0x0,0x0,0x0,0x48,0xc7,0x44,0x24,0x18,0x0,0x0,0x0,0x0,0x48,0x8b,0x4,0x24,0x48,0x89,0x44,0x24,0x68,0x48,0x8b,0x44,0x24,0x8,0x48,0x89,0x44,0x24,0x70,0x48,0x8b,0x44,0x24,0x10,0x48,0x89,0x44,0x24,0x78,0x48,0x8b,0x44,0x24,0x18,0x48,0x89,0x84,0x24,0x80,0x0,0x0,0x0]

def zeroEffect (s : RamState) : Effect :=
  { rip := 0x102078
    writes := [⟨(.reg 0 : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 0#64) : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 8#64) : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 16#64) : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 24#64) : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 104#64) : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 112#64) : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 120#64) : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 128#64) : Operand 64), 0⟩] }

def publicZeroRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x10202b (CrossPageStore.mov_m64_imm32_effect_step_any 0x10202b 0x48 (by simp [RexWPrefix])
    (.sib 4 none 0 .none) (by decide +kernel) rfl rfl 0),
   _root_.Crypto.BlockRow.ofStep 0x102033 (CrossPageStore.mov_m64_imm32_effect_step_any 0x102033 0x48 (by simp [RexWPrefix])
    (.sib 4 none 0 (.d8 8)) (by decide +kernel) rfl rfl 0),
   _root_.Crypto.BlockRow.ofStep 0x10203c (CrossPageStore.mov_m64_imm32_effect_step_any 0x10203c 0x48 (by simp [RexWPrefix])
    (.sib 4 none 0 (.d8 16)) (by decide +kernel) rfl rfl 0),
   _root_.Crypto.BlockRow.ofStep 0x102045 (CrossPageStore.mov_m64_imm32_effect_step_any 0x102045 0x48 (by simp [RexWPrefix])
    (.sib 4 none 0 (.d8 24)) (by decide +kernel) rfl rfl 0),
   _root_.Crypto.BlockRow.ofStep 0x10204e (mov_r64_m64_effect_step 0x10204e 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 .none) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x102052 (CrossPageStore.mov_m64_r64_effect_step_any 0x102052 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 104)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x102057 (mov_r64_m64_effect_step 0x102057 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 8)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x10205c (CrossPageStore.mov_m64_r64_effect_step_any 0x10205c 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 112)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x102061 (mov_r64_m64_effect_step 0x102061 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 16)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x102066 (CrossPageStore.mov_m64_r64_effect_step_any 0x102066 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 120)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x10206b (mov_r64_m64_effect_step 0x10206b 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 24)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x102070 (CrossPageStore.mov_m64_r64_effect_step_any 0x102070 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d32 128)) (by decide +kernel) rfl rfl)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem zeroize_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode publicZeroRows) :
    _root_.Crypto.TracedBlock decode boundary ZeroPre (codeRange 0x10202b zeroBytes) zeroEffect 12 := by
  trace_advance_begin (CrossPageStore.mov_m64_imm32_effect_step_any 0x10202b 0x48 (by simp [RexWPrefix])
    (.sib 4 none 0 .none) (by decide +kernel) rfl rfl 0) using (registered _ (List.getElem_mem (l := publicZeroRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre =>
    intro s h
    exact ⟨h.rip,h.writable 0 (by simp),h.codeApart 0 (by simp) 0x202b 8 (by decide)⟩
  case next =>
    intro s h
    exact boundary_ne_program outside (inProgram_of_textOffset 0x2033 (by decide))
  case av =>
    intro s h
    apply Effect.avoids_codeRange
    x86_norm [stackPtr]
    exact h.codeApart 0 (by simp) 0x202b 77 (by decide)
  trace_advance_then (CrossPageStore.mov_m64_imm32_effect_step_any 0x102033 0x48 (by simp [RexWPrefix])
    (.sib 4 none 0 (.d8 8)) (by decide +kernel) rfl rfl 0) using (registered _ (List.getElem_mem (l := publicZeroRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10202b zeroBytes 8 9
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using hP.writable 8 (by simp)
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using hP.codeApart 8 (by simp) 0x2033 9 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using hP.codeApart 8 (by simp) 0x202b 77 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x203c (by decide))
  trace_advance_then (CrossPageStore.mov_m64_imm32_effect_step_any 0x10203c 0x48 (by simp [RexWPrefix])
    (.sib 4 none 0 (.d8 16)) (by decide +kernel) rfl rfl 0) using (registered _ (List.getElem_mem (l := publicZeroRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10202b zeroBytes 17 9
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using hP.writable 16 (by simp)
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using hP.codeApart 16 (by simp) 0x203c 9 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using hP.codeApart 16 (by simp) 0x202b 77 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x2045 (by decide))
  trace_advance_then (CrossPageStore.mov_m64_imm32_effect_step_any 0x102045 0x48 (by simp [RexWPrefix])
    (.sib 4 none 0 (.d8 24)) (by decide +kernel) rfl rfl 0) using (registered _ (List.getElem_mem (l := publicZeroRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10202b zeroBytes 26 9
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using hP.writable 24 (by simp)
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using hP.codeApart 24 (by simp) 0x2045 9 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using hP.codeApart 24 (by simp) 0x202b 77 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x204e (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x10204e 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 .none) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := publicZeroRows) (n := 4) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10202b zeroBytes 35 4
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_,
      Effect.Avoids.of_noMem (by simp [Component.Covers]) _, ?_⟩
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using (hP.writable 0 (by simp)).toMemReadable
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x2052 (by decide))
  trace_advance_then (CrossPageStore.mov_m64_r64_effect_step_any 0x102052 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 104)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := publicZeroRows) (n := 5) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10202b zeroBytes 39 5
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using hP.writable 104 (by simp)
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using hP.codeApart 104 (by simp) 0x2052 5 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using hP.codeApart 104 (by simp) 0x202b 77 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x2057 (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x102057 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 8)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := publicZeroRows) (n := 6) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10202b zeroBytes 44 5
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_,
      Effect.Avoids.of_noMem (by simp [Component.Covers]) _, ?_⟩
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using (hP.writable 8 (by simp)).toMemReadable
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x205c (by decide))
  trace_advance_then (CrossPageStore.mov_m64_r64_effect_step_any 0x10205c 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 112)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := publicZeroRows) (n := 7) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10202b zeroBytes 49 5
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using hP.writable 112 (by simp)
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using hP.codeApart 112 (by simp) 0x205c 5 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using hP.codeApart 112 (by simp) 0x202b 77 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x2061 (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x102061 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 16)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := publicZeroRows) (n := 8) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10202b zeroBytes 54 5
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_,
      Effect.Avoids.of_noMem (by simp [Component.Covers]) _, ?_⟩
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using (hP.writable 16 (by simp)).toMemReadable
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x2066 (by decide))
  trace_advance_then (CrossPageStore.mov_m64_r64_effect_step_any 0x102066 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 120)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := publicZeroRows) (n := 9) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10202b zeroBytes 59 5
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using hP.writable 120 (by simp)
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using hP.codeApart 120 (by simp) 0x2066 5 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using hP.codeApart 120 (by simp) 0x202b 77 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x206b (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x10206b 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 24)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := publicZeroRows) (n := 10) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10202b zeroBytes 64 5
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_,
      Effect.Avoids.of_noMem (by simp [Component.Covers]) _, ?_⟩
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using (hP.writable 24 (by simp)).toMemReadable
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x2070 (by decide))
  trace_advance_then (CrossPageStore.mov_m64_r64_effect_step_any 0x102070 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d32 128)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := publicZeroRows) (n := 11) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x10202b zeroBytes 69 8
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using hP.writable 128 (by simp)
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using hP.codeApart 128 (by simp) 0x2070 8 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using hP.codeApart 128 (by simp) 0x202b 77 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x2078 (by decide))
  trace_advance_finish [zeroEffect,stackPtr,Operand.read_reg64]

end P256.Proofs.PublicKeyWrapper.Finish.Tail
