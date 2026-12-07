import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Proofs.SecretKeyWrapper.Epilogue.State
import P256.Proofs.Common.Field.Operations.Run.Compose
import P256.Proofs.Common.EffectCompose.Memory
import P256.Proofs.Common.Instructions.CrossPageStore
import X86Proofs.Instructions.MovLoad.Triple

set_option autoImplicit false

namespace P256.Proofs.SecretKeyWrapper.Epilogue.Success

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open P256.Proofs.Common.Field (AdvanceTriple)
open P256.Proofs.Common.Instructions

structure ZeroPre (s : RamState) : Prop where
  rip : s.RIP = 0x101c45
  writable : ∀ off ∈ ([0,40,104,72,160,152,144,136] : List Nat),
    CrossPageStore.Writable s (stackPtr s + BitVec.ofNat 64 off) 8
  codeApart : ∀ off ∈ ([0,40,104,72,160,152,144,136] : List Nat), ∀ offset len : Nat,
    offset + len ≤ 118431 → RangeApart (stackPtr s + BitVec.ofNat 64 off) 8
      (Extracted.textAddress + BitVec.ofNat 64 offset) len

def zeroBytes : List UInt8 :=
  [72, 199, 4, 36, 0, 0, 0, 0, 72, 199, 68, 36, 40, 0, 0, 0, 0, 72, 199, 68, 36, 104, 0, 0, 0, 0, 72, 199, 68, 36, 72, 0, 0, 0, 0, 72, 139, 4, 36, 72, 137, 132, 36, 160, 0, 0, 0, 72, 139, 68, 36, 40, 72, 137, 132, 36, 152, 0, 0, 0, 72, 139, 68, 36, 104, 72, 137, 132, 36, 144, 0, 0, 0, 72, 139, 68, 36, 72, 72, 137, 132, 36, 136, 0, 0, 0]

def zeroEffect (s : RamState) : Effect :=
  { rip := 0x101c9b
    writes := [⟨(.reg 0 : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 0#64) : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 40#64) : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 104#64) : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 72#64) : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 160#64) : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 152#64) : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 144#64) : Operand 64), 0⟩,
      ⟨(.mem (stackPtr s + 136#64) : Operand 64), 0⟩] }

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
def zeroRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x101c45 (CrossPageStore.mov_m64_imm32_effect_step_any 0x101c45 0x48 (by simp [RexWPrefix])
    (.sib 4 none 0 .none) (by decide +kernel) rfl rfl 0),
   _root_.Crypto.BlockRow.ofStep 0x101c4d (CrossPageStore.mov_m64_imm32_effect_step_any 0x101c4d 0x48 (by simp [RexWPrefix])
    (.sib 4 none 0 (.d8 40)) (by decide +kernel) rfl rfl 0),
   _root_.Crypto.BlockRow.ofStep 0x101c56 (CrossPageStore.mov_m64_imm32_effect_step_any 0x101c56 0x48 (by simp [RexWPrefix])
    (.sib 4 none 0 (.d8 104)) (by decide +kernel) rfl rfl 0),
   _root_.Crypto.BlockRow.ofStep 0x101c5f (CrossPageStore.mov_m64_imm32_effect_step_any 0x101c5f 0x48 (by simp [RexWPrefix])
    (.sib 4 none 0 (.d8 72)) (by decide +kernel) rfl rfl 0),
   _root_.Crypto.BlockRow.ofStep 0x101c68 (mov_r64_m64_effect_step 0x101c68 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 .none) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101c6c (CrossPageStore.mov_m64_r64_effect_step_any 0x101c6c 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d32 160)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101c74 (mov_r64_m64_effect_step 0x101c74 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 40)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101c79 (CrossPageStore.mov_m64_r64_effect_step_any 0x101c79 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d32 152)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101c81 (mov_r64_m64_effect_step 0x101c81 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 104)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101c86 (CrossPageStore.mov_m64_r64_effect_step_any 0x101c86 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d32 144)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101c8e (mov_r64_m64_effect_step 0x101c8e 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 72)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101c93 (CrossPageStore.mov_m64_r64_effect_step_any 0x101c93 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d32 136)) (by decide +kernel) rfl rfl)]

theorem zeroize_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode zeroRows) :
    _root_.Crypto.TracedBlock decode boundary ZeroPre (codeRange 0x101c45 zeroBytes) zeroEffect 12 := by
  trace_advance_begin (CrossPageStore.mov_m64_imm32_effect_step_any 0x101c45 0x48 (by simp [RexWPrefix])
    (.sib 4 none 0 .none) (by decide +kernel) rfl rfl 0) using (registered _ (List.getElem_mem (l := zeroRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre =>
    intro s h
    exact ⟨h.rip, h.writable 0 (by simp), h.codeApart 0 (by simp) 0x1c45 8 (by decide)⟩
  case next =>
    intro s h
    exact boundary_ne_program outside (inProgram_of_textOffset 0x1c4d (by decide))
  case av =>
    intro s h
    apply Effect.avoids_codeRange
    x86_norm [stackPtr]
    exact h.codeApart 0 (by simp) 0x1c45 86 (by decide)
  trace_advance_then (CrossPageStore.mov_m64_imm32_effect_step_any 0x101c4d 0x48 (by simp [RexWPrefix])
    (.sib 4 none 0 (.d8 40)) (by decide +kernel) rfl rfl 0) using (registered _ (List.getElem_mem (l := zeroRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101c45 zeroBytes 8 9
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using hP.writable 40 (by simp)
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.reduceAdd] using hP.codeApart 40 (by simp) 0x1c4d 9 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.reduceAdd] using hP.codeApart 40 (by simp) 0x1c45 86 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1c56 (by decide))
  trace_advance_then (CrossPageStore.mov_m64_imm32_effect_step_any 0x101c56 0x48 (by simp [RexWPrefix])
    (.sib 4 none 0 (.d8 104)) (by decide +kernel) rfl rfl 0) using (registered _ (List.getElem_mem (l := zeroRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101c45 zeroBytes 17 9
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using hP.writable 104 (by simp)
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.reduceAdd] using hP.codeApart 104 (by simp) 0x1c56 9 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.reduceAdd] using hP.codeApart 104 (by simp) 0x1c45 86 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1c5f (by decide))
  trace_advance_then (CrossPageStore.mov_m64_imm32_effect_step_any 0x101c5f 0x48 (by simp [RexWPrefix])
    (.sib 4 none 0 (.d8 72)) (by decide +kernel) rfl rfl 0) using (registered _ (List.getElem_mem (l := zeroRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101c45 zeroBytes 26 9
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using hP.writable 72 (by simp)
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.reduceAdd] using hP.codeApart 72 (by simp) 0x1c5f 9 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.reduceAdd] using hP.codeApart 72 (by simp) 0x1c45 86 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1c68 (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x101c68 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 .none) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := zeroRows) (n := 4) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101c45 zeroBytes 35 4
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_,
      Effect.Avoids.of_noMem (by simp [Component.Covers]) _, ?_⟩
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using (hP.writable 0 (by simp)).toMemReadable
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1c6c (by decide))
  trace_advance_then (CrossPageStore.mov_m64_r64_effect_step_any 0x101c6c 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d32 160)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := zeroRows) (n := 5) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101c45 zeroBytes 39 8
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using hP.writable 160 (by simp)
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.reduceAdd] using hP.codeApart 160 (by simp) 0x1c6c 8 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.reduceAdd] using hP.codeApart 160 (by simp) 0x1c45 86 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1c74 (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x101c74 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 40)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := zeroRows) (n := 6) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101c45 zeroBytes 47 5
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_,
      Effect.Avoids.of_noMem (by simp [Component.Covers]) _, ?_⟩
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using (hP.writable 40 (by simp)).toMemReadable
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1c79 (by decide))
  trace_advance_then (CrossPageStore.mov_m64_r64_effect_step_any 0x101c79 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d32 152)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := zeroRows) (n := 7) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101c45 zeroBytes 52 8
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using hP.writable 152 (by simp)
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.reduceAdd] using hP.codeApart 152 (by simp) 0x1c79 8 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.reduceAdd] using hP.codeApart 152 (by simp) 0x1c45 86 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1c81 (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x101c81 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 104)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := zeroRows) (n := 8) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101c45 zeroBytes 60 5
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_,
      Effect.Avoids.of_noMem (by simp [Component.Covers]) _, ?_⟩
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using (hP.writable 104 (by simp)).toMemReadable
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1c86 (by decide))
  trace_advance_then (CrossPageStore.mov_m64_r64_effect_step_any 0x101c86 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d32 144)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := zeroRows) (n := 9) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101c45 zeroBytes 65 8
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using hP.writable 144 (by simp)
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.reduceAdd] using hP.codeApart 144 (by simp) 0x1c86 8 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.reduceAdd] using hP.codeApart 144 (by simp) 0x1c45 86 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1c8e (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x101c8e 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 72)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := zeroRows) (n := 10) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101c45 zeroBytes 73 5
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_,
      Effect.Avoids.of_noMem (by simp [Component.Covers]) _, ?_⟩
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using (hP.writable 72 (by simp)).toMemReadable
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1c93 (by decide))
  trace_advance_then (CrossPageStore.mov_m64_r64_effect_step_any 0x101c93 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d32 136)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := zeroRows) (n := 11) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101c45 zeroBytes 78 8
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using hP.writable 136 (by simp)
    · x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.reduceAdd] using hP.codeApart 136 (by simp) 0x1c93 8 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      simpa only [stackPtr, Operand.read_reg64, Extracted.textAddress, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.reduceAdd] using hP.codeApart 136 (by simp) 0x1c45 86 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1c9b (by decide))
  trace_advance_finish [zeroEffect, stackPtr, Operand.read_reg64]

end P256.Proofs.SecretKeyWrapper.Epilogue.Success
