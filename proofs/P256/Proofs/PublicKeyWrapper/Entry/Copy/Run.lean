import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Proofs.PublicKeyWrapper.Entry.Copy.Support

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Entry.Copy

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open P256.Proofs.Common.Field (AdvanceTriple)
open P256.Proofs.Common.Instructions
open P256.Proofs.Common.Curve.LinearCombination.NafReverse

def bytes : List UInt8 :=
  [0xf,0xb6,0x41,0x2,0x88,0x84,0x24,0x8a,0x0,0x0,0x0,0xf,0xb7,0x1,0x66,0x89,0x84,0x24,0x88,0x0,0x0,0x0,0x8b,0x41,0x3,0x48,0x8b,0x51,0x7,0x48,0x89,0x94,0x24,0x8f,0x0,0x0,0x0,0x48,0x8b,0x51,0xf,0x48,0x89,0x94,0x24,0x97,0x0,0x0,0x0,0x48,0x8b,0x51,0x17,0x48,0x89,0x94,0x24,0x9f,0x0,0x0,0x0,0xf,0xb6,0x49,0x1f,0x88,0x8c,0x24,0xa7,0x0,0x0,0x0,0x89,0x84,0x24,0x8b,0x0,0x0,0x0]

def effect (s : RamState) : Effect :=
  { rip := 0x101dcf
    writes := [
      ⟨(.reg 0 : Operand 64), (memLoad s.external ((Operand.reg 1 : Operand 64).read s + 3)
        32).setWidth 64⟩,
      ⟨(.reg 1 : Operand 64), (memLoad s.external ((Operand.reg 1 : Operand 64).read s + 31)
        8).setWidth 64⟩,
      ⟨(.reg 2 : Operand 64), (memLoad s.external ((Operand.reg 1 : Operand 64).read s + 23)
        64).setWidth 64⟩,
      ⟨(.mem (((Operand.reg 4 : Operand 64).read s + 136) + 2) : Operand 8), memLoad s.external
        ((Operand.reg 1 : Operand 64).read s + 2) 8⟩,
      ⟨(.mem (((Operand.reg 4 : Operand 64).read s + 136) + 0) : Operand 16), memLoad s.external
        ((Operand.reg 1 : Operand 64).read s + 0) 16⟩,
      ⟨(.mem (((Operand.reg 4 : Operand 64).read s + 136) + 7) : Operand 64), memLoad s.external
        ((Operand.reg 1 : Operand 64).read s + 7) 64⟩,
      ⟨(.mem (((Operand.reg 4 : Operand 64).read s + 136) + 15) : Operand 64), memLoad s.external
        ((Operand.reg 1 : Operand 64).read s + 15) 64⟩,
      ⟨(.mem (((Operand.reg 4 : Operand 64).read s + 136) + 23) : Operand 64), memLoad s.external
        ((Operand.reg 1 : Operand 64).read s + 23) 64⟩,
      ⟨(.mem (((Operand.reg 4 : Operand 64).read s + 136) + 31) : Operand 8), memLoad s.external
        ((Operand.reg 1 : Operand 64).read s + 31) 8⟩,
      ⟨(.mem (((Operand.reg 4 : Operand 64).read s + 136) + 3) : Operand 32), memLoad s.external
        ((Operand.reg 1 : Operand 64).read s + 3) 32⟩] }

def runRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x101d80 (movzx_r32_m8_effect_step 0x101d80 0 (.base 1 (.d8 2)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101d84 (mov_m8_r8_legacy_effect_step 0x101d84 0 (by decide +kernel) (.sib 4 none 0 (.d32 138))
    (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101d8b (movzx_r32_m16_effect_step 0x101d8b 0 (.base 1 .none) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101d8e (mov_m16_r16_effect_step 0x101d8e 0 (.sib 4 none 0 (.d32 136)) (by decide +kernel) rfl
    rfl),
   _root_.Crypto.BlockRow.ofStep 0x101d96 (LegacyLoad.mov_r32_m32_legacy_effect_step 0x101d96 0 (.base 1 (.d8 3))
    (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101d99 (mov_r64_m64_effect_step 0x101d99 0x48 (by simp [RexWPrefix]) 2 (.base 1 (.d8 7)) (by
    decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101d9d (CrossPageStore.mov_m64_r64_effect_step_any 0x101d9d 0x48 (by simp [RexWPrefix]) 2
    (.sib 4 none 0 (.d32 143)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101da5 (mov_r64_m64_effect_step 0x101da5 0x48 (by simp [RexWPrefix]) 2 (.base 1 (.d8 15))
    (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101da9 (CrossPageStore.mov_m64_r64_effect_step_any 0x101da9 0x48 (by simp [RexWPrefix]) 2
    (.sib 4 none 0 (.d32 151)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101db1 (mov_r64_m64_effect_step 0x101db1 0x48 (by simp [RexWPrefix]) 2 (.base 1 (.d8 23))
    (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101db5 (CrossPageStore.mov_m64_r64_effect_step_any 0x101db5 0x48 (by simp [RexWPrefix]) 2
    (.sib 4 none 0 (.d32 159)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101dbd (movzx_r32_m8_effect_step 0x101dbd 1 (.base 1 (.d8 31)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101dc1 (mov_m8_r8_legacy_effect_step 0x101dc1 1 (by decide +kernel) (.sib 4 none 0 (.d32 167))
    (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101dc8 (CrossPageStore.mov_m32_r32_legacy_effect_step_any 0x101dc8 0 (.sib 4 none 0 (.d32 139))
    (by decide +kernel) rfl rfl)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem run_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (input : ByteArray)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode runRows) :
    _root_.Crypto.TracedBlock decode boundary (CopyPre input) (codeRange 0x101d80 bytes) effect 14 := by
  trace_advance_begin (movzx_r32_m8_effect_step 0x101d80 0 (.base 1 (.d8 2)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre =>
    intro s hP
    refine ⟨hP.rip, ?_⟩
    x86_norm
    exact hP.readable 2 1 (by decide)
  case next =>
    intro s hP
    exact boundary_ne_program outside (inProgram_of_textOffset 0x1d84 (by decide))
  trace_advance_then (mov_m8_r8_legacy_effect_step 0x101d84 0 (by decide +kernel) (.sib 4 none 0 (.d32 138))
    (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101d80 bytes 4 7
  case mid =>
    intro s t hP hH hO
    refine ⟨StorePre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.byteWritable 2 (by decide)
    · x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.codeApart 2 1 (by decide) 0x1d84 7 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.codeApart 2 1 (by decide) 0x1d80 79 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1d8b (by decide))
  trace_advance_then (movzx_r32_m16_effect_step 0x101d8b 0 (.base 1 .none) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101d80 bytes 11 3
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_,
      Effect.Avoids.of_noMem (by simp [movzxR32M16Effect, Effect.components, Component.Covers]) _,
        ?_⟩
    · x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.readable 0 2 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1d8e (by decide))
  trace_advance_then (mov_m16_r16_effect_step 0x101d8e 0 (.sib 4 none 0 (.d32 136)) (by decide +kernel) rfl
    rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101d80 bytes 14 8
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.writable.add 0 (show 0 + 2 ≤ 32 by decide)
    · x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.codeApart 0 2 (by decide) 0x1d8e 8 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.codeApart 0 2 (by decide) 0x1d80 79 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1d96 (by decide))
  trace_advance_then (LegacyLoad.mov_r32_m32_legacy_effect_step 0x101d96 0 (.base 1 (.d8 3))
    (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 4) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101d80 bytes 22 3
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_,
      Effect.Avoids.of_noMem (by simp [LegacyLoad.movR32M32LegacyEffect, Effect.components,
        Component.Covers]) _, ?_⟩
    · x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.readable 3 4 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1d99 (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x101d99 0x48 (by simp [RexWPrefix]) 2 (.base 1 (.d8 7)) (by
    decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 5) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101d80 bytes 25 4
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_,
      Effect.Avoids.of_noMem (by simp [movR64M64Effect, Effect.components, Component.Covers]) _, ?_⟩
    · x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.readable 7 8 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1d9d (by decide))
  trace_advance_then (CrossPageStore.mov_m64_r64_effect_step_any 0x101d9d 0x48 (by simp [RexWPrefix]) 2
    (.sib 4 none 0 (.d32 143)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 6) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101d80 bytes 29 8
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.writable.add 7 (show 7 + 8 ≤ 32 by decide)
    · x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.codeApart 7 8 (by decide) 0x1d9d 8 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.codeApart 7 8 (by decide) 0x1d80 79 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1da5 (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x101da5 0x48 (by simp [RexWPrefix]) 2 (.base 1 (.d8 15))
    (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 7) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101d80 bytes 37 4
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_,
      Effect.Avoids.of_noMem (by simp [movR64M64Effect, Effect.components, Component.Covers]) _, ?_⟩
    · x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.readable 15 8 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1da9 (by decide))
  trace_advance_then (CrossPageStore.mov_m64_r64_effect_step_any 0x101da9 0x48 (by simp [RexWPrefix]) 2
    (.sib 4 none 0 (.d32 151)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 8) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101d80 bytes 41 8
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.writable.add 15 (show 15 + 8 ≤ 32 by decide)
    · x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.codeApart 15 8 (by decide) 0x1da9 8 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.codeApart 15 8 (by decide) 0x1d80 79 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1db1 (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x101db1 0x48 (by simp [RexWPrefix]) 2 (.base 1 (.d8 23))
    (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 9) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101d80 bytes 49 4
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_,
      Effect.Avoids.of_noMem (by simp [movR64M64Effect, Effect.components, Component.Covers]) _, ?_⟩
    · x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.readable 23 8 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1db5 (by decide))
  trace_advance_then (CrossPageStore.mov_m64_r64_effect_step_any 0x101db5 0x48 (by simp [RexWPrefix]) 2
    (.sib 4 none 0 (.d32 159)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 10) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101d80 bytes 53 8
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.writable.add 23 (show 23 + 8 ≤ 32 by decide)
    · x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.codeApart 23 8 (by decide) 0x1db5 8 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.codeApart 23 8 (by decide) 0x1d80 79 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1dbd (by decide))
  trace_advance_then (movzx_r32_m8_effect_step 0x101dbd 1 (.base 1 (.d8 31)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 11) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101d80 bytes 61 4
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_,
      Effect.Avoids.of_noMem (by simp [movzxR32M8Effect, Effect.components, Component.Covers]) _,
        ?_⟩
    · x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.readable 31 1 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1dc1 (by decide))
  trace_advance_then (mov_m8_r8_legacy_effect_step 0x101dc1 1 (by decide +kernel) (.sib 4 none 0 (.d32 167))
    (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 12) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101d80 bytes 65 7
  case mid =>
    intro s t hP hH hO
    refine ⟨StorePre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.byteWritable 31 (by decide)
    · x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.codeApart 31 1 (by decide) 0x1dc1 7 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.codeApart 31 1 (by decide) 0x1d80 79 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1dc8 (by decide))
  trace_advance_then (CrossPageStore.mov_m32_r32_legacy_effect_step_any 0x101dc8 0 (.sib 4 none 0 (.d32 139))
    (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := runRows) (n := 13) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101d80 bytes 72 7
  case mid =>
    intro s t hP hH hO
    refine ⟨CrossPageStore.Pre.of_holds hH (hO true) (by x86_norm) ?_ ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.writable.add 3 (show 3 + 4 ≤ 32 by decide)
    · x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.codeApart 3 4 (by decide) 0x1dc8 7 (by decide)
    · apply Effect.Local.avoids (by x86_local) (hO true)
      apply Effect.avoids_codeRange
      x86_norm [stackPtr]
      simpa [BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue, Syntax.Reg.fin, gprIndex,
        Extracted.textAddress] using hP.codeApart 3 4 (by decide) 0x1d80 79 (by decide)
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1dcf (by decide))
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t hP hH
  have hread (mem : Ram) (i j n k : Nat) (v : BitVec n)
      (hi : i+n/8 ≤ 32) (hj : j+k/8 ≤ 32) :
      memLoad (memStore mem (((Operand.reg 4 : Operand 64).read s + 136) + BitVec.ofNat 64 i) v)
        ((Operand.reg 1 : Operand 64).read s + BitVec.ofNat 64 j) k =
      memLoad mem ((Operand.reg 1 : Operand 64).read s + BitVec.ofNat 64 j) k := by
    apply memLoad_memStore_of_rangeApart
    intro a ha b hb he
    apply hP.apart (i+a) (by omega) (j+b) (by omega)
    simpa [BitVec.ofNat_add, BitVec.add_assoc, stackPtr, Operand.read_reg64, State.regValue,
      Syntax.Reg.fin, gprIndex] using he
  have h2_0 := fun mem v => hread mem 2 0 8 16 v (by decide) (by decide)
  have h2_3 := fun mem v => hread mem 2 3 8 32 v (by decide) (by decide)
  have h0_3 := fun mem v => hread mem 0 3 16 32 v (by decide) (by decide)
  have h2_7 := fun mem v => hread mem 2 7 8 64 v (by decide) (by decide)
  have h0_7 := fun mem v => hread mem 0 7 16 64 v (by decide) (by decide)
  have h2_15 := fun mem v => hread mem 2 15 8 64 v (by decide) (by decide)
  have h0_15 := fun mem v => hread mem 0 15 16 64 v (by decide) (by decide)
  have h7_15 := fun mem v => hread mem 7 15 64 64 v (by decide) (by decide)
  have h2_23 := fun mem v => hread mem 2 23 8 64 v (by decide) (by decide)
  have h0_23 := fun mem v => hread mem 0 23 16 64 v (by decide) (by decide)
  have h7_23 := fun mem v => hread mem 7 23 64 64 v (by decide) (by decide)
  have h15_23 := fun mem v => hread mem 15 23 64 64 v (by decide) (by decide)
  have h2_31 := fun mem v => hread mem 2 31 8 8 v (by decide) (by decide)
  have h0_31 := fun mem v => hread mem 0 31 16 8 v (by decide) (by decide)
  have h7_31 := fun mem v => hread mem 7 31 64 8 v (by decide) (by decide)
  have h15_31 := fun mem v => hread mem 15 31 64 8 v (by decide) (by decide)
  have h23_31 := fun mem v => hread mem 23 31 64 8 v (by decide) (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, show (136 : BitVec 64) = 136#64 from rfl,
    show (4 : BitVec 5) = 4#5 from rfl,
    show (1 : BitVec 5) = 1#5 from rfl] at h2_0 h2_3 h0_3 h2_7 h0_7 h2_15 h0_15 h7_15
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, show (136 : BitVec 64) = 136#64 from rfl,
    show (4 : BitVec 5) = 4#5 from rfl,
    show (1 : BitVec 5) = 1#5 from rfl] at h2_23 h0_23 h7_23 h15_23 h2_31 h0_31 h7_31 h15_31 h23_31
  refine ⟨?_, ?_, ?_, ?_⟩
  · x86_norm [effect, BitVec.add_zero, BitVec.setWidth_setWidth_of_le]
  · x86_norm [effect, BitVec.add_zero, BitVec.setWidth_setWidth_of_le, h2_0, h2_3, h0_3, h2_7, h0_7,
    h2_15, h0_15, h7_15, h2_23, h0_23, h7_23, h15_23, h2_31, h0_31, h7_31, h15_31, h23_31]
    all_goals (repeat constructor <;> rfl)
  · intro i
    cases i <;> x86_norm [effect]
  · x86_norm [effect, BitVec.add_zero, BitVec.setWidth_setWidth_of_le]

end P256.Proofs.PublicKeyWrapper.Entry.Copy
