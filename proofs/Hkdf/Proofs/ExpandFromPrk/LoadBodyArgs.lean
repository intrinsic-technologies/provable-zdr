import Hkdf.Proofs.Common.Field.Operations.Run.Trace
import Hkdf.Proofs.ExpandFromPrk.HashSteps
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Lea.Triple

set_option autoImplicit false
namespace Hkdf.Proofs.ExpandFromPrk
open Hkdf.Spec.Program Hkdf.Proofs.Common.Machine
open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common.Field (AdvanceTriple)

def bodyBytes : List UInt8 := [0x48,0x8d,0xbc,0x24,0xb8,0,0,0,
  0x4c,0x89,0xe6,0x4c,0x89,0xfa,0x48,0x8b,0x4c,0x24,0x58,0x4c,0x8b,0x44,0x24,0x60]

structure LoadArgsPre (s : RamState) : Prop where
  rip : s.RIP = 0x200013e4
  readable : ∀ i ∈ ([88,96] : List Nat), MemReadable s (rspOf s + BitVec.ofNat 64 i) 8

def loadArgsEffect (s : RamState) : Effect where
  rip := 0x200013fc
  writes := [⟨(.reg 7 : Operand 64),rspOf s + 184⟩, ⟨(.reg 6 : Operand 64),s.regValue .r12⟩,
    ⟨(.reg 2 : Operand 64),s.regValue .r15⟩, ⟨(.reg 1 : Operand 64), memLoad s.external (rspOf s + 88) 64⟩,
    ⟨(.reg 8 : Operand 64),memLoad s.external (rspOf s + 96) 64⟩]

def loadBodyArgsRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x200013e4 (lea_r64_effect_step 0x200013e4 0x48 (by simp [RexWPrefix]) 7
    (.sib 4 none 0 (.d32 184)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x200013ec (mov_r64_r64_effect_step 0x200013ec 0x4c 0xe6 (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x200013ef (mov_r64_r64_effect_step 0x200013ef 0x4c 0xfa (by simp [RexWPrefix]) rfl),
   _root_.Crypto.BlockRow.ofStep 0x200013f2 (mov_r64_m64_effect_step 0x200013f2 0x48 (by simp [RexWPrefix]) 1
    (.sib 4 none 0 (.d8 88)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x200013f7 (mov_r64_m64_effect_step 0x200013f7 0x4c (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 96)) (by decide +kernel) rfl rfl)]

theorem loadBodyArgs_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode loadBodyArgsRows) :
    _root_.Crypto.TracedBlock decode boundary LoadArgsPre (codeRange 0x200013e4 bodyBytes) loadArgsEffect 5 := by
  trace_advance_begin (lea_r64_effect_step 0x200013e4 0x48 (by simp [RexWPrefix]) 7
    (.sib 4 none 0 (.d32 184)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := loadBodyArgsRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next => intro s hp; exact boundary_ne_program outside (inProgram_of_textOffset 0x13ec (by decide))
  trace_advance_then (mov_r64_r64_effect_step 0x200013ec 0x4c 0xe6 (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := loadBodyArgsRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x200013e4 bodyBytes 8 3
  case mid => hash_reg 0x13ef, outside
  trace_advance_then (mov_r64_r64_effect_step 0x200013ef 0x4c 0xfa (by simp [RexWPrefix]) rfl) using (registered _ (List.getElem_mem (l := loadBodyArgsRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x200013e4 bodyBytes 11 3
  case mid => hash_reg 0x13f2, outside
  trace_advance_then (mov_r64_m64_effect_step 0x200013f2 0x48 (by simp [RexWPrefix]) 1
    (.sib 4 none 0 (.d8 88)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := loadBodyArgsRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x200013e4 bodyBytes 14 5
  case mid => hash_load 88, 0x13f7, outside
  trace_advance_then (mov_r64_m64_effect_step 0x200013f7 0x4c (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 96)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := loadBodyArgsRows) (n := 4) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x200013e4 bodyBytes 19 5
  case mid => hash_load 96, 0x13fc, outside
  trace_advance_finish [loadArgsEffect, State.regValue]

end Hkdf.Proofs.ExpandFromPrk
