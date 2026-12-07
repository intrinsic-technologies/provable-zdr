import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Proofs.SecretKeyFromBytes.Scalar.Borrow
import P256.Proofs.Common.EffectCompose.Memory

set_option autoImplicit false

open P256.Proofs.Common.Field (AdvanceTriple)
open P256.Proofs.Program (boundary_ne_program inProgram_of_textOffset)

namespace P256.Proofs.SecretKeyFromBytes.Scalar

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

structure LoadPre (s : RamState) : Prop where
  rip : s.RIP = 0x101aed
  readable : ∀ off ∈ ([40,48,56,64] : List (BitVec 64)), MemReadable s (stackPtr s + off) 8

def loadBytesCode : List UInt8 :=
  [0x4c,0x8b,0x7c,0x24,0x28,0x4c,0x8b,0x64,0x24,0x30,0x4c,0x8b,0x6c,0x24,0x38,0x48,0x8b,0x6c,0x24,0x40]

def loadEffect (s : RamState) : Effect :=
  { rip := 0x101b01
    writes := [⟨(.reg 15 : Operand 64), (Operand.mem (stackPtr s + 40) : Operand 64).read s⟩,
      ⟨(.reg 12 : Operand 64), (Operand.mem (stackPtr s + 48) : Operand 64).read s⟩,
      ⟨(.reg 13 : Operand 64), (Operand.mem (stackPtr s + 56) : Operand 64).read s⟩,
      ⟨(.reg 5 : Operand 64), (Operand.mem (stackPtr s + 64) : Operand 64).read s⟩] }

def loadRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x101aed (mov_r64_m64_effect_step 0x101aed 0x4c (by simp [RexWPrefix])
    7 (.sib 4 none 0 (.d8 40)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101af2 (mov_r64_m64_effect_step 0x101af2 0x4c (by simp [RexWPrefix])
    4 (.sib 4 none 0 (.d8 48)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101af7 (mov_r64_m64_effect_step 0x101af7 0x4c (by simp [RexWPrefix])
    5 (.sib 4 none 0 (.d8 56)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101afc (mov_r64_m64_effect_step 0x101afc 0x48 (by simp [RexWPrefix])
    5 (.sib 4 none 0 (.d8 64)) (by decide +kernel) rfl rfl)]

theorem scalar_load_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode loadRows) :
    _root_.Crypto.TracedBlock decode boundary LoadPre (codeRange 0x101aed loadBytesCode) loadEffect 4 := by
  trace_advance_begin (mov_r64_m64_effect_step 0x101aed 0x4c (by simp [RexWPrefix])
    7 (.sib 4 none 0 (.d8 40)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := loadRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre =>
    intro s h
    exact ⟨h.rip, h.readable 40 (by simp)⟩
  case next =>
    intro s h
    exact boundary_ne_program outside (inProgram_of_textOffset 0x1af2 (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x101af2 0x4c (by simp [RexWPrefix])
    4 (.sib 4 none 0 (.d8 48)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := loadRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101aed loadBytesCode 5 5
  case mid =>
    intro s t hP hH hO
    refine ⟨X86Proofs.LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.readable 48 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1af7 (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x101af7 0x4c (by simp [RexWPrefix])
    5 (.sib 4 none 0 (.d8 56)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := loadRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101aed loadBytesCode 10 5
  case mid =>
    intro s t hP hH hO
    refine ⟨X86Proofs.LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.readable 56 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1afc (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x101afc 0x48 (by simp [RexWPrefix])
    5 (.sib 4 none 0 (.d8 64)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := loadRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101aed loadBytesCode 15 5
  case mid =>
    intro s t hP hH hO
    refine ⟨X86Proofs.LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.readable 64 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1b01 (by decide))
  trace_advance_finish [loadEffect, stackPtr, Operand.read_reg64]

end P256.Proofs.SecretKeyFromBytes.Scalar
