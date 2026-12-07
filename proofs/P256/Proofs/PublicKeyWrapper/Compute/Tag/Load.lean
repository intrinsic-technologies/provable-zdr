import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Proofs.SecretKeyFromBytes.Scalar.Borrow
import P256.Proofs.Common.EffectCompose.Memory

set_option autoImplicit false

open P256.Proofs.Common.Field (AdvanceTriple)
open P256.Proofs.Program (boundary_ne_program inProgram_of_textOffset)

namespace P256.Proofs.PublicKeyWrapper.Compute.Tag

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

structure LoadPre (s : RamState) : Prop where
  rip : s.RIP = 0x101e34
  readable : ∀ off ∈ ([168,176,184,192] : List (BitVec 64)), MemReadable s (stackPtr s + off) 8

def loadBytesCode : List UInt8 :=
  [0x4c,0x8b,0xbc,0x24,0xa8,0x0,0x0,0x0,0x4c,0x8b,0xa4,0x24,0xb0,0x0,0x0,0x0,0x4c,0x8b,0xac,0x24,0xb8,0x0,0x0,0x0,0x48,0x8b,0xac,0x24,0xc0,0x0,0x0,0x0]

def loadEffect (s : RamState) : Effect :=
  { rip := 0x101e54
    writes := [⟨(.reg 15 : Operand 64), (Operand.mem (stackPtr s + 168) : Operand 64).read s⟩,
      ⟨(.reg 12 : Operand 64), (Operand.mem (stackPtr s + 176) : Operand 64).read s⟩,
      ⟨(.reg 13 : Operand 64), (Operand.mem (stackPtr s + 184) : Operand 64).read s⟩,
      ⟨(.reg 5 : Operand 64), (Operand.mem (stackPtr s + 192) : Operand 64).read s⟩] }

def publicLoadRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x101e34 (mov_r64_m64_effect_step 0x101e34 0x4c (by simp [RexWPrefix])
    7 (.sib 4 none 0 (.d32 168)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101e3c (mov_r64_m64_effect_step 0x101e3c 0x4c (by simp [RexWPrefix])
    4 (.sib 4 none 0 (.d32 176)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101e44 (mov_r64_m64_effect_step 0x101e44 0x4c (by simp [RexWPrefix])
    5 (.sib 4 none 0 (.d32 184)) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101e4c (mov_r64_m64_effect_step 0x101e4c 0x48 (by simp [RexWPrefix])
    5 (.sib 4 none 0 (.d32 192)) (by decide +kernel) rfl rfl)]

theorem scalar_load_checked [Bindings] (boundary : ReturnBoundary) (outside : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode publicLoadRows) :
    _root_.Crypto.TracedBlock decode boundary LoadPre (codeRange 0x101e34 loadBytesCode) loadEffect 4 := by
  trace_advance_begin (mov_r64_m64_effect_step 0x101e34 0x4c (by simp [RexWPrefix])
    7 (.sib 4 none 0 (.d32 168)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := publicLoadRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre =>
    intro s h
    exact ⟨h.rip, h.readable 168 (by simp)⟩
  case next =>
    intro s h
    exact boundary_ne_program outside (inProgram_of_textOffset 0x1e3c (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x101e3c 0x4c (by simp [RexWPrefix])
    4 (.sib 4 none 0 (.d32 176)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := publicLoadRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101e34 loadBytesCode 8 8
  case mid =>
    intro s t hP hH hO
    refine ⟨X86Proofs.LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.readable 176 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1e44 (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x101e44 0x4c (by simp [RexWPrefix])
    5 (.sib 4 none 0 (.d32 184)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := publicLoadRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101e34 loadBytesCode 16 8
  case mid =>
    intro s t hP hH hO
    refine ⟨X86Proofs.LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.readable 184 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1e4c (by decide))
  trace_advance_then (mov_r64_m64_effect_step 0x101e4c 0x48 (by simp [RexWPrefix])
    5 (.sib 4 none 0 (.d32 192)) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := publicLoadRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101e34 loadBytesCode 24 8
  case mid =>
    intro s t hP hH hO
    refine ⟨X86Proofs.LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm [stackPtr]
      exact hP.readable 192 (by simp)
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1e54 (by decide))
  trace_advance_finish [loadEffect, stackPtr, Operand.read_reg64]

end P256.Proofs.PublicKeyWrapper.Compute.Tag
