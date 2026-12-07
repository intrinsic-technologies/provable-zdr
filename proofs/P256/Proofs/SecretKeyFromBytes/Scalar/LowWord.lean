import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Proofs.SecretKeyFromBytes.Scalar.Common

set_option autoImplicit false

open P256.Proofs.Common.Field (AdvanceTriple)
open P256.Proofs.SecretKeyFromBytes.Scalar (BorrowSlotPre)
open P256.Proofs.Common.Field.FieldNeg.Instructions (or_r64_r64_effect_step)
open P256.Proofs.Common.Field.Instructions (subR64M64Effect_components sub_r64_m64_effect_step)
open P256.Proofs.Common.Instructions (sarR64Effect_components sar_r64_imm8_effect_step)
open P256.Proofs.Program (boundary_ne_program inProgram_of_textOffset)

namespace P256.Proofs.SecretKeyFromBytes.Scalar

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

def lowWordBytes : List UInt8 :=
  [0x48,0xb8,0xaf,0xda,0x9c,0x03,0x3d,0x35,0x46,0x0c,
    0x4c,0x01,0xf8,0x4c,0x89,0xf9,0x48,0xf7,0xd1,
    0x48,0x09,0xc1,0x48,0xc1,0xe9,0x3f]

def lowWordEffect (s : RamState) : Effect :=
  let x := (Operand.reg 15 : Operand 64).read s
  { rip := 0x101b1b
    writes := [⟨(Operand.reg 0 : Operand 64), 0x0c46353d039cdaaf + x⟩,
      ⟨(Operand.reg 1 : Operand 64), (~~~x ||| (0x0c46353d039cdaaf + x)) >>> 63⟩]
    flags := some ⟨none, none, none, none, none, none⟩ }

def lowWordRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x101b01 (mov_r64_imm64_effect_step 0x101b01 0x48 0xb8
    (by unfold RexWPrefix; decide +kernel) (by decide +kernel) 0x0c46353d039cdaaf),
   _root_.Crypto.BlockRow.ofStep 0x101b0b (add_r64_r64_effect_step 0x101b0b 0x4c 0xf8
    (by unfold RexWPrefix; decide +kernel) rfl),
   _root_.Crypto.BlockRow.ofStep 0x101b0e (mov_r64_r64_effect_step 0x101b0e 0x4c 0xf9
    (by unfold RexWPrefix; decide +kernel) rfl),
   _root_.Crypto.BlockRow.ofStep 0x101b11 (not_r64_effect_step 0x101b11 0x48 0xd1
    (by unfold RexWPrefix; decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101b14 (or_r64_r64_effect_step 0x101b14 0x48 0xc1
    (by unfold RexWPrefix; decide +kernel) rfl),
   _root_.Crypto.BlockRow.ofStep 0x101b17 (shr_r64_imm8_effect_step 0x101b17 0x48 0xe9 63
    (by unfold RexWPrefix; decide +kernel) rfl rfl)]

theorem low_word_correct_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode lowWordRows) :
    _root_.Crypto.TracedBlock decode boundary (fun s => s.RIP = 0x101b01)
      (codeRange 0x101b01 lowWordBytes) lowWordEffect 6 := by
  trace_advance_begin (mov_r64_imm64_effect_step 0x101b01 0x48 0xb8
    (by unfold RexWPrefix; decide +kernel) (by decide +kernel) 0x0c46353d039cdaaf) using (registered _ (List.getElem_mem (l := lowWordRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next =>
    intro s h
    exact boundary_ne_program hout (inProgram_of_textOffset 0x1b0b (by decide +kernel))
  trace_advance_then (add_r64_r64_effect_step 0x101b0b 0x4c 0xf8
    (by unfold RexWPrefix; decide +kernel) rfl) using (registered _ (List.getElem_mem (l := lowWordRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101b01 lowWordBytes 10 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1b0e (by decide +kernel))
  trace_advance_then (mov_r64_r64_effect_step 0x101b0e 0x4c 0xf9
    (by unfold RexWPrefix; decide +kernel) rfl) using (registered _ (List.getElem_mem (l := lowWordRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101b01 lowWordBytes 13 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1b11 (by decide +kernel))
  trace_advance_then (not_r64_effect_step 0x101b11 0x48 0xd1
    (by unfold RexWPrefix; decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := lowWordRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101b01 lowWordBytes 16 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1b14 (by decide +kernel))
  trace_advance_then (or_r64_r64_effect_step 0x101b14 0x48 0xc1
    (by unfold RexWPrefix; decide +kernel) rfl) using (registered _ (List.getElem_mem (l := lowWordRows) (n := 4) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101b01 lowWordBytes 19 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1b17 (by decide +kernel))
  trace_advance_then (shr_r64_imm8_effect_step 0x101b17 0x48 0xe9 63
    (by unfold RexWPrefix; decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := lowWordRows) (n := 5) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101b01 lowWordBytes 22 4
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1b1b (by decide +kernel))
  trace_advance_finish [lowWordEffect]

def borrowSetupBytes : List UInt8 :=
  [0x48,0x89,0x0c,0x24,0x48,0x89,0xe0,0x31,0xc9,0x31,0xd2,
    0x48,0x2b,0x14,0x24,0x48,0xc1,0xfa,0x3f]

def borrowSetupEffect (s : RamState) : Effect :=
  { rip := 0x101b2e
    writes := [⟨(Operand.mem (stackPtr s) : Operand 64), (Operand.reg 1 : Operand 64).read s⟩,
      ⟨(Operand.reg 0 : Operand 64), stackPtr s⟩,
      ⟨(Operand.reg 1 : Operand 64), 0⟩,
      ⟨(Operand.reg 2 : Operand 64), (-((Operand.reg 1 : Operand 64).read s)).sshiftRight 63⟩]
    flags := some ⟨none, none, none, none, none, none⟩ }

def borrowRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x101b1b (mov_m64_r64_effect_step 0x101b1b 0x48
    (by unfold RexWPrefix; decide +kernel) 1 (.sib 4 none 0 .none)
    (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101b1f (mov_r64_r64_effect_step 0x101b1f 0x48 0xe0
    (by unfold RexWPrefix; decide +kernel) rfl),
   _root_.Crypto.BlockRow.ofStep 0x101b22 (xor_r32_r32_effect_step 0x101b22 0xc9 rfl),
   _root_.Crypto.BlockRow.ofStep 0x101b24 (xor_r32_r32_effect_step 0x101b24 0xd2 rfl),
   _root_.Crypto.BlockRow.ofStep 0x101b26 (sub_r64_m64_effect_step 0x101b26 0x48
    (by unfold RexWPrefix; decide +kernel) 2 (.sib 4 none 0 .none)
    (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101b2a (sar_r64_imm8_effect_step 0x101b2a 0x48 0xfa 63
    (by unfold RexWPrefix; decide +kernel) rfl rfl)]

theorem borrow_setup_correct_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode borrowRows) :
    _root_.Crypto.TracedBlock decode boundary (BorrowSlotPre 0x101b1b)
      (codeRange 0x101b1b borrowSetupBytes) borrowSetupEffect 6 := by
  trace_advance_begin (mov_m64_r64_effect_step 0x101b1b 0x48
    (by unfold RexWPrefix; decide +kernel) 1 (.sib 4 none 0 .none)
    (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := borrowRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre =>
    intro s h
    refine ⟨h.rip, ?_, ?_⟩
    · change MemWritable s (stackPtr s + 0#64) 8
      simpa only [BitVec.add_zero] using h.writable
    · change RangeApart (stackPtr s + 0#64) 8 0x101b1b 4
      have ha := h.apart 0x1b1b 4 (by decide +kernel)
      change RangeApart (stackPtr s) 8 (0x101b1b : BitVec 64) 4 at ha
      simpa only [BitVec.add_zero] using ha
  case av =>
    intro s h
    apply h.avoids_code 0x1b1b borrowSetupBytes (by decide +kernel)
    intro c hc a len he
    simp only [movM64R64Effect_components, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · cases he
      exact ⟨BitVec.add_zero _, rfl⟩
    · cases he
  case next =>
    intro s h
    exact boundary_ne_program hout (inProgram_of_textOffset 0x1b1f (by decide +kernel))
  trace_advance_then (mov_r64_r64_effect_step 0x101b1f 0x48 0xe0
    (by unfold RexWPrefix; decide +kernel) rfl) using (registered _ (List.getElem_mem (l := borrowRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101b1b borrowSetupBytes 4 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1b22 (by decide +kernel))
  trace_advance_then (xor_r32_r32_effect_step 0x101b22 0xc9 rfl) using (registered _ (List.getElem_mem (l := borrowRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101b1b borrowSetupBytes 7 2
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1b24 (by decide +kernel))
  trace_advance_then (xor_r32_r32_effect_step 0x101b24 0xd2 rfl) using (registered _ (List.getElem_mem (l := borrowRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101b1b borrowSetupBytes 9 2
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1b26 (by decide +kernel))
  trace_advance_then (sub_r64_m64_effect_step 0x101b26 0x48
    (by unfold RexWPrefix; decide +kernel) 2 (.sib 4 none 0 .none)
    (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := borrowRows) (n := 4) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101b1b borrowSetupBytes 11 4
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm [BitVec.add_zero]
      exact hP.writable.readable
    · apply Effect.Avoids.of_noMem
      simp [subR64M64Effect_components, Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1b2a (by decide +kernel))
  trace_advance_then (sar_r64_imm8_effect_step 0x101b2a 0x48 0xfa 63
    (by unfold RexWPrefix; decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := borrowRows) (n := 5) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101b1b borrowSetupBytes 15 4
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [sarR64Effect_components, Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1b2e (by decide +kernel))
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ he
  refine ⟨?_, ?_, ?_, ?_⟩
  · rfl
  · x86_norm [borrowSetupEffect, stackPtr, BitVec.add_zero]
    change (stackPtr s = (Operand.reg 4 : Operand 64).read s ∧
        (Operand.reg 1 : Operand 64).read s = (Operand.reg 1 : Operand 64).read s) ∧
      stackPtr s = (Operand.reg 4 : Operand 64).read s ∧
      (0 : BitVec 64) = (((Operand.reg 1 : Operand 32).read s) ^^^
        ((Operand.reg 1 : Operand 32).read s)).setWidth 64 ∧
      (-((Operand.reg 1 : Operand 64).read s)).sshiftRight 63 =
        ((((Operand.reg 2 : Operand 32).read s ^^^ (Operand.reg 2 : Operand 32).read s).setWidth 64) -
          ((Operand.reg 1 : Operand 64).read s)).sshiftRight 63
    simp [BitVec.xor_self, BitVec.zero_sub, stackPtr, Operand.read_reg64]
  · intro i
    cases i <;> x86_norm [borrowSetupEffect]
  · x86_norm [borrowSetupEffect, stackPtr, BitVec.add_zero]
    rfl

end P256.Proofs.SecretKeyFromBytes.Scalar
