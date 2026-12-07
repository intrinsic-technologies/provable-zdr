import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Proofs.SecretKeyFromBytes.Scalar.Borrow
import P256.Proofs.Common.Field.Operations.Neg.Borrow.Or
import P256.Proofs.Common.EffectCompose.Memory

set_option autoImplicit false

open P256.Proofs.Common.Field (AdvanceTriple)
open P256.Proofs.SecretKeyFromBytes.Scalar (BorrowSlotPre)
open P256.Proofs.Common.Field.FieldNeg.Instructions (or_r64_r64_effect_step)
open P256.Proofs.Common.Field.Instructions (subR64M64Effect_components sub_r64_m64_effect_step)
open P256.Proofs.Common.Instructions (sarR64Effect_components sar_r64_imm8_effect_step)
open P256.Proofs.Program (boundary_ne_program inProgram_of_textOffset)

namespace P256.Proofs.SecretKeyFromBytes.Scalar

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

def highWordBytes : List UInt8 :=
  [0x48,0x89,0x34,0x24,0x48,0x2b,0xc,0x24,0x48,0xc1,0xf9,0x3f,0x48,0x89,0xea,0x48,0xf7,0xd2,0x48,0xbe,0x0,0x0,0x0,0x0,0x1,0x0,0x0,0x0,0x48,0x1,0xee,0x48,0x1,0xce,0x48,0x9,0xd6,0x48,0xc1,0xee,0x3f]

def highWordEffect (s : RamState) : Effect :=
  let x := (Operand.reg 5 : Operand 64).read s
  let c := ((Operand.reg 1 : Operand 64).read s - (Operand.reg 6 : Operand 64).read s).sshiftRight 63
  { rip := 0x101b93
    writes := [⟨(Operand.mem (stackPtr s) : Operand 64), (Operand.reg 6 : Operand 64).read s⟩,
      ⟨(Operand.reg 1 : Operand 64), c⟩,
      ⟨(Operand.reg 2 : Operand 64), ~~~x⟩,
      ⟨(Operand.reg 6 : Operand 64), (0x100000000 + x + c ||| ~~~x) >>> 63⟩]
    flags := some ⟨none, none, none, none, none, none⟩ }

def highRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x101b6a (mov_m64_r64_effect_step 0x101b6a 0x48 (by unfold RexWPrefix; decide +kernel) 6 (.sib 4 none 0 .none) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101b6e (sub_r64_m64_effect_step 0x101b6e 0x48 (by unfold RexWPrefix; decide +kernel) 1 (.sib 4 none 0 .none) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101b72 (sar_r64_imm8_effect_step 0x101b72 0x48 0xf9 63 (by unfold RexWPrefix; decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101b76 (mov_r64_r64_effect_step 0x101b76 0x48 0xea (by unfold RexWPrefix; decide +kernel) rfl),
   _root_.Crypto.BlockRow.ofStep 0x101b79 (not_r64_effect_step 0x101b79 0x48 0xd2 (by unfold RexWPrefix; decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101b7c (mov_r64_imm64_effect_step 0x101b7c 0x48 0xbe (by unfold RexWPrefix; decide +kernel) (by decide +kernel) 0x100000000),
   _root_.Crypto.BlockRow.ofStep 0x101b86 (add_r64_r64_effect_step 0x101b86 0x48 0xee (by unfold RexWPrefix; decide +kernel) rfl),
   _root_.Crypto.BlockRow.ofStep 0x101b89 (add_r64_r64_effect_step 0x101b89 0x48 0xce (by unfold RexWPrefix; decide +kernel) rfl),
   _root_.Crypto.BlockRow.ofStep 0x101b8c (or_r64_r64_effect_step 0x101b8c 0x48 0xd6 (by unfold RexWPrefix; decide +kernel) rfl),
   _root_.Crypto.BlockRow.ofStep 0x101b8f (shr_r64_imm8_effect_step 0x101b8f 0x48 0xee 63 (by unfold RexWPrefix; decide +kernel) rfl rfl)]

theorem high_word_correct_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode highRows) :
    _root_.Crypto.TracedBlock decode boundary (BorrowSlotPre 0x101b6a)
      (codeRange 0x101b6a highWordBytes) highWordEffect 10 := by
  trace_advance_begin (mov_m64_r64_effect_step 0x101b6a 0x48 (by unfold RexWPrefix; decide +kernel) 6 (.sib 4 none 0 .none) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := highRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre =>
    intro s h
    refine ⟨h.rip, ?_, ?_⟩
    · change MemWritable s (stackPtr s + 0#64) 8
      simpa only [BitVec.add_zero] using h.writable
    · change RangeApart (stackPtr s + 0#64) 8 0x101b6a 4
      have ha := h.apart 0x1b6a 4 (by decide +kernel)
      change RangeApart (stackPtr s) 8 (0x101b6a : BitVec 64) 4 at ha
      simpa only [BitVec.add_zero] using ha
  case av =>
    intro s h
    apply h.avoids_code 0x1b6a highWordBytes (by decide +kernel)
    intro c hc a len he
    simp only [movM64R64Effect_components, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · cases he
      exact ⟨BitVec.add_zero _, rfl⟩
    · cases he
  case next =>
    intro s h
    exact boundary_ne_program hout (inProgram_of_textOffset 0x1b6e (by decide +kernel))
  trace_advance_then (sub_r64_m64_effect_step 0x101b6e 0x48 (by unfold RexWPrefix; decide +kernel) 1 (.sib 4 none 0 .none) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := highRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101b6a highWordBytes 4 4
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm [BitVec.add_zero]
      exact hP.writable.readable
    · apply Effect.Avoids.of_noMem
      simp [subR64M64Effect_components, Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1b72 (by decide +kernel))
  trace_advance_then (sar_r64_imm8_effect_step 0x101b72 0x48 0xf9 63 (by unfold RexWPrefix; decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := highRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101b6a highWordBytes 8 4
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [sarR64Effect_components , Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1b76 (by decide +kernel))
  trace_advance_then (mov_r64_r64_effect_step 0x101b76 0x48 0xea (by unfold RexWPrefix; decide +kernel) rfl) using (registered _ (List.getElem_mem (l := highRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101b6a highWordBytes 12 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1b79 (by decide +kernel))
  trace_advance_then (not_r64_effect_step 0x101b79 0x48 0xd2 (by unfold RexWPrefix; decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := highRows) (n := 4) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101b6a highWordBytes 15 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1b7c (by decide +kernel))
  trace_advance_then (mov_r64_imm64_effect_step 0x101b7c 0x48 0xbe (by unfold RexWPrefix; decide +kernel) (by decide +kernel) 0x100000000) using (registered _ (List.getElem_mem (l := highRows) (n := 5) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101b6a highWordBytes 18 10
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1b86 (by decide +kernel))
  trace_advance_then (add_r64_r64_effect_step 0x101b86 0x48 0xee (by unfold RexWPrefix; decide +kernel) rfl) using (registered _ (List.getElem_mem (l := highRows) (n := 6) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101b6a highWordBytes 28 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1b89 (by decide +kernel))
  trace_advance_then (add_r64_r64_effect_step 0x101b89 0x48 0xce (by unfold RexWPrefix; decide +kernel) rfl) using (registered _ (List.getElem_mem (l := highRows) (n := 7) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101b6a highWordBytes 31 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1b8c (by decide +kernel))
  trace_advance_then (or_r64_r64_effect_step 0x101b8c 0x48 0xd6 (by unfold RexWPrefix; decide +kernel) rfl) using (registered _ (List.getElem_mem (l := highRows) (n := 8) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101b6a highWordBytes 34 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1b8f (by decide +kernel))
  trace_advance_then (shr_r64_imm8_effect_step 0x101b8f 0x48 0xee 63 (by unfold RexWPrefix; decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := highRows) (n := 9) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101b6a highWordBytes 37 4
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1b93 (by decide +kernel))
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ he
  refine ⟨?_, ?_, ?_, ?_⟩
  · rfl
  · x86_norm [highWordEffect, stackPtr, BitVec.add_zero]
    repeat' constructor
  · intro i
    cases i <;> x86_norm [highWordEffect]
  · x86_norm [highWordEffect, stackPtr, BitVec.add_zero]
    rfl

end P256.Proofs.SecretKeyFromBytes.Scalar
