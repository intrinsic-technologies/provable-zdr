import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import X86Proofs.Instructions.Dec.Generated.R.Triple
import P256.Proofs.SecretKeyFromBytes.Scalar.Borrow
import P256.Proofs.Common.Field.Operations.Neg.Borrow.Or
import P256.Proofs.Common.EffectCompose.Memory

set_option autoImplicit false

open P256.Proofs.Common.Field (AdvanceTriple)
open P256.Proofs.SecretKeyFromBytes.Scalar
open P256.Proofs.Common.Field.FieldNeg.Instructions (or_r64_r64_effect_step)
open P256.Proofs.Program (boundary_ne_program inProgram_of_textOffset)

namespace P256.Proofs.PublicKeyWrapper.Compute.Tag

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

attribute [local x86_compose] decR64Effect decSpec

private theorem compareDecLocal (p : BitVec 64) (dst : BitVec 5) :
    Effect.Local (σ := Ram) (decR64Effect p dst) := by
  refine ⟨fun t t' h => ?_, fun t t' h => ?_, fun t t' h => ?_, fun t t' h i hi => ?_,
    fun t => ?_⟩
  · simp [decR64Effect]
  · simp [decR64Effect, h.read_reg]
  · simp [decR64Effect]
  · cases i <;> simp_all [decR64Effect, decSpec, Effect.flag, StatusFlagsOutcome.get,
      StatusFlags.get, StatusFlagsOutcome.ofStatusFlags, h.read_reg]
  · simp [decR64Effect, Write.Full, Operand.Full]

attribute [local x86_local] compareDecLocal

def thirdWordBytes : List UInt8 :=
  [0x48,0x89,0x14,0x24,0x48,0x8b,0x14,0x24,0x48,0xff,0xca,0x48,0xc1,0xea,0x3f,0x4c,0x1,0xea,0x4c,0x89,0xee,0x48,0xf7,0xd6,0x48,0x9,0xd6,0x48,0xc1,0xee,0x3f]

def thirdWordEffect (s : RamState) : Effect :=
  let x := (Operand.reg 13 : Operand 64).read s
  let b := (Operand.reg 2 : Operand 64).read s
  let r := ((b - 1) >>> 63) + x
  { rip := 0x101ebd
    writes := [⟨(Operand.mem (stackPtr s) : Operand 64), b⟩,
      ⟨(Operand.reg 2 : Operand 64), r⟩,
      ⟨(Operand.reg 6 : Operand 64), (~~~x ||| r) >>> 63⟩]
    flags := some ⟨none, none, none, none, none, none⟩ }

def publicThirdRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x101e9e (mov_m64_r64_effect_step 0x101e9e 0x48 (by unfold RexWPrefix; decide +kernel) 2 (.sib 4 none 0 .none) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101ea2 (mov_r64_m64_effect_step 0x101ea2 0x48 (by unfold RexWPrefix; decide +kernel) 2 (.sib 4 none 0 .none) (by decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101ea6 (dec_r64_effect_step 0x101ea6 0x48 0xca (by unfold RexWPrefix; decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101ea9 (shr_r64_imm8_effect_step 0x101ea9 0x48 0xea 63 (by unfold RexWPrefix; decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101ead (add_r64_r64_effect_step 0x101ead 0x4c 0xea (by unfold RexWPrefix; decide +kernel) rfl),
   _root_.Crypto.BlockRow.ofStep 0x101eb0 (mov_r64_r64_effect_step 0x101eb0 0x4c 0xee (by unfold RexWPrefix; decide +kernel) rfl),
   _root_.Crypto.BlockRow.ofStep 0x101eb3 (not_r64_effect_step 0x101eb3 0x48 0xd6 (by unfold RexWPrefix; decide +kernel) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x101eb6 (or_r64_r64_effect_step 0x101eb6 0x48 0xd6 (by unfold RexWPrefix; decide +kernel) rfl),
   _root_.Crypto.BlockRow.ofStep 0x101eb9 (shr_r64_imm8_effect_step 0x101eb9 0x48 0xee 63 (by unfold RexWPrefix; decide +kernel) rfl rfl)]

theorem third_word_correct_checked [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode publicThirdRows) :
    _root_.Crypto.TracedBlock decode boundary (BorrowSlotPre 0x101e9e)
      (codeRange 0x101e9e thirdWordBytes) thirdWordEffect 9 := by
  trace_advance_begin (mov_m64_r64_effect_step 0x101e9e 0x48 (by unfold RexWPrefix; decide +kernel) 2 (.sib 4 none 0 .none) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := publicThirdRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case pre =>
    intro s h
    refine ⟨h.rip, ?_, ?_⟩
    · change MemWritable s (stackPtr s + 0#64) 8
      simpa only [BitVec.add_zero] using h.writable
    · change RangeApart (stackPtr s + 0#64) 8 0x101e9e 4
      have ha := h.apart 0x1e9e 4 (by decide +kernel)
      change RangeApart (stackPtr s) 8 (0x101e9e : BitVec 64) 4 at ha
      simpa only [BitVec.add_zero] using ha
  case av =>
    intro s h
    apply h.avoids_code 0x1e9e thirdWordBytes (by decide +kernel)
    intro c hc a len he
    simp only [movM64R64Effect_components, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · cases he
      exact ⟨BitVec.add_zero _, rfl⟩
    · cases he
  case next =>
    intro s h
    exact boundary_ne_program hout (inProgram_of_textOffset 0x1ea2 (by decide +kernel))
  trace_advance_then (mov_r64_m64_effect_step 0x101ea2 0x48 (by unfold RexWPrefix; decide +kernel) 2 (.sib 4 none 0 .none) (by decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := publicThirdRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101e9e thirdWordBytes 4 4
  case mid =>
    intro s t hP hH hO
    refine ⟨LoadPre.of_holds hH (hO true) (by x86_norm) (by x86_addr_obs) ?_, ?_, ?_⟩
    · x86_norm [BitVec.add_zero]
      exact hP.writable.readable
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1ea6 (by decide +kernel))
  trace_advance_then (dec_r64_effect_step 0x101ea6 0x48 0xca (by unfold RexWPrefix; decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := publicThirdRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101e9e thirdWordBytes 8 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1ea9 (by decide +kernel))
  trace_advance_then (shr_r64_imm8_effect_step 0x101ea9 0x48 0xea 63 (by unfold RexWPrefix; decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := publicThirdRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101e9e thirdWordBytes 11 4
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1ead (by decide +kernel))
  trace_advance_then (add_r64_r64_effect_step 0x101ead 0x4c 0xea (by unfold RexWPrefix; decide +kernel) rfl) using (registered _ (List.getElem_mem (l := publicThirdRows) (n := 4) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101e9e thirdWordBytes 15 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1eb0 (by decide +kernel))
  trace_advance_then (mov_r64_r64_effect_step 0x101eb0 0x4c 0xee (by unfold RexWPrefix; decide +kernel) rfl) using (registered _ (List.getElem_mem (l := publicThirdRows) (n := 5) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101e9e thirdWordBytes 18 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1eb3 (by decide +kernel))
  trace_advance_then (not_r64_effect_step 0x101eb3 0x48 0xd6 (by unfold RexWPrefix; decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := publicThirdRows) (n := 6) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101e9e thirdWordBytes 21 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1eb6 (by decide +kernel))
  trace_advance_then (or_r64_r64_effect_step 0x101eb6 0x48 0xd6 (by unfold RexWPrefix; decide +kernel) rfl) using (registered _ (List.getElem_mem (l := publicThirdRows) (n := 7) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101e9e thirdWordBytes 24 3
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1eb9 (by decide +kernel))
  trace_advance_then (shr_r64_imm8_effect_step 0x101eb9 0x48 0xee 63 (by unfold RexWPrefix; decide +kernel) rfl rfl) using (registered _ (List.getElem_mem (l := publicThirdRows) (n := 8) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x101e9e thirdWordBytes 27 4
  case mid =>
    intro s t hP hH hO
    refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
    · apply Effect.Avoids.of_noMem
      simp [Component.Covers]
    · exact boundary_ne_program hout (inProgram_of_textOffset 0x1ebd (by decide +kernel))
  apply _root_.Crypto.TracedBlock.finishWith
  intro s t _ he
  refine ⟨?_, ?_, ?_, ?_⟩
  · rfl
  · x86_norm [thirdWordEffect, stackPtr, BitVec.add_zero]
    repeat' constructor
  · intro i
    cases i <;> x86_norm [thirdWordEffect]
  · x86_norm [thirdWordEffect, stackPtr, BitVec.add_zero]
    rfl

end P256.Proofs.PublicKeyWrapper.Compute.Tag
