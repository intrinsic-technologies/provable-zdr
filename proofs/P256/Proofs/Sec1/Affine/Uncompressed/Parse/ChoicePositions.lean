import P256.Proofs.Sec1.Affine.Uncompressed.Parse.ChoiceCall
import P256.Proofs.Program.ScalarFrame.Call

set_option autoImplicit false
namespace P256.Proofs.Sec1.Affine.Uncompressed.Parse.Choice
open P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.Program.ScalarFrame
open P256.Proofs.SecretKeyFromBytes
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

/-- Locate the validity helper's one-byte temporary and return slot within its
caller's frame. The affine decoder and serializer use different stack depths. -/
theorem positionsWithin [Bindings] {s t : RamState} {boundary : ReturnBoundary} {entry : BitVec 64} {input output reserve depth : Nat} {reg : Syntax.Reg}
    (pre : CalleePre s boundary entry input output reserve reg)
    (state : FrameState s t output reserve (BitVec.ofNat 64 depth))
    (saved : 48 ≤ depth) (fits : depth+9 ≤ reserve) (aligned : (depth+8)%8 = 0)
    (offset : Nat) (disp : BitVec 32) (bound : offset+5 < 118431)
    (encoded : Extracted.textBytes.toListFrom offset 5 = encodeCallRel32 disp)
    (target : branchTarget (Extracted.textAddress+BitVec.ofNat 64 offset) 5 (disp.signExtend 64) = 0x119070)
    (rip : t.RIP = Extracted.textAddress+BitVec.ofNat 64 offset) :
    ∃ v, Advances boundary 1 t v ∧ stackPtr v = stackPtr s-BitVec.ofNat 64 (depth+8) ∧
      stackTop v = Extracted.textAddress+BitVec.ofNat 64 offset+5 ∧ ChoicePositions boundary v := by
  let pc := Extracted.textAddress+BitVec.ofNat 64 offset
  have resume : InProgram (pc+5) := by
    have p := inProgram_of_textOffset (offset+5) bound
    simp only [BitVec.ofNat_add] at p
    show InProgram (Extracted.textAddress+BitVec.ofNat 64 offset+5)
    rw [BitVec.add_assoc]
    exact p
  obtain ⟨v,one,ready,held⟩ := scalar_call pre (frameOffset := depth) (by omega) aligned
    state offset disp (by omega) encoded (by rw [target]; decide)
    (by rw [target]; exact inProgram_of_textOffset 0x19070 (by decide)) rip
  have pushed := state.after_call pre (frameOffset := depth) (by omega) saved ready held
  have sp : stackPtr v = stackPtr s-BitVec.ofNat 64 (depth+8) := pushed.rsp
  have word : stackTop v = pc+5 := (callEffect_stack held).1
  have nextSlot : BitVec.ofNat 64 (depth+8) + 1 = BitVec.ofNat 64 (depth+9) := by
    simp only [BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  have cp : ChoicePre v := by
    refine ⟨held.rip.trans target, ?_, ?_, by rw [word]; exact inProgram_low resume, ?_⟩
    · rw [sp,BitVec.sub_sub,nextSlot]
      exact writable_of_grow
        (stack_sub_writable pre.stack (fun a ha ht => pre.avoids _ (by simp) a ha (.inr ht))
          (offset := depth+9) (len := 1) fits (by omega) (by decide)
          (by have := Nat.mod_lt (stackPtr s-BitVec.ofNat 64 (depth+9)).toNat (by decide : 0 < 4096); omega)) pushed.allocated
    · rw [sp]
      exact readable_of_grow (stack_sub_readable pre.stack (offset := depth+8) (by omega) (by omega)) pushed.allocated
    · rw [sp,BitVec.sub_sub,nextSlot]
      intro i hi j hj eq
      apply pre.avoids (Stack.region s reserve) (by simp) _
        (stack_contains pre (offset := depth+9) (len := 1) fits (by omega) ⟨i,hi,rfl⟩)
      left
      change stackPtr s - BitVec.ofNat 64 (depth+9) + BitVec.ofNat 64 i = _ at eq
      rw [eq]
      have loc := inProgram_of_textOffset (0x19070+j) (by omega)
      simpa only [BitVec.ofNat_add,← BitVec.add_assoc,Extracted.textAddress,BitVec.reduceAdd,BitVec.ofNat_eq_ofNat] using loc
  obtain ⟨_,marks,_⟩ := choice_correct_exact (boundary := boundary) ready (choice_code_loaded pushed.loaded) cp (by
    intro q hq
    apply boundary_ne_program pre.outerBoundary
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact inProgram_of_textOffset 0x19074 (by decide)
    · exact inProgram_of_textOffset 0x19078 (by decide)
    · exact inProgram_of_textOffset 0x1907c (by decide)
    · exact inProgram_of_textOffset 0x19080 (by decide)
    · rwa [word])
  exact ⟨v,one,sp,word,marks⟩

end P256.Proofs.Sec1.Affine.Uncompressed.Parse.Choice
