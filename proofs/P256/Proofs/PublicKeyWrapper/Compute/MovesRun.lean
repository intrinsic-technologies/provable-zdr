import P256.Proofs.PublicKeyWrapper.Compute.Moves
import P256.Proofs.PublicKeyWrapper.Memory

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Compute

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem prepare_scalar_exact [Bindings] {initial s : RamState} {input : ByteArray}
    {slices : Array Input} {d : Nat}
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    (state : State initial s 344) (outside : ¬ InProgram (returnBoundary initial).rip)
    (rip : s.RIP = 0x101f60) (bound : d < 2^256)
    (limbs : ∀ j < 4, memLoad s.external
      (stackPtr initial - 272 + BitVec.ofNat 64 (8*j)) 64 =
      BitVec.ofNat 64 (d / 2^(64*j))) :
    ∃ t, Advances (returnBoundary initial) 15 s t ∧ State initial t 344 ∧ t.RIP = 0x101fac ∧
      t.regValue .rsi = stackPtr initial - 344 ∧
      t.regValue .rdi = stackPtr initial - 120 ∧
      t.regValue .r15 = stackPtr initial - 120 ∧
      SecretKeyFromBytes.Scalar.Nat256At t (stackPtr initial - 344) d := by
  have pre : MovesPre s := by
    refine ⟨rip, ?_, ?_, ?_⟩
    · intro off ho
      apply state.stack_readable call
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl <;> decide
    · intro off ho
      apply state.stack_writable call _ (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · intro off ho offset len hc
      apply state.stack_code call _ hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨t,run,ready,_,effect,_⟩ := moves_checked (returnBoundary initial) outside _
    (_root_.Crypto.BlockRow.ignore pointMoveRows).checked s
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0x1f60 movesBytes
      (by decide +kernel) (by decide +kernel)) pre
  have writes : WritesWithin (movesEffect s).components #v[workRegion initial] := by
    intro c hc a ha
    simp only [movesEffect, Effect.components, List.map_cons, List.map_nil,
      Write.component, Operand.component, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl
    all_goals try exact ha.elim
    all_goals refine ⟨workRegion initial, by simp, ?_⟩
    · exact work_contains call.stackAvailable.1 (offset := 216) (len := 8) (by decide) (by decide)
        (by simpa only [state.rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd] using ha)
    · exact work_contains call.stackAvailable.1 (offset := 224) (len := 8) (by decide) (by decide)
        (by simpa only [state.rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd] using ha)
    · exact work_contains call.stackAvailable.1 (offset := 232) (len := 8) (by decide) (by decide)
        (by simpa only [state.rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd] using ha)
    · exact work_contains call.stackAvailable.1 (offset := 240) (len := 8) (by decide) (by decide)
        (by simpa only [state.rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd] using ha)
    · exact work_contains call.stackAvailable.1 (offset := 320) (len := 8) (by decide) (by decide)
        (by simpa only [state.rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd] using ha)
    · exact work_contains call.stackAvailable.1 (offset := 328) (len := 8) (by decide) (by decide)
        (by simpa only [state.rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd] using ha)
    · exact work_contains call.stackAvailable.1 (offset := 336) (len := 8) (by decide) (by decide)
        (by simpa only [state.rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd] using ha)
    · exact work_contains call.stackAvailable.1 (offset := 344) (len := 8) (by decide) (by decide)
        (by simpa only [state.rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd] using ha)
  have rsp : stackPtr t = stackPtr initial - 344 :=
    (effect.agrees.read (n := 64) (r := 4) (by simp [movesEffect,Effect.components])).trans state.rsp
  have stateT := state.after_effect call run ready effect.agrees writes rsp
    (by simp [movesEffect,Effect.components]) (by simp [movesEffect,Effect.components])
  have values := effect.writes
  have src : t.regValue .rsi = stackPtr initial - 344 := by
    have h : t.regValue .rsi = stackPtr s+0 := values.2.2.2.1
    simpa only [state.rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd] using h
  have dst : t.regValue .rdi = stackPtr initial - 120 := by
    have h : t.regValue .rdi = stackPtr s+224 := values.2.2.2.2.2.1
    simpa only [state.rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd] using h
  have saved : t.regValue .r15 = stackPtr initial - 120 := by
    have h : t.regValue .r15 = stackPtr s+224 := values.2.2.2.2.1
    simpa only [state.rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd] using h
  refine ⟨t,run,stateT,effect.rip,src,dst,saved,
    SecretKeyFromBytes.Scalar.nat256At_of_memLoad_limbs bound ?_ ?_⟩
  · exact (readable_of_grow (stack_sub_readable call.stackAvailable.1
      (offset := 344) (len := 32) (by decide) (by decide)) stateT.allocated).mem
  · intro j hj
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl
    · have h : memLoad t.external (stackPtr s+0) 64 = memLoad s.external (stackPtr s+72) 64 := values.2.2.2.2.2.2.2.2.2.2.2.2.2
      simpa [state.rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc] using
        h.trans (by simpa [state.rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc] using limbs 0 (by decide))
    · have h : memLoad t.external (stackPtr s+8) 64 = memLoad s.external (stackPtr s+80) 64 := values.2.2.2.2.2.2.2.2.2.2.2.2.1
      simpa [state.rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc] using
        h.trans (by simpa [state.rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc] using limbs 1 (by decide))
    · have h : memLoad t.external (stackPtr s+16) 64 = memLoad s.external (stackPtr s+88) 64 := values.2.2.2.2.2.2.2.2.2.2.2.1
      simpa [state.rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc] using
        h.trans (by simpa [state.rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc] using limbs 2 (by decide))
    · have h : memLoad t.external (stackPtr s+24) 64 = memLoad s.external (stackPtr s+96) 64 := values.2.2.2.2.2.2.2.2.2.2.1
      simpa [state.rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc] using
        h.trans (by simpa [state.rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc] using limbs 3 (by decide))

theorem prepare_scalar [Bindings] {initial s : RamState} {input : ByteArray}
    {slices : Array Input} {d : Nat}
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    (state : State initial s 344) (outside : ¬ InProgram (returnBoundary initial).rip)
    (rip : s.RIP = 0x101f60) (bound : d < 2^256)
    (limbs : ∀ j < 4, memLoad s.external
      (stackPtr initial - 272 + BitVec.ofNat 64 (8*j)) 64 =
      BitVec.ofNat 64 (d / 2^(64*j))) :
    ∃ t, State initial t 344 ∧ t.RIP = 0x101fac ∧
      t.regValue .rsi = stackPtr initial - 344 ∧
      t.regValue .rdi = stackPtr initial - 120 ∧
      t.regValue .r15 = stackPtr initial - 120 ∧
      SecretKeyFromBytes.Scalar.Nat256At t (stackPtr initial - 344) d := by
  obtain ⟨t,_,post⟩ := prepare_scalar_exact call state outside rip bound limbs
  exact ⟨t,post⟩

end P256.Proofs.PublicKeyWrapper.Compute
