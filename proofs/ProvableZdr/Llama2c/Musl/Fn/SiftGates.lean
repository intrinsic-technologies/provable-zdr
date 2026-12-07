import ProvableZdr.Llama2c.Musl.Fn.Sift

namespace ProvableZdr.Llama2c.Sift

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

private theorem order_test (x : BitVec 32) :
    ((cmpSpec x 1).ZF || (cmpSpec x 1).SF != (cmpSpec x 1).OF) = decide (x.toInt ≤ 1) := by
  rw [cmpSpec_ZF, Refine.cmpSpec_lt]
  by_cases eq : x = 1
  · subst x; decide
  · have one : (1 : BitVec 32).toInt = 1 := by decide
    have ne : x.toInt ≠ 1 := fun h => eq (BitVec.toInt_inj.mp (h.trans one.symm))
    simp only [beq_eq_false_iff_ne.mpr eq, Bool.false_or, one]
    by_cases lt : x.toInt < 1
    · simp [lt, Int.le_of_lt lt]
    · have gt : ¬ x.toInt ≤ 1 := by omega
      simp [lt, gt]

/-- The signed order test exits to the call of cycle on both leaf orders. -/
theorem guard (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ u, (block 6 Fn.sift.b6 v m s).blockStep image = .next
      (if ((word v 3).setWidth 32).toInt ≤ 1 then block 11 Fn.sift.b11 u m s
       else block 7 Fn.sift.b7 u m s) ∧ Keep v u ∧ u[22] = v[22] := by
  rw [Thread.blockStep_enter lookup, Fn.sift.b6_eval]
  unfold word
  rw [order_test]
  by_cases leaf : ((v[3].get 64).setWidth 32).toInt ≤ 1
  all_goals
    simp only [leaf, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
      Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.sift.ir, Table.reduceGet?,
      Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_, rfl, Keep.refl _, rfl⟩

/-- After comparing root with left, a negative result skips the root/right comparison.
After comparing root with right, a nonnegative result exits directly to cycle. -/
theorem rootResult (first : Bool) (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ u, (if first then block 8 Fn.sift.b8 v m s else block 10 Fn.sift.b10 v m s).blockStep image =
      .next (if ((word v 0).setWidth 32).msb then block 2 Fn.sift.b2 u m s
        else if first then block 9 Fn.sift.b9 u m s else block 11 Fn.sift.b11 u m s) ∧
      Keep v u ∧ u[22] = v[22] := by
  cases first <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    rw [Thread.blockStep_enter lookup]
    first | rw [Fn.sift.b8_eval] | rw [Fn.sift.b10_eval]
    unfold word
    rw [Refine.testFlags_SF, BitVec.and_self]
    cases sign : ((v[0].get 64).setWidth 32).msb <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Thread.transfer_jump_local,
        Thread.enter_of_func lookup, Fn.sift.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some] <;>
      exact ⟨_, rfl, Keep.refl _, rfl⟩

end ProvableZdr.Llama2c.Sift
