import ProvableZdr.Mallocng.AllocSlot.MapSizeHead
import X86Proofs.Refine.Lemma.Norm

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word)
set_option maxRecDepth 10000

/-- Comparing the individual rounded size with the nominal slot. A short
mapping goes directly to the singleton assignment at block 64. -/
theorem b61_individual (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    let bytes := mapRound (word v 7) 20
    ∃ w, (((blk 61 Fn.alloc_slot.b61 v m s).blockStep image = .next (blk 64 Fn.alloc_slot.b64 w m s) ∧
        bytes.toNat < (word v 13 + 16).toNat) ∨
      (blk 61 Fn.alloc_slot.b61 v m s).blockStep image = .next (blk 62 Fn.alloc_slot.b62 w m s)) ∧
      word w 0 = bytes ∧ word w 10 = word v 10 ∧ word w 3 = word v 3 ∧ MapPlanKeeps v w := by
  intro bytes
  have out := Fn.alloc_slot.b61_eval image.code m place_alloc_slot v
  split at out
  · next test =>
    refine ⟨?_, .inl ⟨?step, ?short⟩, ?size, ?group, ?count, ?keep⟩
    case step => rw [Thread.blockStep_enter func_alloc_slot, out]; exact mapLocal foundPlan64 _ _ _ _
    case short =>
      rw [Refine.cmpSpec_CF, decide_eq_true_eq] at test
      simpa only [bytes, ← singleMapRound, word] using test
    case size => exact (BitVec.setWidth_eq _).trans (singleMapRound (word v 7))
    case group => rfl
    case count => rfl
    case keep => rfl
  · refine ⟨?_, .inr ?step, ?size, ?group, ?count, ?keep⟩
    case step => rw [Thread.blockStep_enter func_alloc_slot, out]; exact mapLocal foundPlan62 _ _ _ _
    case size => exact (BitVec.setWidth_eq _).trans (singleMapRound (word v 7))
    case group => rfl
    case count => rfl
    case keep => rfl

/-- Only candidates of at least four pages pass the second size test to
block 63. All other candidates keep the full group mapping. -/
theorem b62_fourPages (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, ((blk 62 Fn.alloc_slot.b62 v m s).blockStep image = .next (blk 65 Fn.alloc_slot.b65 w m s) ∨
      ((blk 62 Fn.alloc_slot.b62 v m s).blockStep image = .next (blk 63 Fn.alloc_slot.b63 w m s) ∧
        16384 ≤ (word v 0).toNat)) ∧
      word w 0 = word v 0 ∧ word w 10 = word v 10 ∧ word w 3 = word v 3 ∧ MapPlanKeeps v w := by
  have out := Fn.alloc_slot.b62_eval image.code m place_alloc_slot v
  split at out
  · refine ⟨?_, .inl ?step, ?size, ?group, ?count, ?keep⟩
    case step => rw [Thread.blockStep_enter func_alloc_slot, out]; exact mapLocal foundPlan65 _ _ _ _
    case size => rfl
    case group => rfl
    case count => rfl
    case keep => rfl
  · next test =>
    refine ⟨?_, .inr ⟨?step, ?large⟩, ?size, ?group, ?count, ?keep⟩
    case step => rw [Thread.blockStep_enter func_alloc_slot, out]; exact mapLocal foundPlan63 _ _ _ _
    case large =>
      change ¬ ((cmpSpec (word v 0) 16383).CF || (cmpSpec (word v 0) 16383).ZF) = true at test
      rw [Bool.or_eq_true,Refine.cmpSpec_CF,cmpSpec_ZF,decide_eq_true_eq,beq_iff_eq] at test
      apply Classical.byContradiction
      intro h
      apply test
      by_cases lt : (word v 0).toNat < 16383
      · exact .inl lt
      · exact .inr (BitVec.eq_of_toNat_eq (show (word v 0).toNat = 16383 by omega))
    case size => rfl
    case group => rfl
    case count => rfl
    case keep => rfl

theorem b63_usageTest (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, ((blk 63 Fn.alloc_slot.b63 v m s).blockStep image = .next (blk 65 Fn.alloc_slot.b65 w m s) ∨
      (blk 63 Fn.alloc_slot.b63 v m s).blockStep image = .next (blk 64 Fn.alloc_slot.b64 w m s)) ∧
      word w 0 = word v 0 ∧ word w 10 = word v 10 ∧ word w 3 = word v 3 ∧ MapPlanKeeps v w := by
  have out := Fn.alloc_slot.b63_eval image.code m place_alloc_slot v
  split at out
  · refine ⟨?_, .inl ?step, ?size, ?group, ?count, ?keep⟩
    case step => rw [Thread.blockStep_enter func_alloc_slot, out]; exact mapLocal foundPlan65 _ _ _ _
    case size => rfl
    case group => rfl
    case count => rfl
    case keep => rfl
  · refine ⟨?_, .inr ?step, ?size, ?group, ?count, ?keep⟩
    case step => rw [Thread.blockStep_enter func_alloc_slot, out]; exact mapLocal foundPlan64 _ _ _ _
    case size => rfl
    case group => rfl
    case count => rfl
    case keep => rfl

theorem b64_oneSlot (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (blk 64 Fn.alloc_slot.b64 v m s).blockStep image = .next (blk 65 Fn.alloc_slot.b65 w m s) ∧
      word w 10 = word v 0 ∧ word w 3 = 1 ∧ MapPlanKeeps v w := by
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b64_eval]
  refine ⟨?_, ?step, ?size, ?count, ?keep⟩
  case step => exact mapLocal foundPlan65 _ _ _ _
  case size => exact BitVec.setWidth_eq _
  case count => rfl
  case keep => rfl

end ProvableZdr.Mallocng.AllocSlot
