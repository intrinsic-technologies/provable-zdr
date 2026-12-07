import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointCharged
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptGap

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86Proofs LinuxUser LinuxUserProofs.VM Composition Concrete Llama2c.Main.BuildTokenizerSampler Mallocng

private theorem timerWord {a b : KernelData} (times : TimersExpired a b) (p : BitVec 64) :
    memLoad b p 64 = memLoad a p 64 := by
  induction times with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

/-- The first physical FILE pop closes all previously reached public entries,
    including the scheduling aliases at the malloc wrapper. -/
theorem checkpointClosedAtPop {l entry start outer now x d}
    (path : CallLegs.AllocatorInterior l Img.instrs entry start outer now x)
    (ordinary : CallLegs.OrdinaryTravel.NoEntry l [] entry)
    (classify : ∀ {p z}, CallLegs.AllocatorInterior l Img.instrs entry start outer p z →
      publicAt l p → Mallocng.ScratchDepth.Interior.WrapperEntry l entry p)
    (root : poppedAt l entry (now ++ [d])) : heapCallsClosed l (now ++ [d]) := by
  have span : entry <+: now := by
    clear root
    induction path with
    | entryState => exact List.prefix_refl _
    | step _ _ _ ih => exact ih.trans (List.prefix_append _ _)
  intro a sub shorter pub
  have prior := List.prefix_of_prefix_length_le sub (List.prefix_append now [d]) (by
    simp only [List.length_append,List.length_singleton] at shorter; omega)
  by_cases earlier : a.length < entry.length
  · exact (ordinary a List.nil_prefix (List.prefix_of_prefix_length_le prior span (Nat.le_of_lt earlier)) earlier pub).elim
  · have afterEntry := List.prefix_of_prefix_length_le span prior (Nat.le_of_not_gt earlier)
    obtain ⟨_,atA⟩ := checkpointInteriorPrefix path afterEntry prior
    have same := classify atA pub
    refine ⟨_,sub,List.prefix_refl _,?_⟩
    unfold poppedAt at root ⊢
    rw [same.rsp,timerWord same.timers]
    exact root

/-- From a prefix where every earlier public call has popped, the reader
    may enter free and still retain its FILE charge at every later prefix. -/
theorem checkpointAfterFree {l base tail issued}
    (paid : CheckpointAllocations l base issued) (closed : heapCallsClosed l base)
    (sites : ∀ a, base <+: a → a <+: base ++ tail → a.length < (base ++ tail).length →
      ∀ pc, AtPC l (atPrefix l a) pc → pc ≠ 0x40639d ∧ pc ≠ 0x406040) :
    CheckpointAllocations l (base ++ tail) issued := by
  intro a b n sub ret
  have finish := List.prefix_append base tail
  by_cases old : b.length ≤ base.length
  · exact paid a b n (List.prefix_of_prefix_length_le sub finish old) ret
  obtain ⟨ds,nonempty,eqn⟩ := ret.interval
  have first : a <+: b := ⟨ds,eqn.symm⟩
  have pos := List.length_pos_iff.mpr nonempty
  have short : a.length < b.length := by rw [eqn,List.length_append]; omega
  obtain ⟨pc,at_,req⟩ := ret.entry
  by_cases early : a.length < base.length
  · have ab := List.prefix_of_prefix_length_le (first.trans sub) finish (Nat.le_of_lt early)
    obtain ⟨seen,lower,upper,pop⟩ := closed a ab early ⟨pc,some n,at_,req⟩
    have bb := List.prefix_of_prefix_length_le finish sub (Nat.le_of_not_ge old)
    have lt := Nat.lt_of_le_of_lt upper.length_le (Nat.lt_of_not_ge old)
    obtain ⟨mid,hm⟩ := lower
    obtain ⟨rest,hr⟩ := upper.trans bb
    have ne : rest ≠ [] := by
      intro empty
      rw [empty,List.append_nil] at hr
      exact (Nat.ne_of_lt lt) (congrArg List.length hr)
    rw [←hm] at hr pop
    exact (ret.first mid rest hr.symm ne pop).elim
  · have lo := List.prefix_of_prefix_length_le finish (first.trans sub) (Nat.le_of_not_gt early)
    obtain ⟨notMalloc,notCalloc⟩ := sites a lo (first.trans sub) (Nat.lt_of_lt_of_le short sub.length_le) pc at_
    unfold publicRequest at req
    rw [ite_eq_right notMalloc,ite_eq_right notCalloc] at req
    split at req <;> cases req

end ProvableZdr.Llama2c.ReadCheckpoint
