import ProvableZdr.Llama2c.CallLegs.OrdinaryTravel

namespace ProvableZdr.Llama2c.ReadCheckpoint
open LinuxUser Composition Concrete Mallocng

/-- All allocating receipts on this prefix contain the same FILE malloc run
    decision. Schedules at its entry may give the receipts different start prefixes. -/
def CheckpointAllocations (l : Launch) (finish : List Decision) (issued : Nat) : Prop :=
  ∀ a b n, b <+: finish → ReturnedCall l a b (some n) →
    n = 1264 ∧ a.length ≤ issued ∧ issued < b.length

/-- At the checkpoint cut the ordinary launch prefix has no public heap entry. -/
theorem CheckpointAllocations.atCheckpoint {l ds issued}
    (quiet : CallLegs.OrdinaryTravel.NoEntry l [] ds) : CheckpointAllocations l ds issued := by
  intro a b n ending ret
  obtain ⟨turns,nonempty,rfl⟩ := ret.interval
  obtain ⟨pc,atPc,size⟩ := ret.entry
  have positive := List.length_pos_iff.mpr nonempty
  have sub := (List.prefix_append a turns).trans ending
  exact (quiet a List.nil_prefix sub (by have := ending.length_le; simp at this; omega)
    ⟨pc,some n,atPc,size⟩).elim

/-- Cross any ordinary interval with no returned public calls. -/
theorem CheckpointAllocations.travel {l ds issued turns}
    (prior : CheckpointAllocations l ds issued) (gap : NoReturn l ds turns) :
    CheckpointAllocations l (ds ++ turns) issued := by
  intro a b n sub ret
  by_cases past : ds.length < b.length
  · obtain ⟨rest,eqn⟩ := sub
    exact (gap a b rest eqn.symm past _ ret).elim
  · exact prior a b n (List.prefix_of_prefix_length_le sub (List.prefix_append ds turns)
      (Nat.le_of_not_gt past)) ret

/-- Classify the receipts ending on this decision. Earlier receipts are already charged. -/
theorem CheckpointAllocations.step {l ds issued d}
    (prior : CheckpointAllocations l ds issued)
    (atEnd : ∀ a n, ReturnedCall l a (ds ++ [d]) (some n) →
      n = 1264 ∧ a.length ≤ issued ∧ issued < ds.length + 1) :
    CheckpointAllocations l (ds ++ [d]) issued := by
  intro a b n sub ret
  by_cases earlier : b.length ≤ ds.length
  · exact prior a b n (List.prefix_of_prefix_length_le sub (List.prefix_append ds [d]) earlier) ret
  · obtain rfl := sub.eq_of_length_le (by simp; omega)
    simpa using atEnd a n ret

private theorem receiptPages {l finish issued ds H fixed k}
    (calls : CheckpointAllocations l finish issued) (h : Receipts l ds H fixed k)
    (sub : ds <+: finish) :
    H.dataPages ≤ Budget.need 1264 ∧ (ds.length ≤ issued → H.dataPages = 0) := by
  induction h with
  | start => exact ⟨Nat.zero_le _,fun _ => rfl⟩
  | @travel entry _ _ _ prior turns _ ih =>
    have earlier := List.prefix_append entry turns
    obtain ⟨bound,zero⟩ := ih (earlier.trans sub)
    exact ⟨bound,fun early => zero (Nat.le_trans earlier.length_le early)⟩
  | fixed prior returned _ _ charge ih =>
    obtain ⟨eq,early,late⟩ := calls _ _ _ sub returned
    obtain ⟨turns,_,rfl⟩ := returned.interval
    have zero := (ih ((List.prefix_append _ turns).trans sub)).2 early
    have paid := charge.1
    rw [zero, Nat.zero_add, eq] at paid
    exact ⟨paid,fun before => (Nat.not_le_of_lt late before).elim⟩
  | encode prior returned _ _ _ _ =>
    have impossible := (calls _ _ _ sub returned).1
    contradiction
  | @free entry _ _ _ _ _ prior returned _ _ charge ih =>
    obtain ⟨turns,_,rfl⟩ := returned.interval
    have earlier := List.prefix_append entry turns
    obtain ⟨bound,zero⟩ := ih (earlier.trans sub)
    change _ = _ at charge
    rw [charge]
    exact ⟨bound,fun early => zero (Nat.le_trans earlier.length_le early)⟩

theorem checkpointReceiptBound {l ds issued} (walk : CheckpointAllocations l ds issued) :
    ∀ J ns k, Receipts l ds J ns k → J.dataPages ≤ Budget.need 1264 :=
  fun _ _ _ history => (receiptPages walk history (List.prefix_refl _)).1

theorem checkpointHistoryBound {l ds issued} (walk : CheckpointAllocations l ds issued) :
    ∀ J, HeapAt l ds J → J.dataPages ≤ Budget.need 1264 := by
  intro J recorded
  obtain ⟨_,_,history⟩ := recorded.history
  exact checkpointReceiptBound walk J _ _ history

end ProvableZdr.Llama2c.ReadCheckpoint
