import ProvableZdr.Llama2c.ChatLoop.EncodeSiteFacts
import ProvableZdr.Llama2c.CallLegs.RowReceipts

namespace ProvableZdr.Llama2c.ChatLoop
open X86Proofs LinuxUser LinuxUserProofs Composition Composition.Concrete Composition.CallLegs OrdinaryTravel

/-- Any earlier public entry is still in the row's log or has already
    reached its first return. This includes repeated entries at one PC. -/
theorem openOrSeen {l row now keys} (log : RowReceiptLog l row now keys) (outside : OutsideHeap l row) :
    ∀ entry, entry <+: now → entry.length < now.length → HeapEntry l entry →
      (∃ k ∈ keys, k.entry = entry) ∨ SeenReturn l entry now := by
  induction log with
  | nil =>
    intro entry sub lt actual
    exact .inr (outside entry sub lt actual)
  | @gap a b keys old path gap ih =>
    intro entry sub lt actual
    by_cases earlier : entry.length < a.length
    · rcases ih entry (List.prefix_of_prefix_length_le sub path (by omega)) earlier actual with active|seen
      exact .inl active
      exact .inr (seen.later path)
    · exact (gap entry (List.prefix_of_prefix_length_le path sub (by omega)) sub lt actual).elim
  | @push k keys old d ih =>
    intro entry sub lt actual
    have path : k.entry <+: k.entry++[d] := ⟨_,rfl⟩
    simp only [List.length_append,List.length_singleton] at lt
    have le := List.prefix_of_prefix_length_le sub path (by omega)
    by_cases eqn : k.entry = entry
    · exact .inl ⟨k,List.mem_cons_self,eqn⟩
    · have strict : entry.length < k.entry.length := by
        apply Nat.lt_of_not_ge
        intro failed
        exact eqn (le.eq_of_length_le failed).symm
      rcases ih entry le strict actual with ⟨f,mem,eq⟩|seen
      exact .inl ⟨f,List.mem_cons_of_mem _ mem,eq⟩
      exact .inr (seen.later path)
  | @pop a k keys old call popped ih =>
    intro entry sub lt actual
    rcases ih entry sub lt actual with ⟨f,mem,eq⟩|seen
    · rcases List.mem_cons.mp mem with rfl|member
      · exact .inr ⟨a,eq ▸ sub,List.prefix_refl _,eq ▸ popped⟩
      · exact .inl ⟨f,member,eq⟩
    · exact .inr seen

/-- On the matching RET decision, every competing receipt ending at the
    successor started at one of the recorded keys. Its request is fixed by
    the physical entry registers. -/
theorem openAtRet {l row now keys d entry n}
    (log : RowReceiptLog l row now keys) (outside : OutsideHeap l row) (ordinary : ¬ HeapEntry l now)
    (live : ∀ k ∈ keys, OpenHeapCall l k now)
    (call : ReturnedCall l entry (now++[d]) n) :
    ∃ k ∈ keys, k.entry = entry ∧ k.request = n := by
  obtain ⟨turns,ne,end_⟩ := call.interval
  have sub : entry <+: now++[d] := ⟨turns,end_.symm⟩
  have lt : entry.length < (now++[d]).length := by
    rw [end_,List.length_append]
    exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr ne)
  simp only [List.length_append,List.length_singleton] at lt
  have before := List.prefix_of_prefix_length_le sub (List.prefix_append now [d]) (by omega)
  obtain ⟨pc,found,request⟩ := call.entry
  have actual : HeapEntry l entry := ⟨pc,n,found,request⟩
  have strict : entry.length < now.length := by
    apply Nat.lt_of_not_ge
    intro failed
    exact ordinary (before.eq_of_length_le failed ▸ actual)
  rcases openOrSeen log outside entry before strict actual with ⟨k,mem,eq⟩|seen
  · obtain ⟨atPC,other,decodes⟩ := (live k mem).admitted
    rw [eq] at other decodes
    have same := other.rip.symm.trans found.rip
    exact ⟨k,mem,eq,Option.some.inj (decodes.symm.trans (same ▸ request))⟩
  · exact (seen.excludes (List.prefix_append now [d]) (by simp) call).elim

/-- Retrieve a resource saved at every still-open matching entry, even
    when accepted timers produced several keys for one allocator invocation. -/
theorem historyAtRet {l row now keys d request} {P : List Decision → Prop}
    (log : RowReceiptLog l row now keys) (outside : OutsideHeap l row) (ordinary : ¬ HeapEntry l now)
    (entries : ∀ k ∈ keys, OpenHeapCall l k now ∧
      (ReturnedCall l k.entry (now++[d]) k.request → k.request = request ∧ P k.entry)) :
    ∀ ds n, ReturnedCall l ds (now++[d]) n → n = request ∧ P ds := by
  intro ds n call
  obtain ⟨k,mem,rfl,rfl⟩ := openAtRet log outside ordinary (fun k mem => (entries k mem).1) call
  exact (entries k mem).2 call

theorem EncodeHistoryAt.afterScratchFromLog {l row now keys d start visits}
    (log : RowReceiptLog l row now keys) (outside : OutsideHeap l row) (ordinary : ¬ HeapEntry l now)
    (entries : ∀ k ∈ keys, OpenHeapCall l k now ∧
      (ReturnedCall l k.entry (now++[d]) k.request → k.request = some 57 ∧ EncodeHistoryAt l k.entry visits))
    (paid : ReturnedCall l start (now++[d]) (some 57)) :
    EncodeHistoryAt l (now++[d]) (visits+1) :=
  EncodeHistoryAt.afterScratch paid (historyAtRet log outside ordinary entries)

theorem EncodeHistoryAt.afterFreeFromLog {l row now keys d start visits}
    (log : RowReceiptLog l row now keys) (outside : OutsideHeap l row) (ordinary : ¬ HeapEntry l now)
    (entries : ∀ k ∈ keys, OpenHeapCall l k now ∧
      (ReturnedCall l k.entry (now++[d]) k.request → k.request = none ∧ EncodeHistoryAt l k.entry visits))
    (paid : ReturnedCall l start (now++[d]) none) :
    EncodeHistoryAt l (now++[d]) visits :=
  EncodeHistoryAt.afterFree paid (historyAtRet log outside ordinary entries)

end ProvableZdr.Llama2c.ChatLoop
