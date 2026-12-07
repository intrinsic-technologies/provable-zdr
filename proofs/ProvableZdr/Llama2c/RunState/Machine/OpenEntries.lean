import ProvableZdr.Llama2c.CallLegs.InvocationReceipts
import ProvableZdr.Llama2c.RunState.Machine.Allowance

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs LinuxUser LinuxUserProofs Mallocng Composition Composition.Concrete Composition.CallLegs
open OrdinaryTravel

/-- Each alias still active in the outer group has the field's original
    request and its own page allowance at the prefix where it was entered. -/
def FieldKey (l : Launch) (f : Field) (a : HeapInvocation) : Prop :=
  EveryReceipt l a.key.entry (allowanceBefore f) ∧
    ∃ pc, AtPC l (atPrefix l a.key.entry) pc ∧ publicRequest (atPrefix l a.key.entry) pc=some (some f.bytes)

/-- Each older public entry has either returned, or remains on the actual
    row stack. Schedules at an entry PC get their own decision prefixes. -/
theorem openOrSeen {l row now keys} (log : RowReceiptLog l row now keys) (closed : OutsideHeap l row) :
    ∀ entry, entry <+: now → entry.length < now.length → HeapEntry l entry →
      SeenReturn l entry now ∨ ∃ k ∈ keys, k.entry=entry := by
  induction log with
  | nil =>
    intro e prefix_ lt pub
    exact .inl (closed e prefix_ lt pub)
  | @gap a b ks old ab ordinary ih =>
    intro e eb lt pub
    by_cases earlier : e.length<a.length
    · rcases ih e (List.prefix_of_prefix_length_le eb ab (by omega)) earlier pub with seen|active
      · exact .inl (seen.later ab)
      · exact .inr active
    · exact (ordinary e (List.prefix_of_prefix_length_le ab eb (by omega)) eb lt pub).elim
  | @push k ks old d ih =>
    intro e sub lt pub
    have head : k.entry <+: k.entry++[d] := ⟨_,rfl⟩
    have le : e.length≤k.entry.length := by simpa only [List.length_append,List.length_singleton,Nat.lt_succ_iff] using lt
    have early := List.prefix_of_prefix_length_le sub head le
    by_cases eq : e.length=k.entry.length
    · exact .inr ⟨k,List.mem_cons_self,(early.eq_of_length_le (Nat.le_of_eq eq.symm)).symm⟩
    · rcases ih e early (by omega) pub with seen|⟨other,mem,at_⟩
      · exact .inl (seen.later head)
      · exact .inr ⟨other,List.mem_cons_of_mem _ mem,at_⟩
  | @pop a k ks old call popped ih =>
    intro e sub lt pub
    rcases ih e sub lt pub with seen|⟨f,member,at_⟩
    · exact .inl seen
    · rcases List.mem_cons.mp member with eq|mem
      · subst f
        subst e
        obtain ⟨turns,_,arrived⟩ := call.interval
        exact .inl ⟨a,⟨turns,arrived.symm⟩,List.prefix_refl _,popped⟩
      · exact .inr ⟨f,mem,at_⟩

/-- At the actual RET decision every receipt ending at its successor must
    belong to an open invocation, even if it uses a different ghost heap. -/
theorem returnKey {l row now keys d} (log : RowReceiptLog l row now keys) (closed : OutsideHeap l row)
    (away : ¬HeapEntry l now) {e n} (call : ReturnedCall l e (now++[d]) n) :
    ∃ k ∈ keys, k.entry=e := by
  obtain ⟨turns,nonempty,eqn⟩ := call.interval
  have path : e <+: now++[d] := ⟨turns,eqn.symm⟩
  have head : now <+: now++[d] := ⟨_,rfl⟩
  have strict : e.length < (now++[d]).length := by
    rw [eqn]
    cases turns <;> simp_all
  have prefix_ := List.prefix_of_prefix_length_le path head
    (show e.length ≤ now.length by simp only [List.length_append,List.length_singleton] at strict; omega)
  obtain ⟨pc,at_,req⟩ := call.entry
  have pub : HeapEntry l e := ⟨pc,n,at_,req⟩
  by_cases eq : e=now
  · exact (away (eq ▸ pub)).elim
  · have lt : e.length<now.length := by
      have := prefix_.length_le
      exact Nat.lt_of_le_of_ne this (fun same => eq (prefix_.eq_of_length_le (Nat.le_of_eq same.symm)))
    rcases openOrSeen log closed e prefix_ lt pub with seen|key
    · exact (seen.excludes head (by simp) call).elim
    · exact key

/-- The inner malloc and its enclosing calloc both carry the same field
    product. A receipt history ending at either RET pays just one charge. -/
theorem chargeAtFirstReturn {l row now keys d start} (f : Field)
    (log : RowReceiptLog l row now keys) (closed : OutsideHeap l row)
    (away : ¬HeapEntry l now) (actual : ReturnedCall l start (now++[d]) (some f.bytes))
    (entries : ∀ k ∈ keys, EveryReceipt l k.entry (allowanceBefore f) ∧
      ∃ pc, AtPC l (atPrefix l k.entry) pc ∧ publicRequest (atPrefix l k.entry) pc=some (some f.bytes)) :
    EveryReceipt l (now++[d]) (allowanceBefore f+Budget.need f.bytes) := by
  apply everyReceiptAtPop actual
  intro e n call
  obtain ⟨k,member,rfl⟩ := returnKey log closed away call
  obtain ⟨bounded,pc,at_,size⟩ := entries k member
  obtain ⟨q,other,request⟩ := call.entry
  cases at_.rip.symm.trans other.rip
  exact ⟨Option.some.inj (request.symm.trans size),bounded⟩

end ProvableZdr.Llama2c.RunState.Machine
