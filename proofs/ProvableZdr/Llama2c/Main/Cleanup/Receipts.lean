import ProvableZdr.Llama2c.CallLegs.Receipts

namespace ProvableZdr.Llama2c.Main.Cleanup

open X86Proofs LinuxUser LinuxUserProofs Spec Composition Composition.Concrete Composition.CallLegs Mallocng

/-- Physical free receipt, caller return PC, and the heap change made by that invocation.
Timers may expire while free is running. The request is still `none`. -/
structure Released (l : Launch) (entered returned : List Decision) (I J : HeapState) : Prop where
  receipt : ReturnedCall l entered returned none
  pc : (Machine.ThreadContext.capture (atPrefix l returned)).RIP =
    memLoad (atPrefix l entered).external (reg (atPrefix l entered) .rsp) 64
  inv : HeapInv (heapEnv l) (atPrefix l returned).external J
  base : J.dataBase = I.dataBase
  charge : Budget.CallCharge none (reg (atPrefix l returned) .rax) I J

namespace Released

theorem heap {l entered returned I J} (freed : Released l entered returned I J)
    (before : HeapAt l entered I) : HeapAt l returned J := by
  obtain ⟨fixed,k,prior⟩ := before.history
  exact ⟨freed.inv,freed.base.trans before.base,
    fixed,k,prior.free freed.receipt before.inv freed.inv freed.charge⟩

/-- Free does not add an allocation request to the setup or encoding histories. -/
theorem budget {l entered returned I J} (freed : Released l entered returned I J)
    (before : BudgetAt l .chatBack I) : BudgetAt l .chatBack J := by
  obtain ⟨k,bound,first,tokenized,setup,pieces,rest⟩ := before
  exact ⟨k,bound,first,tokenized,setup,pieces,.free rest freed.charge⟩

/-- Enter once in the physical receipt walk. Each nested free picks its own
entry and matching caller. The enclosing finish may be later than that RET. -/
theorem enter {l entered returned finish I J} (freed : Released l entered returned I J)
    (d : Decision) (later : returned <+: finish) : WalkReceipts l finish entered (entered ++ [d]) :=
  .call d freed.receipt later freed.pc

/-- Record the physical return and the gap that follows its entry in one walk.
Other public entries on that gap have their own `enter` receipts. -/
theorem followedBy {l entered returned finish after_ I J} (freed : Released l entered returned I J)
    (d : Decision) (later : returned <+: finish)
    (body : WalkReceipts l finish (entered ++ [d]) after_) : WalkReceipts l finish entered after_ :=
  (freed.enter d later).append body

end Released
end ProvableZdr.Llama2c.Main.Cleanup
