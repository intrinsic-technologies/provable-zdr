import ProvableZdr.Llama2c.ChatLoop.TokenReceipt
import ProvableZdr.Llama2c.ChatLoop.SiteFacts
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptPrefix

namespace ProvableZdr.Llama2c.ChatLoop
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng

/-- The opened token receipt identifies the request on this exact prefix.
    The linked malloc entry distinguishes it from a calloc with the same product. -/
theorem tokenMallocSiteFacts {l a c outer H}
    (atEntry : ThreadRel Img.instrs 0 (Alloc.atMalloc c outer) (atPrefix l a))
    (receipt : OpenHeapCall l ⟨a,some 4608,Alloc.pc⟩ a)
    (heap : HeapAt l a H) (budgets : ∀ J, HeapAt l a J → BudgetAt l .chat J)
    (image : (firstHeap l).dataBase ≤ 3) (limit : Main.BuildTokenizerSampler.DataLimitAt (atPrefix l a).external) :
    SiteFacts l a := by
  obtain ⟨e,found,rip⟩ := atEntry.boundary.rip
  change Img.image.entry "malloc" = some e at found
  have linked : Img.image.entry "malloc" = some ⟨Img.Fn.malloc.fn,Img.place_malloc⟩ := rfl
  cases Option.some.inj (found.symm.trans linked)
  change (Machine.ThreadContext.capture (atPrefix l a)).RIP = 0x40639d at rip
  obtain ⟨pc,here,request⟩ := receipt.admitted
  obtain rfl := here.rip.symm.trans rip
  have pages (J) (recorded : HeapAt l a J) : J.dataPages ≤ 1246890 := by
    obtain ⟨mid,built,setup,pieces,calls⟩ := budgets J recorded
    apply pagesAtChatAllocation (spent := [256000]) setup pieces calls
    · exact ⟨[4608,512000],rfl⟩
    · decide
  apply siteFactsAtChatAllocation here (.inl rfl) _ ⟨H,heap⟩ pages image limit
  simp [publicRequest] at request
  change (reg (atPrefix l a) .rdi).toNat ≤ 512000
  omega

theorem tokenPrologueNoReturn {l ds turns}
    (outside : OrdinaryTravel.OutsideHeap l ds)
    (prologue : ∀ mid, ds <+: mid → mid <+: ds ++ turns → mid.length < (ds ++ turns).length →
      ∃ th, ThreadRel Img.instrs 0 th (atPrefix l mid) ∧ th.fn = "chat") :
    NoReturn l ds turns := by
  have noEntry : OrdinaryTravel.NoEntry l ds (ds ++ turns) := by
    intro mid left right shorter
    obtain ⟨th,rel,fn⟩ := prologue mid left right shorter
    obtain ⟨lo,hi⟩ := chatThreadPC rel fn
    rintro ⟨pc,n,atPc,request⟩
    rw [atPc.rip] at lo hi
    have ne (v : BitVec 64) (above : 0x405ba0 ≤ v.toNat) : pc ≠ v := by
      rintro rfl
      omega
    rw [publicRequest, ite_eq_right (ne 0x40639d (by decide)), ite_eq_right (ne 0x406040 (by decide)),
      ite_eq_right (ne 0x406127 (by decide))] at request
    contradiction
  exact OrdinaryTravel.noReturn noEntry outside.noCrossing

/-- No heap call returns between the chat cut and its first malloc.
    Transport every receipt history back across that prologue. -/
theorem tokenBudgetAfterPrologue {l ds turns}
    (outside : OrdinaryTravel.OutsideHeap l ds)
    (prologue : ∀ mid, ds <+: mid → mid <+: ds ++ turns → mid.length < (ds ++ turns).length →
      ∃ th, ThreadRel Img.instrs 0 th (atPrefix l mid) ∧ th.fn = "chat")
    (atChat : ∀ J fixed k, Receipts l ds J fixed k → BudgetAt l .chat J) :
    ∀ J, HeapAt l (ds ++ turns) J → BudgetAt l .chat J := by
  have gap := tokenPrologueNoReturn outside prologue
  intro J reached
  obtain ⟨fixed,k,history⟩ := reached.history
  exact atChat J fixed k (Main.BuildTokenizerSampler.receiptsBeforeGap history gap)

end ProvableZdr.Llama2c.ChatLoop
