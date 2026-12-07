import ProvableZdr.Llama2c.ChatLoop.EncodeSiteFacts
import ProvableZdr.Llama2c.Launch.Foreign.Segments

namespace ProvableZdr.Llama2c.ChatLoop
open X86Proofs LinuxUser LinuxUserProofs Composition Composition.Concrete Mallocng

private theorem roomOfChatPages {l ds H m need}
    (heap : HeapAt l ds H) (pages : H.dataPages ≤ 1246890)
    (limit : CurrentDataLimit m) (fits : need ≤ 12680) : DataRoom m H need := by
  have image : (firstHeap l).dataBase ≤ 3 := Launch.Foreign.dataPagesAtLaunch l.ok.loaded
  have base := heap.base
  intro proc lim current found
  have soft : 5368709120 ≤ lim.soft.toNat := limit.soft current found
  change H.dataBase + H.dataPages + need ≤ lim.soft.toNat / 4096
  omega

/-- The cut's selected heap can pay for the token array, the lazy sorted table
    and all 512 calls to allocate scratch, starting from the entry store. -/
theorem chatCutAllocationReserve {l ds H} (cut : CutState l .chat ds H) :
    DataRoom (atPrefix l ds).external H
      (Budget.need 4608 + Budget.need 512000 + 512 * Budget.need 57) := by
  obtain ⟨mid, built, setup, pieces, calls⟩ := cut.budget
  apply roomOfChatPages cut.heap _ cut.kernel.dataLimit (by decide)
  exact pagesAtChatAllocation (spent := [256000]) setup pieces calls
    ⟨[4608, 512000], rfl⟩ (by decide)

/-- The exact simultaneous reserve for the reached encode caller. The memory
    used by the handoff may differ from the prefix store by frame writes
    that preserve the current process. -/
theorem EncodeHistoryAt.callRoom {l ds visits H} (history : EncodeHistoryAt l ds visits)
    (bounded : visits ≤ 512) (heap : HeapAt l ds H)
    (kernel : KernelFacts l (atPrefix l ds)) {m : KernelData}
    (process : m.currentProcess? = (atPrefix l ds).external.currentProcess?)
    (sorted : BitVec 64) :
    DataRoom m H ((if sorted = 0 then Budget.need 512000 else 0) + Budget.need 57) := by
  obtain ⟨ns, k, receipts⟩ := heap.history
  obtain ⟨mid, built, spent, encodes, setup, pieces, calls, issued, count⟩ := history H ns k receipts
  exact roomOfChatPages heap (pagesAtChatAllocation setup pieces calls issued (Nat.le_trans count bounded))
    (kernel.dataLimit.of_currentProcess process) (by split <;> decide)

/-- At each public malloc PC, the actual RDI bound, the selected heap, and
    the schedule for every receipt history suffice independently of the caller. -/
theorem EncodeHistoryAt.mallocSite {l ds visits H} (history : EncodeHistoryAt l ds visits)
    (bounded : visits ≤ 512) (heap : HeapAt l ds H)
    (kernel : KernelFacts l (atPrefix l ds)) (pc : AtPC l (atPrefix l ds) 0x40639d)
    (request : (reg (atPrefix l ds) .rdi).toNat ≤ 512000) : SiteFacts l ds := by
  apply siteFactsAtChatAllocation pc (.inl rfl) (by simpa using request) ⟨H, heap⟩ _
    (Launch.Foreign.dataPagesAtLaunch l.ok.loaded) (fun _ _ => kernel.dataLimit.soft)
  intro J atJ
  obtain ⟨ns, k, receipts⟩ := atJ.history
  obtain ⟨mid, built, spent, encodes, setup, pieces, calls, issued, count⟩ := history J ns k receipts
  exact pagesAtChatAllocation setup pieces calls issued (Nat.le_trans count bounded)

end ProvableZdr.Llama2c.ChatLoop
