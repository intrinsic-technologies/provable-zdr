import ProvableZdr.Llama2c.ChatLoop.AllReceipts
import ProvableZdr.Llama2c.ChatLoop.EncodeReceipt
import ProvableZdr.Llama2c.ChatLoop.SiteFacts
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptPrefix

namespace ProvableZdr.Llama2c.ChatLoop
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs Composition Composition.Concrete Composition.CallLegs
open Mallocng Llama2c.BuildTokenizer.Encode

/-- The same schedule counts a 57-byte charge once whichever receipt
    constructor was used by this particular heap history. -/
def EncodeHistoryAt (l : Launch) (ds : List Decision) (visits : Nat := 512) : Prop :=
  ∀ J fixed k, Receipts l ds J fixed k →
    ∃ (mid built : HeapState) (spent : List Nat) (encodes : Nat), Budget.Ordinary (firstHeap l) mid beforePieces.reverse 0 ∧
      Budget.Pieces mid built 32000 ∧ Budget.Ordinary built J spent.reverse encodes ∧
      spent.filter (· != 57) <+: [256000,4608,512000] ∧ spent.count 57 + encodes ≤ visits

theorem EncodeHistoryAt.ofChat {l ds} {visits : Nat} (histories : ∀ J fixed k, Receipts l ds J fixed k → BudgetAt l .chat J) :
    EncodeHistoryAt l ds visits := by
  intro J fixed k recorded
  obtain ⟨mid,built,initial,pieces,paid⟩ := histories J fixed k recorded
  exact ⟨mid,built,[256000],0,initial,pieces,paid,⟨[4608,512000],rfl⟩,by simp⟩

theorem EncodeHistoryAt.afterGap {l ds turns visits} (histories : EncodeHistoryAt l ds visits)
    (gap : NoReturn l ds turns) : EncodeHistoryAt l (ds ++ turns) visits :=
  fun J fixed k seen => histories J fixed k (Main.BuildTokenizerSampler.receiptsBeforeGap seen gap)

/-- Charging the scratch malloc consumes one encode visit under either
    possible receipt tag. Every heap at the return inherits its own history. -/
theorem EncodeHistoryAt.afterScratch {l start finish visits}
    (paid : ReturnedCall l start finish (some 57))
    (before : ∀ ds n, ReturnedCall l ds finish n → n = some 57 ∧ EncodeHistoryAt l ds visits) :
    EncodeHistoryAt l finish (visits+1) := by
  intro J fixed k recorded
  apply allHeapsAtReturn paid _ J fixed k recorded
  rintro ds I J n ⟨ns,count,prior⟩ returned charge
  obtain ⟨rfl,atEntry⟩ := before ds n returned
  obtain ⟨mid,built,spent,encodes,initial,pieces,calls,issued,bound⟩ := atEntry I ns count prior
  exact ⟨mid,built,spent,encodes+1,initial,pieces,calls.encode charge,issued,by omega⟩

/-- Releasing the scratch buffer leaves the visit count available for the
    next user prompt, for every heap history ending at this physical RET. -/
theorem EncodeHistoryAt.afterFree {l start finish visits}
    (paid : ReturnedCall l start finish none)
    (before : ∀ ds n, ReturnedCall l ds finish n → n = none ∧ EncodeHistoryAt l ds visits) :
    EncodeHistoryAt l finish visits := by
  intro J fixed k recorded
  apply allHeapsAtReturn paid _ J fixed k recorded
  rintro ds I J n ⟨ns,count,prior⟩ returned charge
  obtain ⟨rfl,atEntry⟩ := before ds n returned
  obtain ⟨mid,built,spent,encodes,initial,pieces,calls,issued,bound⟩ := atEntry I ns count prior
  exact ⟨mid,built,spent,encodes,initial,pieces,calls.free charge,issued,bound⟩

/-- Between entry and the first scratch allocation the only new fixed
    requests are the token array and the tokenizer's sorted table. -/
theorem encodeHistoryAfterSetup {l start finish bytes} {prior : List Nat}
    (paid : ReturnedCall l start finish (some bytes))
    (before : ∀ ds n, ReturnedCall l ds finish n → n = some bytes ∧
      ∀ I fixed k, Receipts l ds I fixed k →
        ∃ mid built, Budget.Ordinary (firstHeap l) mid beforePieces.reverse 0 ∧
          Budget.Pieces mid built 32000 ∧ Budget.Ordinary built I prior 0) :
    ∀ J fixed k, Receipts l finish J fixed k →
      ∃ mid built, Budget.Ordinary (firstHeap l) mid beforePieces.reverse 0 ∧
        Budget.Pieces mid built 32000 ∧ Budget.Ordinary built J (bytes :: prior) 0 := by
  intro J fixed k seen
  apply allHeapsAtReturn paid _ J fixed k seen
  rintro ds I J n ⟨ns,count,seen⟩ returned charge
  obtain ⟨rfl,entry⟩ := before ds n returned
  obtain ⟨mid,built,initial,pieces,calls⟩ := entry I ns count seen
  exact ⟨mid,built,initial,pieces,calls.fixed charge⟩

theorem EncodeHistoryAt.ofSortedReturn {l finish}
    (sorted : ∀ J fixed k, Receipts l finish J fixed k →
      ∃ mid built, Budget.Ordinary (firstHeap l) mid beforePieces.reverse 0 ∧
        Budget.Pieces mid built 32000 ∧ Budget.Ordinary built J [512000,4608,256000] 0) :
    EncodeHistoryAt l finish 0 := by
  intro J ns count seen
  obtain ⟨mid,built,initial,pieces,calls⟩ := sorted J ns count seen
  exact ⟨mid,built,[256000,4608,512000],0,initial,pieces,calls,⟨[],rfl⟩,by decide⟩

/-- Both encode allocation instructions establish the universal heap census
    and remaining allowance with the RDI on their own physical prefix. -/
theorem encodeAllocationSiteFacts {l ds c w outer H} (a : Allocation)
    (entry : ThreadRel Img.instrs 0 (EncodeNative.mallocAt a c w outer) (atPrefix l ds))
    (opened : OpenHeapCall l ⟨ds,some a.size.toNat,a.guard⟩ ds)
    (selected : HeapAt l ds H) (histories : EncodeHistoryAt l ds)
    (image : (firstHeap l).dataBase ≤ 3) (kernel : KernelFacts l (atPrefix l ds)) : SiteFacts l ds := by
  obtain ⟨e,found,rip⟩ := entry.boundary.rip
  change Img.image.entry "malloc" = some e at found
  have linked : Img.image.entry "malloc" = some ⟨Img.Fn.malloc.fn,Img.place_malloc⟩ := rfl
  cases Option.some.inj (found.symm.trans linked)
  change (Machine.ThreadContext.capture (atPrefix l ds)).RIP = 0x40639d at rip
  obtain ⟨pc,atPC,request⟩ := opened.admitted
  obtain rfl := atPC.rip.symm.trans rip
  apply siteFactsAtChatAllocation atPC (.inl rfl) _ ⟨H,selected⟩ _ image (fun _ _ => kernel.dataLimit.soft)
  · simp [publicRequest] at request
    change (reg (atPrefix l ds) .rdi).toNat ≤ 512000
    rw [request]
    cases a <;> decide
  · intro J seen
    obtain ⟨fixed,k,history⟩ := seen.history
    obtain ⟨mid,built,spent,encodes,initial,pieces,calls,issued,visits⟩ := histories J fixed k history
    exact pagesAtChatAllocation initial pieces calls issued visits

end ProvableZdr.Llama2c.ChatLoop
