import ProvableZdr.Llama2c.Launch.HeapCarry

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open LinuxUser LinuxUserProofs Composition Concrete Mallocng

/-- The fixed requests preceding the tokenizer pieces, plus the amortized
bound for the 32,000 successful piece allocations, in pages. -/
def beforeSamplerPages : Nat :=
  (beforePieces.reverse.map Budget.need).sum + 24 * (32000+28) / 15

/-- B4's incoming prefix bound applies to every receipt history of this
prefix, including alternate classifications of a 57-byte request. -/
def SamplerHistoryBound (l : Launch) (ds : List Decision) : Prop :=
  ∀ J, HeapAt l ds J → J.dataPages ≤ beforeSamplerPages

/-- Page bound for every classification of the allocator receipts on this prefix. -/
def ReceiptPagesAt (l : Launch) (ds : List Decision) (cap : Nat) : Prop :=
  ∀ J ns k, Receipts l ds J ns k → J.dataPages ≤ cap

def afterSamplerPages : Nat := beforeSamplerPages + Budget.need 256000

theorem ReceiptPagesAt.sampler {l ds} (bound : ReceiptPagesAt l ds beforeSamplerPages) :
    SamplerHistoryBound l ds := by
  intro J heap
  obtain ⟨ns, k, h⟩ := heap.history
  exact bound J ns k h

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
