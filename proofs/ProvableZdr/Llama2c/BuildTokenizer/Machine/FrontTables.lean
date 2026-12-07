import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Vocabulary

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open Mallocng

/-- The result of a table request at the reached heap. NULL is retained
    until the loop's first access. A successful table is new to the row. -/
def FrontAllocation (initial current : HeapState) (p : BitVec 64) (size : Nat) : Prop :=
  p = 0 ∨ (p,size) ∈ current.allocs ∧ ∀ n, (p,n) ∉ initial.allocs

structure TableOwnership (initial current : HeapState) (t : Tables) : Prop where
  vocab : FrontAllocation initial current t.vocab 256000
  scores : FrontAllocation initial current t.scores 128000
  distinct : t.scores ≠ 0 → t.vocab ≠ 0 → t.scores ≠ t.vocab

end ProvableZdr.Llama2c.BuildTokenizer.Machine
