import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Vocabulary

/-! The frozen record layout of the tokenizer tables, without the builder.
`Setup.Tokenizer.Data` adds the lemmas about heap calls and searches. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open Spec.Llama2c Calls.Tokenizer

def filePos (i : Nat) := cursor tokBytes i 4
def scoreAt (i : Nat) := BitVec.ofNat 32 (tokBytes.readLE (filePos i) 4)

end ProvableZdr.Llama2c.BuildTokenizer.Build

namespace ProvableZdr.Llama2c.BuildTokenizer
open X86Proofs LinuxUser LinuxUserProofs Mallocng Calls.Tokenizer

/-- The table stores, ownership and terminated token bytes for one frozen record. -/
structure EntryAt (t : Tables) (H : HeapState) (m : KernelData) (i : Nat) : Prop where
  owned : (t.ptr m i,(piece i).length+1)∈H.allocs
  string : CString m (t.ptr m i) (piece i)
  score : memLoad m (t.score i) 32=Build.scoreAt i

/-- The initialized prefix can grow to exactly 32,000 records. Both table
    allocations are live, including while the suffix is still uninitialized. -/
structure Records (t : Tables) (H : HeapState) (m : KernelData) (count : Nat) : Prop where
  bound : count≤32000
  vocab : (t.vocab,256000)∈H.allocs
  scores : (t.scores,128000)∈H.allocs
  entries : ∀ i<count, EntryAt t H m i
  distinct : ∀ i<count, ∀ j<count, i≠j → t.ptr m i≠t.ptr m j

end ProvableZdr.Llama2c.BuildTokenizer
