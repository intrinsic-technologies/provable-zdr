import ProvableZdr.Llama2c.BuildTokenizer.Records
import ProvableZdr.Llama2c.Musl.Stdio.HeapAllocation

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86Proofs LinuxUser LinuxUserProofs Musl.Stdio Mallocng
open Llama2c.BuildTokenizer (Records Tables)

/-- Exactly the allocations needed by the frozen free_tokenizer loop. -/
def TokenizerRange (t : Tables) (m : KernelData) (r : Range) : Prop :=
  r=(t.vocab,256000) ∨ r=(t.scores,128000) ∨
    ∃ i<32000, r=(t.ptr m i,(Calls.Tokenizer.piece i).length+1)

/-- Reconstruct the vocabulary from the surviving allocations only. In
particular no byte of the allocation just freed is read in this proof. -/
theorem recordsKept {t H J m k E} (records : Records t H m 32000) (inv : HeapInv E k J)
    (survive : ∀ r, TokenizerRange t m r → r∈J.allocs)
    (kept : BytesKept m k J.allocs) : Records t J k 32000 := by
  have vocab := survive _ (.inl rfl)
  have scores := survive _ (.inr (.inl rfl))
  have data (i : Nat) (hi : i<32000) := survive _ (.inr (.inr ⟨i,hi,rfl⟩))
  have cell (i : Nat) (hi : i<32000) : t.ptr k i=t.ptr m i :=
    FileHeap.fieldKept (off:=8*i) (bits:=64) kept vocab (by omega)
  refine ⟨Nat.le_refl _,vocab,scores,?_,?_⟩
  · intro i hi
    have old := records.entries i hi
    have sc := FileHeap.fieldKept (off:=4*i) (bits:=32) kept scores (by omega)
    refine ⟨cell i hi ▸ data i hi,?_,sc.trans old.score⟩
    rw [cell i hi]
    obtain ⟨r,hr,⟨owner,kind⟩,lo,high⟩ := inv.1.allocsGroup _ (data i hi)
    have readable := (inv.2.1.rw r hr (by rw [kind]; rfl)).1.sub lo high
    refine ⟨old.string.1,readable,?_⟩
    intro j hj
    have bound : j<(Calls.Tokenizer.piece i).length+1 := by simpa using hj
    exact (FileHeap.fieldKept (off:=j) (bits:=8) kept (data i hi) (by omega)).trans (old.string.2.2 j hj)
  · intro i hi j hj ne; rw [cell i hi,cell j hj]; exact records.distinct i hi j hj ne

/-- The same three sorts of allocation are retained by a caller stack push. -/
theorem recordsAfterPush {t H m k E} (old : Records t H m 32000) (inv : HeapInv E k H)
    (bytes : BytesKept m k H.allocs) : Records t H k 32000 := by
  apply recordsKept old inv _ bytes
  rintro r (rfl | rfl | ⟨i,hi,rfl⟩)
  · exact old.vocab
  · exact old.scores
  · exact (old.entries i hi).owned

end ProvableZdr.Llama2c.Main.Cleanup
