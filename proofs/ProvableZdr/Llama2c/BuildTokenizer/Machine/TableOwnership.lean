import ProvableZdr.Llama2c.BuildTokenizer.Machine.TablePayment
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.AllocationKeys
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontTables

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Composition Concrete

theorem TablePayment.keepsAllocation {l entry finish c o rs J pages}
    (paid : TablePayment l entry finish c o rs J pages) : ∀ a ∈ c.H.allocs, a ∈ J.allocs := by
  intro a old
  rcases paid.result with fail | ok
  · rwa [fail.2]
  · rw [ok.2.1]
    exact List.mem_cons_of_mem _ old

theorem TablePayment.separate {l entry finish c o rs J pages} (paid : TablePayment l entry finish c o rs J pages)
    {p : BitVec 64} {n : Nat} (ok : word o.values 0 ≠ 0) (old : (p,n) ∈ c.H.allocs) :
    word o.values 0 ≠ p := by
  rcases paid.result with fail | issued
  · exact (ok fail.1).elim
  · have pairs := Llama2c.Main.BuildTokenizerSampler.pointerKeys paid.post.inv
    rw [issued.2.1] at pairs
    exact (List.pairwise_cons.mp pairs).1 (p,n) old

theorem TablePayment.allocation {l entry finish c o rs J pages initial size}
    (paid : TablePayment l entry finish c o rs J pages) (newSize : (word c.call.args 7).toNat = size)
    (retained : ∀ a ∈ initial.allocs, a ∈ c.H.allocs) :
    FrontAllocation initial J (word o.values 0) size := by
  rcases paid.result with fail | ok
  · exact .inl fail.1
  · refine .inr ⟨?_,?_⟩
    · rw [ok.2.1,newSize]
      exact List.mem_cons_self
    · intro n before
      exact (paid.separate ok.1 (retained _ before)) rfl

/-- At block 2 both NULL checks may still be pending. The score allocation
    retains the earlier vocabulary table even when it returns NULL itself. -/
theorem TablePayment.tables {l entry finish c o rs J pages initial vocab}
    (scores : TablePayment l entry finish c o rs J pages) (size : (word c.call.args 7).toNat = 128000)
    (retained : ∀ a ∈ initial.allocs, a ∈ c.H.allocs) (first_ : FrontAllocation initial c.H vocab 256000) :
    TableOwnership initial J ⟨vocab,word o.values 0⟩ := by
  constructor
  · rcases first_ with null | ⟨old,fresh⟩
    · exact .inl null
    · exact .inr ⟨scores.keepsAllocation _ old,fresh⟩
  · exact scores.allocation size retained
  · intro ok nz
    rcases first_ with null | ⟨old,_⟩
    · exact (nz null).elim
    · exact scores.separate ok old

end ProvableZdr.Llama2c.BuildTokenizer.Machine
