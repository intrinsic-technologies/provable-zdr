import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptGap

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserProofs Spec Composition Concrete Mallocng

/-- Main's native inline instructions leave the heap and the exact paid
schedule alone. Its heap invariant is read in the reached destination store. -/
theorem heapOnMain {l base turns H} (before : HeapAt l base H)
    (gap : NoReturn l base turns)
    (inv : HeapInv (heapEnv l) (atPrefix l (base++turns)).external H) :
    HeapAt l (base++turns) H := by
  obtain ⟨fixed,k,h⟩ := before.history
  exact ⟨inv,before.base,⟨fixed,k,h.travel turns gap⟩⟩

/-- R's bound is instantiated on the actual heap stored at the sampler cut,
with main's 256,000-byte RDI. The 65-page room bound includes metadata. -/
theorem samplerRoomAt {l ds H} (at_ : At l .sampler (atPrefix l ds)) (heap : HeapAt l ds H)
    (roomR : HeapRoom accounts l) (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    {sp} (space : (atPrefix l ds).external.currentSpace? = some sp) :
    DataRoom (atPrefix l ds).external H (Budget.need 256000) := by
  have size : reg (atPrefix l ds) .rdi = 256000 := at_.2.1.2
  have bound := heap.room (pc:=0x40639d) roomR ex at_.1 (Or.inl rfl)
  dsimp only at bound
  rw [if_neg (by decide : (0x40639d : BitVec 64) ≠ 0x406040),size] at bound
  have bytes : (256000 : BitVec 64).toNat = 256000 := by decide
  rw [bytes] at bound
  rw [show Budget.need 256000 = needPages 256000 by decide +kernel]
  intro proc lim current found
  exact bound (by decide) sp proc lim space current found

/-- The public malloc only pays once. Both the physical receipt and R's
amortized post-tokenizer schedule use the same result register and post-heap. -/
theorem samplerPaid {l ds es I J} (before : HeapAt l ds I) (scheduled : BudgetAt l .sampler I)
    (ret : ReturnedCall l ds es (some 256000))
    (inv : HeapInv (heapEnv l) (atPrefix l es).external J) (base : J.dataBase = I.dataBase)
    (paid : Budget.CallCharge (some 256000) (reg (atPrefix l es) .rax) I J) :
    HeapAt l es J ∧ BudgetAt l .samplerBack J := by
  obtain ⟨fixed,k,h⟩ := before.history
  obtain ⟨mid,done_,earlier,pieces,tail⟩ := scheduled
  exact ⟨⟨inv,base.trans before.base,⟨256000::fixed,k,.fixed h ret before.inv inv paid⟩⟩,
    ⟨mid,done_,earlier,pieces,.fixed tail paid⟩⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
