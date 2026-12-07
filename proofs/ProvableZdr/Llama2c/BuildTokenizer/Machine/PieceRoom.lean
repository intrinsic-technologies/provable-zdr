import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SiteFacts

/-! The tokenizer's amortized heap account while it allocates its pieces,
and the `RLIMIT_DATA` room it leaves for every allocator call. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open LinuxUser LinuxUserProofs Mallocng Composition Composition.Concrete ProvableZdr.Llama2c.Main.BuildTokenizerSampler

/-- R's history up to the pieces, then `k` successful small piece allocations. -/
structure PieceAccount (l : Launch) (H : HeapState) (k : Nat) : Prop where
  history : ∃ mid, Budget.Ordinary (firstHeap l) mid beforePieces.reverse 0 ∧ Budget.Pieces mid H k
  base : H.dataBase ≤ 3

theorem PieceAccount.pages {l H k} (h : PieceAccount l H k) (le : k ≤ 32000) :
    H.dataPages ≤ beforeSamplerPages := by
  obtain ⟨mid,early,pieces⟩ := h.history
  have a := early.allowance
  have b := pieces.pages
  have zero : (firstHeap l).dataPages = 0 := rfl
  simp only [zero,Nat.zero_add,Nat.mul_zero,Nat.add_zero] at a
  unfold beforeSamplerPages
  have mono : 24 * (k + 28) / 15 ≤ 24 * (32000 + 28) / 15 := Nat.div_le_div_right (by omega)
  omega

/-- Any allocator call during the pieces fits under the launch's data limit. -/
theorem PieceAccount.room {l H k} (h : PieceAccount l H k) (le : k ≤ 32000) {m : KernelData}
    (limit : DataLimitAt m) {need : Nat} (small : need ≤ 76000) : DataRoom m H need := by
  intro proc lim selected limits
  have pages := h.pages le
  rw [beforeSamplerPages_eq] at pages
  have soft := limit proc lim selected limits
  change 5368709120 ≤ lim.soft.toNat at soft
  change H.dataBase + H.dataPages + need ≤ lim.soft.toNat / 4096
  have := h.base
  omega

/-- A successful small piece allocation extends the account. -/
theorem PieceAccount.step {l H J k r n} (h : PieceAccount l H k) (small : n ≤ 28) (ok : r ≠ 0)
    (charge : Budget.CallCharge (some n) r H J) (base : J.dataBase = H.dataBase) : PieceAccount l J (k+1) := by
  obtain ⟨mid,early,pieces⟩ := h.history
  exact ⟨⟨mid,early,.step pieces small ok charge⟩,base ▸ h.base⟩

/-- A free keeps the page count, so a mid-history free keeps the bound. -/
theorem PieceAccount.pagesAfterFree {l H J k r} (h : PieceAccount l H k) (le : k ≤ 32000)
    (charge : Budget.CallCharge none r H J) : J.dataPages ≤ beforeSamplerPages :=
  charge ▸ h.pages le

end ProvableZdr.Llama2c.BuildTokenizer.Machine
