import ProvableZdr.Llama2c.Launch.HeapCarry

namespace ProvableZdr.Llama2c.ChatLoop
open LinuxUser LinuxUserProofs Composition Composition.Concrete Mallocng

private theorem paid57 (xs : List Nat) :
    (xs.map Budget.need).sum =
      ((xs.filter (· != 57)).map Budget.need).sum + 24 * xs.count 57 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = 57
    · subst x
      simp [ih, Budget.need_small (show 57 ≤ 57 by decide), Nat.mul_add] <;> omega
    · simp [h, ih] <;> omega

/-- Bound the next allocation at a reached chat prefix, including the first
    sorted-table allocation and all 512 possible encode allocations. -/
theorem pagesAtChatAllocation {l : Launch} {H mid built encodes} {spent : List Nat}
    (setup : Budget.Ordinary (firstHeap l) mid beforePieces.reverse 0)
    (vocabulary : Budget.Pieces mid built 32000)
    (calls : Budget.Ordinary built H spent.reverse encodes)
    (issued : spent.filter (· != 57) <+: [256000,4608,512000]) (turns : spent.count 57 + encodes ≤ 512)
    : H.dataPages ≤ 1246890 := by
  have setupPages := setup.allowance
  change mid.dataPages ≤ 0 + 1182901 + 24 * 0 at setupPages
  have piecePages := vocabulary.pages
  change built.dataPages ≤ mid.dataPages + 51244 at piecePages
  have callPages := calls.allowance
  simp only [List.map_reverse, List.sum_reverse, paid57 spent] at callPages
  have paid : ((spent.filter (· != 57)).map Budget.need).sum ≤ 457 := by
    obtain ⟨rest, eqn⟩ := issued
    have total := congrArg (fun xs : List Nat => (xs.map Budget.need).sum) eqn
    simp only [List.map_append,List.sum_append] at total
    change _ = 457 at total
    omega
  omega

/-- At any reached public chat allocation, apply the numerical schedule to
    each recorded heap individually. The request is decoded by the caller. -/
theorem roomAtChatAllocation {l : Launch} {ds n H} (atHeap : HeapAt l ds H)
    (pages : H.dataPages ≤ 1246890) (request : n ≤ 512000)
    (image : (firstHeap l).dataBase ≤ 3)
    (limit : ∀ proc lim, (atPrefix l ds).external.currentProcess? = some proc →
      proc.limits[RLIMIT_DATA]? = some lim → 5368709120 ≤ lim.soft.toNat) :
    dataPages (Memory.space (atPrefix l ds).external) ≤ H.dataBase + H.dataPages ∧
      DataRoom (atPrefix l ds).external H (needPages n) := by
  refine ⟨atHeap.inv.2.2.budget, ?_⟩
  have need : needPages n ≤ 264 := by
    unfold needPages
    split
    · omega
    · split <;> decide
  have base := atHeap.base
  intro proc lim current found
  have available := limit proc lim current found
  change H.dataBase + H.dataPages + needPages n ≤ lim.soft.toNat / 4096
  omega

end ProvableZdr.Llama2c.ChatLoop
