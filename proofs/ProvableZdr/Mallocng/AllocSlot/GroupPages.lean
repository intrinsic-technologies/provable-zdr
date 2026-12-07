import ProvableZdr.Mallocng.AllocSlot.GroupSize

namespace ProvableZdr.Mallocng.AllocSlot

/-- The allocator always nests the groups serving tokenizer pieces. Each of
these groups holds at least fifteen pieces before another group is needed. -/
theorem pieceGroupCount (sc usage : Nat) (cls : sc≤1) :
    15≤groupCount sc usage ∧ (sizeClass sc*groupCount sc usage+1)*16≤2048 := by
  rw [groupCount_cap sc usage]
  have all : ∀ c, c<2 → ∀ u, u<129 → 15≤groupCount c u ∧ (sizeClass c*groupCount c u+1)*16≤2048 := by decide +kernel
  exact all _ (by omega) _ (by omega)

/-- Every possible mapped class on a tokenizer or encode allocation, including
the three recursive parent classes, needs at most sixteen group pages. -/
theorem smallGroupPages (sc usage count : Nat) (cls : sc≤23)
    (counts : count=groupCount sc usage ∨ count=2 ∨ count=3 ∨ count=5) :
    (16*(sizeClass sc*count)+16+4095)/4096≤16 := by
  have size : sizeClass sc≤127 := (show ∀ c, c<24 → sizeClass c≤127 by decide) _ (by omega)
  have cap : count≤32 := by
    rcases counts with h | rfl | rfl | rfl
    · rw [h]; exact (groupCount_facts sc usage (by omega)).2.1
    all_goals decide
  have units := Nat.mul_le_mul size cap
  omega

/-- Packing for the two small classes during tokenizer construction. Only the
last group in each class can still have space when the next piece arrives. -/
theorem pieceGroups_le {small medium filledSmall filledMedium : Nat}
    (smallUsed : 15*(small-1)≤filledSmall) (mediumUsed : 15*(medium-1)≤filledMedium)
    (pieces : filledSmall+filledMedium≤32000) : small+medium≤2135 := by omega

/-- One newly needed small group can incur up to four metadata allocations
along the recursion chain (two data pages each) and one sixteen-page mapping. -/
theorem smallCallPages {frames mapped increase : Nat} (depth : frames≤4) (pages : mapped≤16)
    (effect : increase≤2*frames+mapped) : increase≤24 := by omega

/-- Budget after separating individually mapped payload pages from overhead.
Successful releases count once, at allocation time, including at teardown. -/
theorem releaseOverhead_le {small medium piecesSmall piecesMedium encodes fixed overhead : Nat}
    (smallUsed : 15*(small-1)≤piecesSmall) (mediumUsed : 15*(medium-1)≤piecesMedium)
    (pieces : piecesSmall+piecesMedium≤32000) (turns : encodes≤512) (fixedCalls : fixed≤33)
    (charged : overhead≤24*(small+medium)+24*encodes+264*fixed) :
    overhead≤72240 ∧ overhead≤81875 := by
  have := pieceGroups_le smallUsed mediumUsed pieces
  omega

end ProvableZdr.Mallocng.AllocSlot
