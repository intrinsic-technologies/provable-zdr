import ProvableZdr.Llama2c.Musl.Fn.SortTree

namespace ProvableZdr.Llama2c.SortTree
open X86Proofs

/-- The rightmost Leonardo tree and the trees to its left, in increasing rank.
Bit zero denotes the current tree and each higher set bit denotes an earlier tree. -/
inductive Forest (limit : Nat) : Tree → List Tree → Nat → Prop where
  | one (t : Tree) : t.rank ≤ limit → Forest limit t [] 1
  | cons {t prev earlier mask} : Forest limit prev earlier mask → prev.endIdx = t.start →
      t.rank < prev.rank → Forest limit t (prev :: earlier) (2^(prev.rank-t.rank)*mask+1)

theorem Forest.bits {limit t earlier mask} (h : Forest limit t earlier mask) :
    t.rank ≤ limit ∧ mask.testBit 0 = true ∧ mask < 2^(limit+1-t.rank) ∧ earlier.length+t.rank ≤ limit := by
  induction h with
  | one t small =>
    have pos := Nat.one_lt_two_pow (by omega : limit+1-t.rank ≠ 0)
    exact ⟨small,by decide,pos,by simpa⟩
  | @cons t prev earlier mask _ adjacent lt ih =>
    obtain ⟨lim,odd,small,len⟩ := ih
    let gap := prev.rank-t.rank
    have positive : 0 < gap := by dsimp [gap]; omega
    have pow := Nat.one_lt_two_pow (Nat.ne_of_gt positive)
    have cap : 2^(limit+1-t.rank) = 2^gap * 2^(limit+1-prev.rank) := by
      rw [← Nat.pow_add]; congr 1; dsimp [gap]; omega
    have room := Nat.mul_le_mul_left (2^gap) (Nat.succ_le_of_lt small)
    rw [Nat.mul_succ] at room
    refine ⟨Nat.le_trans (Nat.le_of_lt lt) lim, ?_, ?_, ?_⟩
    · change (2^gap*mask+1).testBit 0 = true
      rw [Nat.testBit_two_pow_mul_add mask pow]
      simp [positive]
    · rw [cap]; change 2^gap*mask+1 < _; omega
    · simp only [List.length_cons]; omega

/-- Removing the current tree walks left by exactly its Leonardo size in records. -/
theorem stepson_address {t prev : Tree} (adjacent : prev.endIdx = t.start) (base : BitVec 64) :
    cell base t.root - BitVec.ofNat 64 (16*size t.rank) = cell base prev.root := by
  have p := prev.root_inside
  have s := size_pos t.rank
  have eq : t.root = prev.root + size t.rank := by
    unfold Tree.root Tree.endIdx at *; omega
  rw [eq]
  simp only [cell, Nat.mul_add, BitVec.ofNat_add]
  bv_omega

private theorem lowest_of_bits (x : BitVec 64) (gap : Nat) (small : gap < 64)
    (one : x.getLsbD gap = true) (zeros : ∀ i < gap, x.getLsbD i = false) : lowestSetBit x = gap := by
  have split : List.range 64 = List.range gap ++ gap :: (List.range (63-gap)).map (gap+1+·) := by
    have eq : 64 = gap+1+(63-gap) := by omega
    conv => lhs; rw [eq,List.range_add,List.range_succ]
    simp
  have find : (List.range 64).find? x.getLsbD = some gap := by
    apply List.find?_eq_some_iff_append.mpr
    exact ⟨one,_,_,split,fun i hi => by simp [zeros i (List.mem_range.mp hi)]⟩
  simp [lowestSetBit,find]

/-- On release masks, the low-word BSF consumes the positive gap to the previous
rank. The shifted word is the remaining forest, including its low set bit. -/
theorem uncons_bits {t prev : Tree} {earlier mask} (h : Forest 21 prev earlier mask) (lt : t.rank < prev.rank) :
    let gap := prev.rank - t.rank
    let p := BitVec.ofNat 64 (2^gap*mask+1)
    p ≠ 1 ∧ p-1 ≠ 0 ∧ 0 < gap ∧ gap ≤ 21 ∧ lowestSetBit (p-1) = gap ∧
      p >>> gap = BitVec.ofNat 64 mask := by
  let gap := prev.rank-t.rank
  let scaled := 2^gap*mask
  obtain ⟨lim,odd,small,_⟩ := h.bits
  have g : 0 < gap := by dsimp [gap]; omega
  have hi : gap ≤ 21 := by dsimp [gap]; omega
  have pow := Nat.one_lt_two_pow (Nat.ne_of_gt g)
  have maskPos : 0 < mask := by cases mask with | zero => contradiction | succ n => omega
  have prod : 0 < scaled := Nat.mul_pos (Nat.two_pow_pos gap) maskPos
  have limit := Nat.mul_le_mul_left (2^gap) (Nat.succ_le_of_lt small)
  have expo : gap + (21+1-prev.rank) ≤ 22 := by dsimp [gap]; omega
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) expo
  rw [Nat.pow_add] at bound
  rw [Nat.mul_succ] at limit
  have maskFits : mask < 2^64 := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega : 21+1-prev.rank ≤ 64))
  have fits : scaled+1 < 2^64 := by dsimp [scaled]; omega
  have minus : BitVec.ofNat 64 (scaled+1)-1 = BitVec.ofNat 64 scaled := by rw [BitVec.ofNat_add]; bv_omega
  have val : (BitVec.ofNat 64 scaled).toNat = scaled := Nat.mod_eq_of_lt (by omega)
  have bs (i : Nat) : (BitVec.ofNat 64 scaled).getLsbD i =
      (decide (i ≥ gap) && mask.testBit (i-gap)) := by
    change (BitVec.ofNat 64 scaled).toNat.testBit i = _
    rw [val]; exact Nat.testBit_two_pow_mul
  change BitVec.ofNat 64 (scaled+1) ≠ 1 ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [minus]
  refine ⟨?_,?_,g,hi, lowest_of_bits _ gap (by omega) (by simp [bs,odd])
    (fun i lt => by simp [bs,Nat.not_le_of_lt lt]),?_⟩
  · intro eq; have z := congrArg BitVec.toNat eq
    change (scaled+1) % 2^64 = 1 at z; omega
  · intro eq; rw [eq] at val; change 0=scaled at val; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits,Nat.shiftRight_eq_div_pow]
    change (2^gap*mask+1)/2^gap = mask % 2^64
    rw [Nat.mul_add_div (Nat.two_pow_pos gap),Nat.div_eq_of_lt pow,Nat.add_zero]
    exact (Nat.mod_eq_of_lt maskFits).symm

end ProvableZdr.Llama2c.SortTree

