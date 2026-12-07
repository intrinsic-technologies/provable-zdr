import ProvableZdr.Mallocng.Rings

/-! Rotating a mallocng ring changes the index of its first member, while the
predecessor and successor of every meta in the ring stay the same. -/

namespace ProvableZdr.Mallocng.AllocSlot

private theorem movedIndex {a : BitVec 64} {rest : List (BitVec 64)} {i : Nat}
    (hi : i < rest.length + 1) :
    (rest ++ [a]).getD i 0 = (a :: rest).getD ((i + 1) % (rest.length + 1)) 0 := by
  by_cases inside : i < rest.length
  · rw [Nat.mod_eq_of_lt (by omega), getD_of_lt (by simp; omega), getD_of_lt (by simp; omega)]
    exact List.getElem_append_left inside
  · have eq : i = rest.length := by omega
    subst i; simp [List.getD_eq_getElem?_getD]

private theorem shiftPredecessor {n i : Nat} (hi : i < n) :
    (((i + n - 1) % n + 1) % n) = (((i + 1) % n + n - 1) % n) := by
  have pos : 0 < n := by omega
  rw [mod_succ_cases (Nat.mod_lt _ pos), mod_pred_cases (Nat.mod_lt _ pos),
    mod_pred_cases hi, mod_succ_cases hi]
  grind

theorem rotated_links {E H sc a rest} (wf : HeapWF E H) (ring : H.rings sc = a :: rest)
    (i : Nat) (hi : i < (rest ++ [a]).length) : ∃ g ∈ H.metas,
    g.addr = (rest ++ [a])[i] ∧ g.prev = (rest ++ [a]).getD ((i + (rest ++ [a]).length - 1) % (rest ++ [a]).length) 0 ∧
    g.next = (rest ++ [a]).getD ((i + 1) % (rest ++ [a]).length) 0 := by
  let n := rest.length + 1
  have pos : 0 < n := Nat.zero_lt_succ _
  have size : (H.rings sc).length = n := by rw [ring]; rfl
  have size' : (rest ++ [a]).length = n := by simp [n]
  have ix : i < n := size' ▸ hi
  let j := (i + 1) % n
  have hj : j < n := Nat.mod_lt _ pos
  obtain ⟨g, hg, addr, prev, next⟩ := wf.ringLinked sc j (size ▸ hj)
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · rw [← getD_of_lt (d := 0) hi, movedIndex ix, ← ring]
    exact addr.trans (getD_of_lt (d := 0) (size ▸ hj)).symm
  · rw [size', movedIndex (Nat.mod_lt _ pos), shiftPredecessor ix, ← ring]
    simpa only [size] using prev
  · rw [size', movedIndex (Nat.mod_lt _ pos), ← ring]
    simpa only [size] using next

end ProvableZdr.Mallocng.AllocSlot
