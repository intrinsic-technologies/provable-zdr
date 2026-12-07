import ProvableZdr.Mallocng.Model

/-!
# Cyclic rings as lists

mallocng's rings (`ctx.active[sc]`, `ctx.free_meta_head`) are lists, head first, whose members
link to their cyclic neighbours (`HeapWF.ringLinked`, `freeLinked`). This module proves how the
neighbours change when a member is removed (`dequeue`): only the removed member's two neighbours
get new links, to each other.
-/

namespace ProvableZdr.Mallocng

theorem mod_succ_cases {a m : Nat} (h : a < m) : (a + 1) % m = if a + 1 = m then 0 else a + 1 := by
  split
  · next he => rw [he, Nat.mod_self]
  · next hne => exact Nat.mod_eq_of_lt (by omega)

theorem mod_pred_cases {a m : Nat} (h : a < m) : (a + m - 1) % m = if a = 0 then m - 1 else a - 1 := by
  split
  · next he => subst he; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · next hne =>
    rw [show a + m - 1 = (a - 1) + m by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

theorem getD_of_lt {L : List (BitVec 64)} {i : Nat} (h : i < L.length) (d : BitVec 64) :
    L.getD i d = L[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem getD_eraseIdx {L : List (BitVec 64)} {k t : Nat} (hk : k < L.length)
    (ht : t < L.length - 1) :
    (L.eraseIdx k).getD t 0 = L.getD (if t < k then t else t + 1) 0 := by
  have hlen : (L.eraseIdx k).length = L.length - 1 := by
    rw [List.length_eraseIdx, if_pos hk]
  rw [getD_of_lt (by omega)]
  rw [List.getElem_eraseIdx]
  split
  · rw [getD_of_lt (by omega)]
  · rw [getD_of_lt (by omega)]

/-- The index arithmetic of removing member `k` of a cyclic list of `n ≥ 2`: the new successor
of new position `j` is the old successor of its old position `i`, except for `g`'s predecessor,
whose new successor is `g`'s successor (and symmetrically for predecessors). -/
theorem cyc_succ_idx {n k j : Nat} (hk : k < n) (h2 : 2 ≤ n) (hj : j < n - 1) :
    (if (j + 1) % (n - 1) < k then (j + 1) % (n - 1) else (j + 1) % (n - 1) + 1) =
      (if (if j < k then j else j + 1) = (k + n - 1) % n then (k + 1) % n
        else ((if j < k then j else j + 1) + 1) % n) := by
  rw [mod_succ_cases (a := j) (m := n - 1) hj, mod_pred_cases hk, mod_succ_cases hk]
  by_cases hjk : j < k
  · simp only [hjk, ite_true]
    rw [mod_succ_cases (a := j) (m := n) (by omega)]
    repeat' split
    all_goals omega
  · simp only [hjk, ite_false]
    rw [mod_succ_cases (a := j + 1) (m := n) (by omega)]
    repeat' split
    all_goals omega

theorem cyc_pred_idx {n k j : Nat} (hk : k < n) (h2 : 2 ≤ n) (hj : j < n - 1) :
    (if (j + (n - 1) - 1) % (n - 1) < k then (j + (n - 1) - 1) % (n - 1)
      else (j + (n - 1) - 1) % (n - 1) + 1) =
      (if (if j < k then j else j + 1) = (k + 1) % n then (k + n - 1) % n
        else ((if j < k then j else j + 1) + n - 1) % n) := by
  rw [mod_pred_cases (a := j) (m := n - 1) hj, mod_pred_cases hk, mod_succ_cases hk]
  by_cases hjk : j < k
  · simp only [hjk, ite_true]
    rw [mod_pred_cases (a := j) (m := n) (by omega)]
    repeat' split
    all_goals omega
  · simp only [hjk, ite_false]
    rw [mod_pred_cases (a := j + 1) (m := n) (by omega)]
    repeat' split
    all_goals omega

/-- **Removing member `k` of a cyclic list.** Position `j` of the new list holds old position
`i`; its new cyclic successor and predecessor are the old ones, except at `k`'s neighbours. -/
theorem cyc_erase {L : List (BitVec 64)} {k : Nat} (hk : k < L.length) (h2 : 2 ≤ L.length)
    {j : Nat} (hj : j < L.length - 1) :
    (L.eraseIdx k).getD j 0 = L.getD (if j < k then j else j + 1) 0 ∧
    (L.eraseIdx k).getD ((j + 1) % (L.length - 1)) 0 =
      (if (if j < k then j else j + 1) = (k + L.length - 1) % L.length then
        L.getD ((k + 1) % L.length) 0
      else L.getD (((if j < k then j else j + 1) + 1) % L.length) 0) ∧
    (L.eraseIdx k).getD ((j + (L.length - 1) - 1) % (L.length - 1)) 0 =
      (if (if j < k then j else j + 1) = (k + 1) % L.length then
        L.getD ((k + L.length - 1) % L.length) 0
      else L.getD (((if j < k then j else j + 1) + L.length - 1) % L.length) 0) := by
  refine ⟨getD_eraseIdx hk hj, ?_, ?_⟩
  · rw [getD_eraseIdx hk (Nat.mod_lt _ (by omega)), cyc_succ_idx hk h2 hj]
    exact apply_ite (fun x => L.getD x 0) _ _ _
  · rw [getD_eraseIdx hk (Nat.mod_lt _ (by omega)), cyc_pred_idx hk h2 hj]
    exact apply_ite (fun x => L.getD x 0) _ _ _

end ProvableZdr.Mallocng
