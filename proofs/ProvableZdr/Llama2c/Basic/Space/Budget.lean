import ProvableZdr.Llama2c.Basic.Space.Regions

/-!
# The writable pages of an address space across its updates

`wp s` is the count of an address space's writable non-`growsDown` pages: the fold Linux's
`data_vm` check and the model's `brk` compute (`DataHeadroom`), before excluding shared mappings.
It is the sum of `dp` over the region tree (`wp_eq`). Installing a region adds at most the
region's own count (`wp_mapRegion_le`), unmapping only removes (`wp_unmapPages_le`), and changing
the permissions of `count` pages adds at most `count` (`wp_protect_le`).
-/

namespace ProvableZdr.Llama2c.Basic.Space.Budget

open LinuxUser LinuxUserProofs.Memory.Regions ProvableZdr.Llama2c.Basic.Space.Regions

/-- A region's writable non-stack pages. -/
def dp (r : AddressSpace.Region) : Nat :=
  if r.permissions.write = true ∧ r.growsDown = false then r.pageCount else 0

/-- The writable non-stack pages of an address space. -/
def wp (s : AddressSpace) : Nat :=
  s.regions.foldl (fun n _ r => if r.permissions.write = true ∧ r.growsDown = false then
    n + r.pageCount else n) 0

/-- `dp` summed over a list of entries. -/
def lsum (l : List (Nat × AddressSpace.Region)) : Nat := (l.map fun e => dp e.2).sum

theorem dp_le (r : AddressSpace.Region) : dp r ≤ r.pageCount := by unfold dp; split <;> omega

@[simp] theorem lsum_nil : lsum [] = 0 := rfl
@[simp] theorem lsum_cons (e : Nat × AddressSpace.Region) (l : List (Nat × AddressSpace.Region)) :
    lsum (e :: l) = dp e.2 + lsum l := by simp [lsum]
theorem lsum_append (l l' : List (Nat × AddressSpace.Region)) : lsum (l ++ l') = lsum l + lsum l' := by
  simp [lsum]

theorem foldl_dp (l : List (Nat × AddressSpace.Region)) (a : Nat) :
    l.foldl (fun n e => if e.2.permissions.write = true ∧ e.2.growsDown = false then n + e.2.pageCount
      else n) a = a + lsum l := by
  induction l generalizing a with
  | nil => simp
  | cons e l ih =>
    simp only [List.foldl_cons, lsum_cons, dp]
    split <;> rw [ih] <;> omega

theorem wp_eq (s : AddressSpace) : wp s = lsum s.regions.toList := by
  unfold wp
  rw [Std.TreeMap.foldl_eq_foldl_toList, foldl_dp]
  simp

theorem lsum_perm {l l' : List (Nat × AddressSpace.Region)} (h : l.Perm l') : lsum l = lsum l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [lsum_cons, ih]
  | swap x y l => simp only [lsum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem lsum_filter_le (l : List (Nat × AddressSpace.Region)) (p : Nat × AddressSpace.Region → Bool) :
    lsum (l.filter p) ≤ lsum l := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.filter_cons]
    split <;> simp only [lsum_cons] <;> omega

theorem lsum_insert (t : Std.TreeMap Nat AddressSpace.Region compare) (k : Nat) (v : AddressSpace.Region) :
    lsum (t.insert k v).toList = dp v + lsum (t.toList.filter (fun e => ¬ (k == e.1))) := by
  rw [lsum_perm (Std.TreeMap.toList_insert_perm (t := t) (k := k) (v := v)), lsum_cons]

theorem lsum_insert_le (t : Std.TreeMap Nat AddressSpace.Region compare) (k : Nat) (v : AddressSpace.Region) :
    lsum (t.insert k v).toList ≤ dp v + lsum t.toList := by
  rw [lsum_insert]; have := lsum_filter_le t.toList (fun e => ¬ (k == e.1)); omega

theorem foldl_insert_le (l : List (Nat × AddressSpace.Region))
    (t : Std.TreeMap Nat AddressSpace.Region compare) :
    lsum (l.foldl (fun regions (x : Nat × AddressSpace.Region) => regions.insert x.1 x.2) t).toList ≤
      lsum t.toList + lsum l := by
  induction l generalizing t with
  | nil => simp
  | cons e l ih =>
    rw [List.foldl_cons, lsum_cons]
    have h1 := ih (t.insert e.1 e.2)
    have h2 := lsum_insert_le t e.1 e.2
    omega

theorem dp_slice (r : AddressSpace.Region) (o n : Nat) :
    dp (r.slice o n) = if r.permissions.write = true ∧ r.growsDown = false then n else 0 := rfl

theorem outside_le (r : AddressSpace.Region) (first start count : Nat) :
    lsum (r.outside first start count) ≤ dp r := by
  unfold AddressSpace.Region.outside
  dsimp only
  split
  · simp
  · rename_i h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at h
    rw [lsum_append]
    unfold dp
    split <;> split <;> simp only [lsum_cons, lsum_nil, dp_slice] <;> split <;> omega

theorem lsum_flatMap_outside (l : List (Nat × AddressSpace.Region)) (start count : Nat) :
    lsum (l.flatMap fun x => x.2.outside x.1 start count) ≤ lsum l := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.flatMap_cons, lsum_append, lsum_cons]
    have := outside_le e.2 e.1 start count
    omega

/-- **Unmapping only removes writable pages.** -/
theorem wp_unmapPages_le (s : AddressSpace) (start count : Nat) :
    wp (s.unmapPages start count) ≤ wp s := by
  unfold AddressSpace.unmapPages
  split
  · exact Nat.le_refl _
  · rw [wp_eq, wp_eq]
    have e1 : (fun (regions : Std.TreeMap Nat AddressSpace.Region compare) (x : Nat × AddressSpace.Region) =>
        match x with | (first, region) => regions.insert first region) =
        (fun regions x => regions.insert x.1 x.2) := by
      funext regions x; cases x; rfl
    have e2 : (fun (x : Nat × AddressSpace.Region) => match x with
        | (first, region) => region.outside first start count) =
        (fun x => x.2.outside x.1 start count) := by
      funext x; cases x; rfl
    simp only [e1, e2]
    refine Nat.le_trans (foldl_insert_le _ _) ?_
    have e : lsum (({} : Std.TreeMap Nat AddressSpace.Region compare).toList) = 0 := rfl
    rw [e, Nat.zero_add]
    exact lsum_flatMap_outside _ _ _

/-- **Installing a region adds at most its own writable pages.** -/
theorem wp_mapRegion_le (s : AddressSpace) (start : Nat) (region : AddressSpace.Region)
    (pageAt : Nat → AddressSpace.Page) :
    wp (s.mapRegion start region pageAt) ≤ wp s + dp region := by
  unfold AddressSpace.mapRegion
  split
  · omega
  · have h1 := wp_unmapPages_le s start region.pageCount
    rw [wp_eq, wp_eq] at h1
    rw [wp_eq, wp_eq]
    have h2 := lsum_insert_le (s.unmapPages start region.pageCount).regions start region
    exact Nat.le_trans h2 (by omega)

theorem wp_mapPages_le (s : AddressSpace) (start backing count : Nat) (perm : AddressSpace.Permissions)
    (kind : AddressSpace.BackingKind) (growsDown : Bool) :
    wp (s.mapPages start backing count perm kind growsDown) ≤
      wp s + dp { pageCount := count, permissions := perm, kind, growsDown } :=
  wp_mapRegion_le _ _ _ _


/-! ## Splits and permission changes -/

theorem lsum_filter_key (L : List (Nat × AddressSpace.Region))
    (hd : L.Pairwise (fun a b => a.1 ≠ b.1)) {k : Nat} {v : AddressSpace.Region} (hm : (k, v) ∈ L) :
    lsum (L.filter (fun e => ¬ (k == e.1))) + dp v = lsum L := by
  induction L with
  | nil => cases hm
  | cons e L ih =>
    rw [List.pairwise_cons] at hd
    rcases List.mem_cons.1 hm with he | hm'
    · subst he
      have keep : L.filter (fun e => ¬ (k == e.1)) = L := List.filter_eq_self.2 fun x hx => by
        have := hd.1 x hx; simp only [beq_iff_eq, decide_eq_true_eq]; exact this
      rw [List.filter_cons_of_neg (by simp), keep, lsum_cons]; dsimp only; omega
    · have ne : e.1 ≠ k := hd.1 (k, v) hm'
      rw [List.filter_cons_of_pos (by simpa [beq_iff_eq] using fun h => ne h.symm), lsum_cons, lsum_cons]
      have := ih hd.2 hm'
      omega

theorem filter_key_none (L : List (Nat × AddressSpace.Region)) {k : Nat} (hn : ∀ e ∈ L, e.1 ≠ k) :
    L.filter (fun e => ¬ (k == e.1)) = L :=
  List.filter_eq_self.2 fun x hx => by
    have := hn x hx; simp only [beq_iff_eq, decide_eq_true_eq]; exact fun h => this h.symm

theorem distinct_keys (t : Std.TreeMap Nat AddressSpace.Region compare) :
    t.toList.Pairwise (fun a b => a.1 ≠ b.1) :=
  (Std.TreeMap.distinct_keys_toList (t := t)).imp fun h e => h (by rw [e]; exact Nat.compare_eq_eq.2 rfl)

/-- **Splitting a region keeps the writable pages.** -/
theorem wp_splitAt (s : AddressSpace) (cut : Nat) (ord : Ordered s) :
    wp (s.splitAt cut) = wp s := by
  unfold AddressSpace.splitAt
  cases atCut : s.region? cut with
  | none => rfl
  | some pair =>
    obtain ⟨first, region⟩ := pair
    obtain ⟨mem, lo, hi⟩ := region?_eq_some _ _ _ atCut
    dsimp only at lo hi ⊢
    by_cases eq : cut = first
    · subst eq; simp
    simp only [beq_iff_eq, eq, ↓reduceIte]
    rw [wp_eq, wp_eq, lsum_insert]
    -- the inner insert, filtered by the cut
    have hperm := (Std.TreeMap.toList_insert_perm (t := s.regions) (k := first)
      (v := region.slice 0 (cut - first))).filter (fun e => ¬ (cut == e.1))
    rw [lsum_perm hperm]
    have nocut : ∀ e ∈ s.regions.toList.filter (fun e => ¬ (first == e.1)), e.1 ≠ cut := by
      intro e he hec
      have em := (List.mem_filter.1 he).1
      have lt : first < e.1 := by omega
      have := ordered_region_before _ ord (first, region) e mem em lt
      dsimp only at this; omega
    rw [List.filter_cons_of_pos (by simpa [beq_iff_eq] using eq), lsum_cons, filter_key_none _ nocut]
    have hrest := lsum_filter_key s.regions.toList (distinct_keys s.regions) mem
    simp only [dp_slice]
    unfold dp at hrest
    by_cases hc : region.permissions.write = true ∧ region.growsDown = false
    · simp only [hc, and_self, ↓reduceIte] at hrest ⊢; omega
    · simp only [hc, ↓reduceIte] at hrest ⊢; omega

theorem wp_atChange (s : AddressSpace) (cut : Nat) (p : AddressSpace.Permissions) (ord : Ordered s) :
    wp (atChange s cut p) = wp s := by
  unfold atChange; split
  · exact wp_splitAt s cut ord
  · rfl

/-- Disjoint ordered intervals inside a window take at most its width. -/
theorem window_sum (l : List (Nat × AddressSpace.Region))
    (ord : l.Pairwise (fun a b => a.1 + a.2.pageCount ≤ b.1)) (lo hi : Nat) :
    (l.map fun e => if lo ≤ e.1 ∧ e.1 + e.2.pageCount ≤ hi then e.2.pageCount else 0).sum ≤ hi - lo := by
  induction l generalizing lo with
  | nil => simp
  | cons h t ih =>
    rw [List.pairwise_cons] at ord
    simp only [List.map_cons, List.sum_cons]
    split
    · rename_i hin
      have same : (t.map fun e => if lo ≤ e.1 ∧ e.1 + e.2.pageCount ≤ hi then e.2.pageCount else 0) =
          (t.map fun e => if h.1 + h.2.pageCount ≤ e.1 ∧ e.1 + e.2.pageCount ≤ hi then e.2.pageCount else 0) := by
        apply List.map_congr_left
        intro e he
        have := ord.1 e he
        by_cases c : e.1 + e.2.pageCount ≤ hi
        · rw [if_pos ⟨by omega, c⟩, if_pos ⟨this, c⟩]
        · rw [if_neg (fun x => c x.2), if_neg (fun x => c x.2)]
      rw [same]
      have := ih ord.2 (h.1 + h.2.pageCount)
      omega
    · have := ih ord.2 lo
      omega

/-- **Changing the permissions of `count` pages adds at most `count` writable pages.** -/
theorem wp_protect_le (s : AddressSpace) (start count : Nat) (p : AddressSpace.Permissions)
    (ord : Ordered s) : wp (s.protectPages start count p) ≤ wp s + count := by
  unfold AddressSpace.protectPages AddressSpace.modifyRegions
  dsimp only
  split
  · omega
  · let a := atChange s start p
    let b := atChange a (start + count) p
    let f := fun (first : Nat) (r : AddressSpace.Region) =>
      if start ≤ first && first < start + count then {r with permissions := p} else r
    change wp ({b with regions := b.regions.map f} : AddressSpace) ≤ wp s + count
    have ha := atChange_spec s start p ord
    have hb := atChange_spec a (start + count) p ha.1
    have wa : wp a = wp s := wp_atChange s start p ord
    have wb : wp b = wp a := wp_atChange a _ p ha.1
    rw [← wa, ← wb, wp_eq, wp_eq]
    show lsum (b.regions.map f).toList ≤ _
    rw [Std.TreeMap.toList_map]
    have each : ∀ e ∈ b.regions.toList, dp (f e.1 e.2) ≤ dp e.2 +
        (if start ≤ e.1 ∧ e.1 + e.2.pageCount ≤ start + count then e.2.pageCount else 0) := by
      intro e em
      dsimp only [f]
      by_cases ins : start ≤ e.1 ∧ e.1 < start + count
      · rw [if_pos (by simp [ins.1, ins.2])]
        by_cases fit : e.1 + e.2.pageCount ≤ start + count
        · rw [if_pos ⟨ins.1, fit⟩]
          have := dp_le ({e.2 with permissions := p} : AddressSpace.Region)
          simp only at this; omega
        · have hp := hb.2.2 e em ins.2 (by omega)
          have eq : ({e.2 with permissions := p} : AddressSpace.Region) = e.2 := by
            rw [← hp]
          rw [eq]; omega
      · rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ins)]; omega
    have hsum : ∀ (L : List (Nat × AddressSpace.Region)), (∀ e ∈ L, e ∈ b.regions.toList) →
        lsum (L.map fun e => (e.1, f e.1 e.2)) ≤ lsum L +
          (L.map fun e => if start ≤ e.1 ∧ e.1 + e.2.pageCount ≤ start + count then e.2.pageCount
            else 0).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons e L ih =>
        simp only [List.map_cons, lsum_cons, List.sum_cons]
        have := each e (hL e List.mem_cons_self)
        have := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
        omega
    have w := window_sum b.regions.toList hb.1 start (start + count)
    have := hsum b.regions.toList (fun e he => he)
    omega

end ProvableZdr.Llama2c.Basic.Space.Budget
