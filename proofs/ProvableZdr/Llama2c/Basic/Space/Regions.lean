import LinuxUserProofs.Memory.Regions

namespace ProvableZdr.Llama2c.Basic.Space.Regions
open LinuxUser LinuxUserProofs.Memory.Regions

abbrev Ordered (s : AddressSpace) :=
  s.regions.toList.Pairwise (fun a b => a.1 + a.2.pageCount ≤ b.1)

abbrev Boundary (s : AddressSpace) (cut : Nat) :=
  ∀ e ∈ s.regions.toList, e.1 < cut → cut < e.1 + e.2.pageCount → False

/-- Splitting a VMA changes the interval index and the right fragment's file
offset together. Every page keeps exactly its mapping, including its file offset. -/
theorem splitAt (s : AddressSpace) (cut : Nat) (ord : Ordered s) :
    Ordered (s.splitAt cut) ∧ Boundary (s.splitAt cut) cut ∧
    ∀ q, (s.splitAt cut).mapping? q = s.mapping? q := by
  unfold AddressSpace.splitAt
  cases atCut : s.region? cut with
  | none =>
    refine ⟨ord, ?_, fun _ => rfl⟩
    intro e mem l r
    rw [region?_of_mem _ ord e mem cut ⟨by omega, r⟩] at atCut
    contradiction
  | some pair =>
    obtain ⟨first, region⟩ := pair
    obtain ⟨mem, lo, hi⟩ := region?_eq_some _ _ _ atCut
    dsimp only at lo hi
    by_cases eq : cut = first
    · subst first
      simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨ord, ?_, fun _ => trivial⟩
      intro e em l r
      have before := ordered_region_before _ ord e (cut, region) em mem l
      omega
    simp only [beq_iff_eq, eq, ↓reduceIte]
    let left := region.slice 0 (cut - first)
    let right := region.slice (cut - first) (region.pageCount - (cut - first))
    let s' := {s with regions := (s.regions.insert first left).insert cut right}
    have lsize : left.pageCount = cut - first := rfl
    have rsize : right.pageCount = region.pageCount - (cut - first) := rfl
    have parts (e : Nat × AddressSpace.Region) :
        e ∈ s'.regions.toList ↔ (cut, right) = e ∨ (first, left) = e ∨
          (cut ≠ e.1 ∧ first ≠ e.1 ∧ e ∈ s.regions.toList) := by
      change e ∈ ((s.regions.insert first left).insert cut right).toList ↔ _
      rw [insert_regions_member, insert_regions_member]
      constructor
      · rintro (h | ⟨h, h' | h'⟩)
        · exact .inl h
        · exact .inr (.inl h')
        · exact .inr (.inr ⟨h,h'⟩)
      · rintro (h | h | h)
        · exact .inl h
        · subst e; exact .inr ⟨eq, .inl rfl⟩
        · exact .inr ⟨h.1, .inr h.2⟩
    have away (e : Nat × AddressSpace.Region) (em : e ∈ s.regions.toList) (ne : first ≠ e.1) :
        e.1 + e.2.pageCount ≤ first ∨ first + region.pageCount ≤ e.1 := by
      rcases Nat.lt_or_gt_of_ne ne with h | h
      · exact .inr (ordered_region_before _ ord (first, region) e mem em h)
      · exact .inl (ordered_region_before _ ord e (first, region) em mem h)
    have ord' : Ordered s' := by
      apply Std.TreeMap.ordered_keys_toList.imp_of_mem
      intro a b am bm lt
      have lt := Nat.compare_eq_lt.mp lt
      rcases (parts a).mp am with rfl | rfl | ⟨_, na, am⟩ <;>
        rcases (parts b).mp bm with rfl | rfl | ⟨_, nb, bm⟩ <;>
        first | exact ordered_region_before _ ord a b am bm lt |
          (try have := away _ am na); (try have := away _ bm nb); dsimp only at *; omega
    change Ordered s' ∧ Boundary s' cut ∧ _
    refine ⟨ord', ?_, ?_⟩
    · intro e em l r
      rcases (parts e).mp em with rfl | rfl | ⟨_, ne, em⟩
      · exact (Nat.lt_irrefl _ l)
      · dsimp only at r; omega
      · have := away _ em ne; omega
    intro q
    change s'.mapping? q = s.mapping? q
    unfold AddressSpace.mapping?
    change (do let d ← s.pages.get? q; let (a,r) ← s'.region? q; return r.mapping (q-a) d) = _
    cases data : s.pages.get? q with
    | none => rfl
    | some d =>
      cases old : s.region? q with
      | none =>
        have empty : s'.region? q = none := by
          cases res : s'.region? q with
          | none => rfl
          | some e =>
            obtain ⟨em, el, er⟩ := region?_eq_some _ _ _ res
            rcases (parts e).mp em with rfl | rfl | ⟨_, _, em⟩
            · dsimp only at el er
              rw [region?_of_mem _ ord _ mem q ⟨by dsimp only; omega, by dsimp only; omega⟩] at old; contradiction
            · dsimp only at el er
              rw [region?_of_mem _ ord _ mem q ⟨by dsimp only; omega, by dsimp only; omega⟩] at old; contradiction
            · rw [region?_of_mem _ ord _ em q ⟨el,er⟩] at old; contradiction
        rw [empty]
      | some e =>
        obtain ⟨em, el, er⟩ := region?_eq_some _ _ _ old
        by_cases ne : first = e.1
        · obtain rfl : e = (first, region) := by
            obtain ⟨key, v⟩ := e
            dsimp only at ne; subst key
            congr 1
            exact Option.some.inj ((Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp em).symm.trans
              (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem))
          dsimp only at el er
          by_cases lower : q < cut
          · rw [region?_of_mem _ ord' (first,left) ((parts _).mpr (.inr (.inl rfl))) q
                ⟨el, by dsimp only; omega⟩]
            change some (left.mapping (q-first) d) = some _
            rw [show left = _ from rfl, slice_mapping, Nat.zero_add]
          · rw [region?_of_mem _ ord' (cut,right) ((parts _).mpr (.inl rfl)) q
                ⟨by omega, by dsimp only; omega⟩]
            change some (right.mapping (q-cut) d) = some _
            rw [show right = _ from rfl, slice_mapping,
              show cut - first + (q - cut) = q - first by omega]
        · have far := away e em ne
          have nc : cut ≠ e.1 := by omega
          rw [region?_of_mem _ ord' e ((parts _).mpr (.inr (.inr ⟨nc,ne,em⟩))) q ⟨el,er⟩]

theorem splitRange (s : AddressSpace) (start count : Nat) (ord : Ordered s) (q : Nat) :
    (s.splitRange start count).mapping? q = s.mapping? q := by
  unfold AddressSpace.splitRange
  split
  · rfl
  · have a := splitAt s start ord
    exact ((splitAt _ _ a.1).2.2 q).trans (a.2.2 q)

def atChange (s : AddressSpace) (cut : Nat) (p : AddressSpace.Permissions) :=
  if (s.region? cut).any (fun (_,r) => ({r with permissions := p} : AddressSpace.Region) != r)
  then s.splitAt cut else s

theorem atChange_spec (s : AddressSpace) (cut : Nat) (p : AddressSpace.Permissions)
    (ord : Ordered s) :
    let after := atChange s cut p
    Ordered after ∧ (∀ q, after.mapping? q = s.mapping? q) ∧
      ∀ e ∈ after.regions.toList, e.1 < cut → cut < e.1 + e.2.pageCount → e.2.permissions = p := by
  unfold atChange
  split
  · have h := splitAt s cut ord
    exact ⟨h.1, h.2.2, fun e em l r => False.elim (h.2.1 e em l r)⟩
  · rename_i same
    refine ⟨ord, fun _ => rfl, ?_⟩
    intro e em l r
    rw [region?_of_mem _ ord e em cut ⟨by omega, r⟩] at same
    simp only [Option.any_some, bne_iff_ne] at same
    exact (congrArg AddressSpace.Region.permissions (Classical.byContradiction same)).symm

private theorem map_regions (s : AddressSpace) (f : Nat → AddressSpace.Region → AddressSpace.Region)
    (size : ∀ a r, (f a r).pageCount = r.pageCount) (q : Nat) :
    ({s with regions := s.regions.map f} : AddressSpace).region? q =
      (s.region? q).map (fun (a,r) => (a, f a r)) := by
  unfold AddressSpace.region?
  simp only [getEntryLE?_eq_findRev?, Std.TreeMap.toList_map, List.findRev?_eq_find?_reverse,
    ← List.map_reverse, List.find?_map, Function.comp_def]
  cases h : s.regions.toList.reverse.find? (fun e => decide (e.1 ≤ q)) with
  | none => rfl
  | some e =>
    simp only [Option.map_some, Option.filter_some, size]
    split <;> rfl

/-- The full mapping outside the requested pages and the only possible change
inside. This also applies to the processed prefix of a failed mprotect. -/
theorem protectPages (s : AddressSpace) (start count : Nat) (p : AddressSpace.Permissions)
    (ord : Ordered s) (q : Nat) :
    let before := s.mapping? q
    let after := (s.protectPages start count p).mapping? q
    (q < start ∨ start + count ≤ q → after = before) ∧
      (after = before ∨ after = before.map fun m => {m with permissions := p}) := by
  unfold AddressSpace.protectPages AddressSpace.modifyRegions
  dsimp only
  split
  · exact ⟨fun _ => rfl, .inl rfl⟩
  · let a := atChange s start p
    let b := atChange a (start + count) p
    let f := fun (first : Nat) (r : AddressSpace.Region) =>
      if start ≤ first && first < start + count then {r with permissions := p} else r
    let out := ({b with regions := b.regions.map f} : AddressSpace).mapping? q
    change (q < start ∨ start + count ≤ q → out = s.mapping? q) ∧
      (out = s.mapping? q ∨ out = (s.mapping? q).map fun m => {m with permissions := p})
    unfold out
    have ha := atChange_spec s start p ord
    have hb := atChange_spec a (start + count) p ha.1
    have before : b.mapping? q = s.mapping? q := (hb.2.1 q).trans (ha.2.1 q)
    rw [← before]
    have size (i r) : (f i r).pageCount = r.pageCount := by dsimp only [f]; split <;> rfl
    have mr := map_regions b f size q
    unfold AddressSpace.mapping?
    dsimp only
    rw [mr]
    cases data : b.pages.get? q with
    | none => exact ⟨fun _ => rfl, .inl rfl⟩
    | some d =>
      cases h : b.region? q with
      | none => exact ⟨fun _ => rfl, .inl rfl⟩
      | some e =>
        obtain ⟨first,r⟩ := e
        obtain ⟨em, l, u⟩ := region?_eq_some b q _ h
        dsimp only at l u
        by_cases inside : start ≤ first ∧ first < start + count
        · have changeR : f first r = {r with permissions := p} := by simp [f, inside.1, inside.2]
          constructor
          · intro outside
            have hp := hb.2.2 (first,r) em inside.2 (by dsimp only; omega)
            change some ((f first r).mapping (q-first) d) = some (r.mapping (q-first) d)
            rw [changeR, ← hp]
          · apply Or.inr
            change some ((f first r).mapping (q-first) d) = some _
            rw [changeR]; rfl
        · have unchanged : f first r = r := by simp [f, Bool.and_eq_true, inside]
          have same : some ((f first r).mapping (q-first) d) = some (r.mapping (q-first) d) :=
            congrArg (fun r : AddressSpace.Region => some (r.mapping (q-first) d)) unchanged
          exact ⟨fun _ => same, .inl same⟩

theorem protectOrdered (s : AddressSpace) (start count : Nat) (p : AddressSpace.Permissions)
    (ord : Ordered s) : Ordered (s.protectPages start count p) := by
  unfold AddressSpace.protectPages AddressSpace.modifyRegions
  dsimp only
  split
  · exact ord
  · let a := atChange s start p
    let b := atChange a (start + count) p
    let f := fun (first : Nat) (r : AddressSpace.Region) =>
      if start ≤ first && first < start + count then {r with permissions := p} else r
    have hb := (atChange_spec a (start + count) p (atChange_spec s start p ord).1).1
    change (b.regions.map f).toList.Pairwise _
    rw [Std.TreeMap.toList_map, List.pairwise_map]
    apply hb.imp
    intro x y h
    change x.1 + (f x.1 x.2).pageCount ≤ y.1
    dsimp [f]; split <;> exact h

end ProvableZdr.Llama2c.Basic.Space.Regions
