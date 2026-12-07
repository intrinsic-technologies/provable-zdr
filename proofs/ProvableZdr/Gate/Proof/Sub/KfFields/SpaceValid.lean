import LinuxUserProofs.Memory.Regions

/-! # Address-space validity as three per-page facts

`AddressSpace.valid` folds the region table and compares a count with the page table. The
one-step proofs work with the equivalent `SpaceValid.Good`:

* `Ordered`: every region is nonempty and the regions are disjoint in ascending order;
* `Exact`: a virtual page is stored exactly when a region covers it;
* `Shown`: a stored page outside a private file region shows its file.

`valid_iff` proves the equivalence. Given the ordering, the stored keys and the covered pages
are duplicate-free lists, and the count clause compares their lengths. -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValid
open LinuxUser LinuxUserProofs.Memory.Regions

/-- A private file kind, at any file offset. -/
def PrivateFile : AddressSpace.BackingKind → Prop
  | .privateFile _ => True
  | _ => False

/-- Every region is nonempty and the regions are disjoint in ascending order. -/
def Ordered (sp : AddressSpace) : Prop :=
  (∀ e ∈ sp.regions.toList, 0 < e.2.pageCount) ∧
    sp.regions.toList.Pairwise (fun a b => a.1 + a.2.pageCount ≤ b.1)

/-- A virtual page is stored exactly when a region covers it. -/
def Exact (sp : AddressSpace) : Prop :=
  ∀ q, sp.pages.contains q = (sp.region? q).isSome

/-- A stored page outside a private file region shows its file. -/
def Shown (sp : AddressSpace) : Prop :=
  ∀ q d start r, sp.pages[q]? = some d → sp.region? q = some (start, r) → ¬ PrivateFile r.kind →
    d.fileState = .file

structure Good (sp : AddressSpace) : Prop where
  ordered : Ordered sp
  exact : Exact sp
  shown : Shown sp

/-! ### The fold of `AddressSpace.valid` -/

private abbrev step : Nat × Bool × Nat → Nat × AddressSpace.Region → Nat × Bool × Nat :=
  fun (previousEnd, valid, count) (start, region) =>
    (start + region.pageCount, valid && 0 < region.pageCount && previousEnd ≤ start, count + region.pageCount)

private theorem fold_count (rs : List (Nat × AddressSpace.Region)) (p : Nat) (v : Bool) (c : Nat) :
    (rs.foldl step (p, v, c)).2.2 = c + (rs.map (·.2.pageCount)).sum := by
  induction rs generalizing p v c with
  | nil => simp
  | cons e rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    omega

private theorem fold_ordered (rs : List (Nat × AddressSpace.Region)) (p : Nat) (c : Nat)
    (bounds : ∀ e ∈ rs, p ≤ e.1 ∧ 0 < e.2.pageCount)
    (pairwise : rs.Pairwise (fun a b => a.1 + a.2.pageCount ≤ b.1)) :
    (rs.foldl step (p, true, c)).2.1 = true := by
  induction rs generalizing p c with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨before, pairwise⟩ := List.pairwise_cons.mp pairwise
    obtain ⟨lo, pos⟩ := bounds e (List.mem_cons_self ..)
    simp only [List.foldl_cons]
    have head : (true && decide (0 < e.2.pageCount) && decide (p ≤ e.1)) = true := by
      simp [lo, pos]
    rw [show step (p, true, c) e = (e.1 + e.2.pageCount, true, c + e.2.pageCount) by
      simp only [step]; rw [head]]
    exact ih _ _ (fun x mem => ⟨before x mem, (bounds x (List.mem_cons_of_mem _ mem)).2⟩) pairwise

/-! ### Covered pages -/

/-- The covered virtual pages, region by region. -/
def cover (sp : AddressSpace) : List Nat :=
  sp.regions.toList.flatMap fun e => List.range' e.1 e.2.pageCount

theorem mem_cover {sp : AddressSpace} {q : Nat} :
    q ∈ cover sp ↔ ∃ e ∈ sp.regions.toList, e.1 ≤ q ∧ q < e.1 + e.2.pageCount := by
  simp only [cover, List.mem_flatMap, List.mem_range']
  constructor
  · rintro ⟨e, mem, i, lt, rfl⟩
    exact ⟨e, mem, by omega, by omega⟩
  · rintro ⟨e, mem, lo, hi⟩
    exact ⟨e, mem, q - e.1, by omega, by omega⟩

theorem cover_length (sp : AddressSpace) : (cover sp).length = (sp.regions.toList.map (·.2.pageCount)).sum := by
  simp only [cover, List.length_flatMap, List.length_range']

theorem cover_sorted {sp : AddressSpace} (ordered : Ordered sp) : (cover sp).Pairwise (· < ·) := by
  unfold cover
  refine List.pairwise_flatMap.mpr ⟨fun e _ => ?_, ordered.2.imp fun {a b} gap => ?_⟩
  · refine List.pairwise_iff_getElem.mpr fun i j hi hj lt => ?_
    simp only [List.getElem_range']
    omega
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hy
    omega

theorem region?_isSome {sp : AddressSpace} (ordered : Ordered sp) (q : Nat) :
    (sp.region? q).isSome = true ↔ q ∈ cover sp := by
  rw [region?_eq_find? sp ordered.2 q, List.find?_isSome, mem_cover]
  constructor
  · rintro ⟨e, mem, test⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at test
    exact ⟨e, mem, test⟩
  · rintro ⟨e, mem, lo, hi⟩
    exact ⟨e, mem, by simp [lo, hi]⟩

theorem keys_sorted (sp : AddressSpace) : sp.pages.keys.Pairwise (· < ·) := by
  rw [← Std.TreeMap.map_fst_toList_eq_keys, List.pairwise_map]
  exact Std.TreeMap.ordered_keys_toList.imp fun lt => by simpa only [Nat.compare_eq_lt] using lt

theorem mem_keys {sp : AddressSpace} {q : Nat} : q ∈ sp.pages.keys ↔ sp.pages.contains q = true :=
  Std.TreeMap.mem_keys.trans Std.TreeMap.mem_iff_contains

private theorem nodup_of_sorted {l : List Nat} (sorted : l.Pairwise (· < ·)) : l.Nodup :=
  sorted.imp Nat.ne_of_lt

/-- `AddressSpace.valid` is the conjunction of the three per-page facts. -/
theorem valid_iff (sp : AddressSpace) : sp.valid = true ↔ Good sp := by
  unfold AddressSpace.valid
  simp only [Bool.and_eq_true, beq_iff_eq]
  rw [fold_count]
  constructor
  · rintro ⟨⟨fold, count⟩, all⟩
    have pages : ∀ q d, sp.pages[q]? = some d → ∃ start r, sp.region? q = some (start, r) ∧
        (¬ PrivateFile r.kind → d.fileState = .file) := by
      intro q d hit
      have test := List.all_eq_true.mp all (q, d) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hit)
      cases found : sp.region? q with
      | none => simp [found] at test
      | some entry =>
        obtain ⟨start, r⟩ := entry
        refine ⟨start, r, rfl, fun notFile => ?_⟩
        simp only [found, Option.any_some] at test
        cases kind : r.kind <;> simp_all [PrivateFile]
    obtain ⟨_, bounds, pairwise⟩ := regions_fold_ordered sp.regions.toList 0 0 true fold
    have ordered : Ordered sp := ⟨fun e mem => (bounds e mem).2, pairwise⟩
    -- Every stored key is covered; equal lengths make the covered pages stored too.
    have keysIn : ∀ q ∈ sp.pages.keys, q ∈ cover sp := by
      intro q mem
      obtain ⟨d, hit⟩ := Option.isSome_iff_exists.mp
        (Std.TreeMap.contains_eq_isSome_getElem?.symm.trans (mem_keys.mp mem))
      obtain ⟨start, r, found, _⟩ := pages q d hit
      exact (region?_isSome ordered q).mp (by rw [found]; rfl)
    have filtered : (cover sp).filter (· ∈ sp.pages.keys) = cover sp := by
      apply List.Sublist.eq_of_length (List.filter_sublist)
      have perm : ((cover sp).filter (· ∈ sp.pages.keys)).Perm sp.pages.keys := by
        refine (List.perm_ext_iff_of_nodup (nodup_of_sorted ((cover_sorted ordered).sublist List.filter_sublist))
          (nodup_of_sorted (keys_sorted sp))).mpr fun a => ?_
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨keysIn a h, h⟩⟩
      rw [perm.length_eq, Std.TreeMap.length_keys, cover_length]
      omega
    refine ⟨ordered, fun q => ?_, fun q d start r hit found notFile => ?_⟩
    · cases stored : sp.pages.contains q
      · cases region : (sp.region? q).isSome
        · rfl
        · have covered := (region?_isSome ordered q).mp region
          rw [← filtered] at covered
          have := mem_keys.mp (by simpa only [List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp covered).2)
          rw [stored] at this
          cases this
      · obtain ⟨d, hit⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.contains_eq_isSome_getElem?.symm.trans stored)
        obtain ⟨start, r, found, _⟩ := pages q d hit
        rw [found]; rfl
    · obtain ⟨start', r', found', shows⟩ := pages q d hit
      rw [found] at found'
      cases found'
      exact shows notFile
  · rintro ⟨ordered, exact, shown⟩
    refine ⟨⟨fold_ordered _ 0 0 (fun e mem => ⟨Nat.zero_le _, ordered.1 e mem⟩) ordered.2, ?_⟩, ?_⟩
    · have perm : (cover sp).Perm sp.pages.keys := by
        refine (List.perm_ext_iff_of_nodup (nodup_of_sorted (cover_sorted ordered))
          (nodup_of_sorted (keys_sorted sp))).mpr fun a => ?_
        rw [mem_keys, exact a, region?_isSome ordered]
      rw [← cover_length, perm.length_eq, Std.TreeMap.length_keys]
      omega
    · refine List.all_eq_true.mpr fun ⟨q, d⟩ mem => ?_
      have hit := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
      have stored : sp.pages.contains q = true :=
        Std.TreeMap.contains_eq_isSome_getElem?.trans (by rw [hit]; rfl)
      rw [exact q] at stored
      obtain ⟨⟨start, r⟩, found⟩ := Option.isSome_iff_exists.mp stored
      have shows := shown q d start r hit found
      simp only [found, Option.any_some]
      cases kind : r.kind <;> simp_all [PrivateFile]

end ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValid
