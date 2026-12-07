import ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValid
import ProvableZdr.Llama2c.Basic.Space.Regions

/-! # Address-space validity under the address-space operations

`SpaceValid.Good` (equivalently `AddressSpace.valid`, `valid_iff`) under every operation of the
model that edits an address space's regions or pages.

Given ordered regions, `Good` depends on the pages and on `view`: for each virtual page, whether a
region covers it and whether that region is a private file region. Each region operation is proved
to keep `view` (or to change it in the stated way), and each page operation to keep the page keys
and the file states that `Shown` reads.

The ordering half follows the region-ordering lemmas of `KernelFrame` (their `RegionsGood` is
`Ordered` here). -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValid
open LinuxUser LinuxUserProofs.Memory.Regions

/-! ### Region classes and the per-page view -/

/-- Whether a kind is a private file kind. -/
def cls : AddressSpace.BackingKind → Bool
  | .privateFile _ => true
  | _ => false

theorem privateFile_iff (kind : AddressSpace.BackingKind) : PrivateFile kind ↔ cls kind = true := by
  cases kind <;> simp [PrivateFile, cls]

theorem cls_advance (kind : AddressSpace.BackingKind) (n : Nat) : cls (kind.advance n) = cls kind := by
  cases kind <;> simp [AddressSpace.BackingKind.advance, cls]

/-- Region entry `e` covers virtual page `q`. -/
def Covers (e : Nat × AddressSpace.Region) (q : Nat) : Prop :=
  e.1 ≤ q ∧ q < e.1 + e.2.pageCount

/-- For each virtual page: whether a region covers it and whether that is a private file region. -/
def view (sp : AddressSpace) (q : Nat) : Option Bool :=
  (sp.region? q).map fun e => cls e.2.kind

theorem region?_iff {sp : AddressSpace} (o : Ordered sp) {q : Nat} {e : Nat × AddressSpace.Region} :
    sp.region? q = some e ↔ e ∈ sp.regions.toList ∧ Covers e q :=
  ⟨fun found => region?_eq_some sp q e found, fun ⟨mem, cov⟩ => region?_of_mem sp o.2 e mem q cov⟩

theorem view_eq_some {sp : AddressSpace} (o : Ordered sp) {q : Nat} {c : Bool} :
    view sp q = some c ↔ ∃ e ∈ sp.regions.toList, Covers e q ∧ cls e.2.kind = c := by
  unfold view
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨e, found, rfl⟩
    exact ⟨e, ((region?_iff o).mp found).1, ((region?_iff o).mp found).2, rfl⟩
  · rintro ⟨e, mem, cov, rfl⟩
    exact ⟨e, (region?_iff o).mpr ⟨mem, cov⟩, rfl⟩

/-- Two ordered spaces with the same covering regions, class by class, have the same view. -/
theorem view_ext {a b : AddressSpace} (oa : Ordered a) (ob : Ordered b) {q : Nat}
    (same : ∀ c, (∃ e ∈ b.regions.toList, Covers e q ∧ cls e.2.kind = c) ↔
      (∃ e ∈ a.regions.toList, Covers e q ∧ cls e.2.kind = c)) :
    view b q = view a q := by
  apply Option.ext
  intro c
  rw [view_eq_some ob, view_eq_some oa]
  exact same c

theorem view_congr {a b : AddressSpace} (same : b.regions = a.regions) (q : Nat) : view b q = view a q := by
  unfold view AddressSpace.region?
  rw [same]

theorem view_isSome (sp : AddressSpace) (q : Nat) : (view sp q).isSome = (sp.region? q).isSome := by
  simp [view]

theorem view_false {sp : AddressSpace} {q : Nat} :
    view sp q = some false ↔ ∃ start r, sp.region? q = some (start, r) ∧ ¬ PrivateFile r.kind := by
  unfold view
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨start, r⟩, found, hc⟩
    exact ⟨start, r, found, by rw [privateFile_iff]; simpa using hc⟩
  · rintro ⟨start, r, found, np⟩
    exact ⟨(start, r), found, by rw [privateFile_iff] at np; simpa using np⟩

theorem contains_get {α : Type} (m : Std.TreeMap Nat α) (q : Nat) : m.contains q = (m.get? q).isSome := by
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.contains_eq_isSome_getElem?]

/-- `Good` from the view. -/
theorem good_of_view {sp : AddressSpace} (o : Ordered sp)
    (exact : ∀ q, sp.pages.contains q = (view sp q).isSome)
    (shown : ∀ q d, sp.pages.get? q = some d → view sp q = some false → d.fileState = .file) :
    Good sp :=
  ⟨o, fun q => (exact q).trans (view_isSome sp q), fun q d start r hit found np =>
    shown q d (by rw [Std.TreeMap.get?_eq_getElem?]; exact hit) (view_false.mpr ⟨start, r, found, np⟩)⟩

theorem Good.exact_view {sp : AddressSpace} (h : Good sp) (q : Nat) :
    sp.pages.contains q = (view sp q).isSome :=
  (h.exact q).trans (view_isSome sp q).symm

theorem Good.shown_view {sp : AddressSpace} (h : Good sp) {q : Nat} {d : AddressSpace.Page}
    (hit : sp.pages.get? q = some d) (v : view sp q = some false) : d.fileState = .file := by
  obtain ⟨start, r, found, np⟩ := view_false.mp v
  exact h.shown q d start r (by rw [← Std.TreeMap.get?_eq_getElem?]; exact hit) found np

/-- Same view and the same file states at the same keys. -/
theorem Good.of_pages {a b : AddressSpace} (ga : Good a) (ob : Ordered b)
    (same : ∀ q, view b q = view a q)
    (pages : ∀ q, (b.pages.get? q).map (·.fileState) = (a.pages.get? q).map (·.fileState)) :
    Good b := by
  refine good_of_view ob (fun q => ?_) (fun q d hit v => ?_)
  · rw [contains_get, same, ← Option.isSome_map (f := (·.fileState)), pages, Option.isSome_map,
      ← contains_get]
    exact ga.exact_view q
  · have p := pages q
    rw [hit, Option.map_some] at p
    obtain ⟨d', old, fs⟩ := Option.map_eq_some_iff.mp p.symm
    rw [← fs]
    exact ga.shown_view old (by rw [← same]; exact v)

theorem Good.of_view_eq {a b : AddressSpace} (ga : Good a) (ob : Ordered b) (pages : b.pages = a.pages)
    (same : ∀ q, view b q = view a q) : Good b :=
  ga.of_pages ob same (fun q => by rw [pages])

/-- Two entries of a region table with the same start are equal. -/
theorem key_unique {m : Std.TreeMap Nat AddressSpace.Region} {e e' : Nat × AddressSpace.Region}
    (he : e ∈ m.toList) (he' : e' ∈ m.toList) (same : e.1 = e'.1) : e = e' := by
  obtain ⟨k, v⟩ := e
  obtain ⟨k', v'⟩ := e'
  dsimp only at same
  subst same
  have a := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp he
  have b := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp he'
  rw [a] at b
  cases b
  rfl

/-! ### Ordering -/

theorem Ordered.of_regions {a b : AddressSpace} (same : b.regions = a.regions) (h : Ordered a) :
    Ordered b := by
  unfold Ordered at *
  rw [same]
  exact h

theorem Ordered.unmapPages {sp : AddressSpace} (h : Ordered sp) (start count : Nat) :
    Ordered (sp.unmapPages start count) :=
  ⟨unmapPages_regions_positive sp start count h.1 h.2,
    unmapPages_regions_ordered sp start count h.1 h.2⟩

theorem Ordered.mapRegion {sp : AddressSpace} (h : Ordered sp) (start : Nat)
    (region : AddressSpace.Region) (pageAt : Nat → AddressSpace.Page) :
    Ordered (sp.mapRegion start region pageAt) :=
  ⟨mapRegion_regions_positive sp start region pageAt h.1 h.2,
    mapRegion_regions_ordered sp start region pageAt h.1 h.2⟩

theorem Ordered.splitAt {sp : AddressSpace} (h : Ordered sp) (cut : Nat) : Ordered (sp.splitAt cut) := by
  refine ⟨?_, (ProvableZdr.Llama2c.Basic.Space.Regions.splitAt sp cut h.2).1⟩
  unfold AddressSpace.splitAt
  cases atCut : sp.region? cut with
  | none => exact h.1
  | some pair =>
    obtain ⟨first, region⟩ := pair
    obtain ⟨mem, lo, hi⟩ := region?_eq_some _ _ _ atCut
    dsimp only at lo hi ⊢
    split
    · exact h.1
    · rename_i ne
      have differ : cut ≠ first := by simpa using ne
      intro e em
      rcases (insert_regions_member _ _ _ e).mp em with rfl | ⟨_, em⟩
      · change 0 < region.pageCount - (cut - first)
        omega
      · rcases (insert_regions_member _ _ _ e).mp em with rfl | ⟨_, em⟩
        · change 0 < cut - first
          omega
        · exact h.1 e em

theorem Ordered.mapRegions {sp : AddressSpace} (h : Ordered sp)
    (f : Nat → AddressSpace.Region → AddressSpace.Region)
    (size : ∀ a r, (f a r).pageCount = r.pageCount) :
    Ordered ({sp with regions := sp.regions.map f} : AddressSpace) := by
  constructor
  · intro e em
    change e ∈ (sp.regions.map f).toList at em
    rw [Std.TreeMap.toList_map] at em
    obtain ⟨x, xm, rfl⟩ := List.mem_map.mp em
    change 0 < (f x.1 x.2).pageCount
    rw [size]
    exact h.1 x xm
  · change (sp.regions.map f).toList.Pairwise _
    rw [Std.TreeMap.toList_map, List.pairwise_map]
    apply h.2.imp
    intro x y before
    change x.1 + (f x.1 x.2).pageCount ≤ y.1
    rw [size]
    exact before

/-! ### Region edits that keep the view -/

theorem view_splitAt {sp : AddressSpace} (o : Ordered sp) (cut q : Nat) :
    view (sp.splitAt cut) q = view sp q := by
  apply view_ext o (o.splitAt cut)
  intro c
  unfold AddressSpace.splitAt
  cases atCut : sp.region? cut with
  | none => exact Iff.rfl
  | some pair =>
    obtain ⟨first, region⟩ := pair
    obtain ⟨mem, lo, hi⟩ := region?_eq_some _ _ _ atCut
    dsimp only at lo hi ⊢
    split
    · exact Iff.rfl
    · rename_i ne
      have differ : cut ≠ first := by simpa using ne
      constructor
      · rintro ⟨e, em, ⟨elo, ehi⟩, hc⟩
        rcases (insert_regions_member _ _ _ e).mp em with rfl | ⟨_, em⟩
        · dsimp only [AddressSpace.Region.slice] at elo ehi hc
          refine ⟨(first, region), mem, ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
          rw [← hc, cls_advance]
        · rcases (insert_regions_member _ _ _ e).mp em with rfl | ⟨_, em⟩
          · dsimp only [AddressSpace.Region.slice] at elo ehi hc
            refine ⟨(first, region), mem, ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
            rw [← hc, cls_advance]
          · exact ⟨e, em, ⟨elo, ehi⟩, hc⟩
      · rintro ⟨e, em, ⟨elo, ehi⟩, hc⟩
        by_cases ef : e.1 = first
        · have same := key_unique em mem ef
          subst same
          dsimp only at elo ehi hc
          by_cases before : q < cut
          · refine ⟨(first, region.slice 0 (cut - first)),
              (insert_regions_member _ _ _ _).mpr (.inr ⟨fun h => differ h,
                (insert_regions_member _ _ _ _).mpr (.inl rfl)⟩), ⟨elo, ?_⟩, ?_⟩
            · dsimp only [AddressSpace.Region.slice]
              omega
            · dsimp only [AddressSpace.Region.slice]
              rw [cls_advance, hc]
          · refine ⟨(cut, region.slice (cut - first) (region.pageCount - (cut - first))),
              (insert_regions_member _ _ _ _).mpr (.inl rfl), ⟨?_, ?_⟩, ?_⟩
            · dsimp only
              omega
            · dsimp only [AddressSpace.Region.slice]
              omega
            · dsimp only [AddressSpace.Region.slice]
              rw [cls_advance, hc]
        · by_cases ec : e.1 = cut
          · exfalso
            have pos := o.1 e em
            have same := ordered_region_unique _ o.2 e (first, region) em mem cut
              ⟨by omega, by omega⟩ ⟨lo, hi⟩
            subst same
            exact ef rfl
          · exact ⟨e, (insert_regions_member _ _ _ _).mpr (.inr ⟨Ne.symm ec,
              (insert_regions_member _ _ _ _).mpr (.inr ⟨Ne.symm ef, em⟩)⟩), ⟨elo, ehi⟩, hc⟩

theorem Good.splitAt {sp : AddressSpace} (h : Good sp) (cut : Nat) : Good (sp.splitAt cut) := by
  refine h.of_view_eq (h.ordered.splitAt cut) ?_ (view_splitAt h.ordered cut)
  unfold AddressSpace.splitAt
  split
  · rfl
  · split <;> rfl

theorem Good.splitRange {sp : AddressSpace} (h : Good sp) (start count : Nat) :
    Good (sp.splitRange start count) := by
  unfold AddressSpace.splitRange
  split
  · exact h
  · exact (h.splitAt _).splitAt _

theorem view_mapRegions {sp : AddressSpace} (o : Ordered sp)
    (f : Nat → AddressSpace.Region → AddressSpace.Region)
    (size : ∀ a r, (f a r).pageCount = r.pageCount)
    (kind : ∀ a r, cls (f a r).kind = cls r.kind) (q : Nat) :
    view ({sp with regions := sp.regions.map f} : AddressSpace) q = view sp q := by
  apply view_ext o (o.mapRegions f size)
  intro c
  change (∃ e ∈ (sp.regions.map f).toList, _) ↔ _
  rw [Std.TreeMap.toList_map]
  constructor
  · rintro ⟨e, em, ⟨elo, ehi⟩, hc⟩
    obtain ⟨x, xm, rfl⟩ := List.mem_map.mp em
    dsimp only at elo ehi hc
    rw [size] at ehi
    exact ⟨x, xm, ⟨elo, ehi⟩, by rw [← hc, kind]⟩
  · rintro ⟨x, xm, ⟨xlo, xhi⟩, hc⟩
    refine ⟨(x.1, f x.1 x.2), List.mem_map.mpr ⟨x, xm, rfl⟩, ⟨xlo, ?_⟩, ?_⟩
    · dsimp only
      rw [size]
      exact xhi
    · dsimp only
      rw [kind, hc]

/-- Changing region properties key by key, at the same sizes and classes. -/
theorem Good.mapRegions {sp : AddressSpace} (h : Good sp)
    (f : Nat → AddressSpace.Region → AddressSpace.Region)
    (size : ∀ a r, (f a r).pageCount = r.pageCount)
    (kind : ∀ a r, cls (f a r).kind = cls r.kind) :
    Good ({sp with regions := sp.regions.map f} : AddressSpace) :=
  h.of_view_eq (h.ordered.mapRegions f size) rfl (view_mapRegions h.ordered f size kind)

theorem Good.modifyRegions {sp : AddressSpace} (h : Good sp) (start count : Nat)
    (change : AddressSpace.Region → AddressSpace.Region)
    (size : ∀ r, (change r).pageCount = r.pageCount)
    (kind : ∀ r, cls (change r).kind = cls r.kind) :
    Good (sp.modifyRegions start count change) := by
  unfold AddressSpace.modifyRegions
  dsimp only
  split
  · exact h
  · apply Good.mapRegions
    · split <;> split <;> first
        | exact h
        | exact h.splitAt _
        | exact (h.splitAt _).splitAt _
    · intro a r
      split
      · exact size r
      · rfl
    · intro a r
      split
      · exact kind r
      · rfl

theorem Good.protectPages {sp : AddressSpace} (h : Good sp) (start count : Nat)
    (permissions : AddressSpace.Permissions) : Good (sp.protectPages start count permissions) :=
  h.modifyRegions start count _ (fun _ => rfl) (fun _ => rfl)

theorem Good.lockPages {sp : AddressSpace} (h : Good sp) (start count : Nat) (locked : Bool) :
    Good (sp.lockPages start count locked) :=
  h.modifyRegions start count _ (fun _ => rfl) (fun _ => rfl)

/-! ### Removing and installing ranges -/

theorem piece_kind {region : AddressSpace.Region} {first start count : Nat}
    {piece : Nat × AddressSpace.Region} (member : piece ∈ region.outside first start count) :
    cls piece.2.kind = cls region.kind := by
  unfold AddressSpace.Region.outside at member
  dsimp only at member
  split at member
  · rw [List.mem_singleton] at member
    subst member
    rfl
  · rcases List.mem_append.mp member with m | m
    · split at m
      · rw [List.mem_singleton] at m
        subst m
        exact cls_advance _ _
      · cases m
    · split at m
      · rw [List.mem_singleton] at m
        subst m
        exact cls_advance _ _
      · cases m

theorem view_unmapPages {sp : AddressSpace} (o : Ordered sp) {start count : Nat} (pos : 0 < count)
    (q : Nat) :
    view (sp.unmapPages start count) q = if q < start ∨ start + count ≤ q then view sp q else none := by
  have ob := o.unmapPages start count
  split
  · rename_i away
    apply view_ext o ob
    intro c
    constructor
    · rintro ⟨e, em, ⟨elo, ehi⟩, hc⟩
      obtain ⟨orig, om, pm⟩ := (unmapPages_regions_member sp start count pos o.1 o.2 e).mp em
      have ⟨l, _, r⟩ := outside_contained orig.2 (o.1 orig om) orig.1 start count e pm
      exact ⟨orig, om, ⟨by omega, by omega⟩, by rw [← hc, piece_kind pm]⟩
    · rintro ⟨orig, om, ⟨l, r⟩, hc⟩
      obtain ⟨piece, pm, pl, pr⟩ := outside_covers orig.2 orig.1 start count q ⟨l, r⟩ away
      exact ⟨piece, (unmapPages_regions_member sp start count pos o.1 o.2 piece).mpr ⟨orig, om, pm⟩,
        ⟨pl, pr⟩, by rw [piece_kind pm]; exact hc⟩
  · rename_i inside
    cases v : view (sp.unmapPages start count) q with
    | none => rfl
    | some c =>
      exfalso
      obtain ⟨e, em, ⟨elo, ehi⟩, _⟩ := (view_eq_some ob).mp v
      obtain ⟨orig, om, pm⟩ := (unmapPages_regions_member sp start count pos o.1 o.2 e).mp em
      have := outside_away orig.2 orig.1 start count e pm
      omega

theorem unmapPages_zero (sp : AddressSpace) (start : Nat) : sp.unmapPages start 0 = sp := by
  simp [AddressSpace.unmapPages]

theorem Good.unmapPages {sp : AddressSpace} (h : Good sp) (start count : Nat) :
    Good (sp.unmapPages start count) := by
  by_cases zero : count = 0
  · subst zero
    rw [unmapPages_zero]
    exact h
  · have pos : 0 < count := Nat.pos_of_ne_zero zero
    refine good_of_view (h.ordered.unmapPages start count) (fun q => ?_) (fun q d hit v => ?_)
    · rw [view_unmapPages h.ordered pos, contains_get, unmapPages_page]
      split
      · rw [← contains_get]
        exact h.exact_view q
      · rfl
    · rw [view_unmapPages h.ordered pos] at v
      rw [unmapPages_page] at hit
      by_cases away : q < start ∨ start + count ≤ q
      · rw [ite_eq_left away] at v hit
        exact h.shown_view hit v
      · rw [ite_eq_right away] at v
        cases v

theorem mapRegion_zero (sp : AddressSpace) (start : Nat) (region : AddressSpace.Region)
    (pageAt : Nat → AddressSpace.Page) (zero : region.pageCount = 0) :
    sp.mapRegion start region pageAt = sp := by
  simp [AddressSpace.mapRegion, zero]

theorem view_mapRegion {sp : AddressSpace} (o : Ordered sp) (start : Nat) (region : AddressSpace.Region)
    (pageAt : Nat → AddressSpace.Page) (pos : 0 < region.pageCount) (q : Nat) :
    view (sp.mapRegion start region pageAt) q =
      if start ≤ q ∧ q < start + region.pageCount then some (cls region.kind) else view sp q := by
  have oc := o.unmapPages start region.pageCount
  have regs : (sp.mapRegion start region pageAt).regions =
      (sp.unmapPages start region.pageCount).regions.insert start region := by
    unfold AddressSpace.mapRegion
    rw [ite_eq_right (by simp; omega)]
  have away : ∀ entry ∈ (sp.unmapPages start region.pageCount).regions.toList,
      entry.1 + entry.2.pageCount ≤ start ∨ start + region.pageCount ≤ entry.1 := by
    intro entry mem
    apply unmapPages_regions_away sp start region.pageCount pos entry.1 entry.2
    rw [Std.TreeMap.get?_eq_getElem?]
    exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  rw [view_congr (b := sp.mapRegion start region pageAt)
    (a := ({ (sp.unmapPages start region.pageCount) with
      regions := (sp.unmapPages start region.pageCount).regions.insert start region } : AddressSpace))
    regs]
  unfold view
  rw [region?_insert _ _ _ pos oc.2 away q]
  split
  · rfl
  · rename_i outside
    change view (sp.unmapPages start region.pageCount) q = view sp q
    rw [view_unmapPages o pos, ite_eq_left (by omega)]

theorem Good.mapRegion {sp : AddressSpace} (h : Good sp) (start : Nat) (region : AddressSpace.Region)
    (pageAt : Nat → AddressSpace.Page)
    (shows : ¬ PrivateFile region.kind → ∀ off < region.pageCount, (pageAt off).fileState = .file) :
    Good (sp.mapRegion start region pageAt) := by
  by_cases zero : region.pageCount = 0
  · rw [mapRegion_zero sp start region pageAt zero]
    exact h
  · have pos := Nat.pos_of_ne_zero zero
    refine good_of_view (h.ordered.mapRegion start region pageAt) (fun q => ?_) (fun q d hit v => ?_)
    · rw [view_mapRegion h.ordered start region pageAt pos, contains_get, mapRegion_page]
      split
      · rfl
      · rw [← contains_get]
        exact h.exact_view q
    · rw [view_mapRegion h.ordered start region pageAt pos] at v
      rw [mapRegion_page] at hit
      by_cases inside : start ≤ q ∧ q < start + region.pageCount
      · rw [ite_eq_left inside] at v hit
        cases hit
        apply shows _ (q - start) (by omega)
        rw [privateFile_iff]
        simpa using v
      · rw [ite_eq_right inside] at v hit
        exact h.shown_view hit v

theorem Good.mapPages {sp : AddressSpace} (h : Good sp) (start backing count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (growsDown : Bool) :
    Good (sp.mapPages start backing count permissions kind growsDown) :=
  h.mapRegion _ _ _ (fun _ _ _ => rfl)

/-! ### Page edits -/

theorem setPage_get (sp : AddressSpace) (page : Nat) (data : AddressSpace.Page) (q : Nat) :
    (sp.setPage page data).pages.get? q = if page = q then (sp.pages.get? q).map (fun _ => data)
      else sp.pages.get? q := by
  change (sp.pages.modify page (fun _ => data)).get? q = _
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify, Std.TreeMap.get?_eq_getElem?]
  by_cases same : page = q
  · subst same
    simp
  · simp [same]

/-- A page edit that keeps the file shown outside private file regions. -/
theorem Good.setPage {sp : AddressSpace} (h : Good sp) (page : Nat) (data : AddressSpace.Page)
    (shows : view sp page = some false → data.fileState = .file) :
    Good (sp.setPage page data) := by
  refine good_of_view h.ordered (fun q => ?_) (fun q d hit v => ?_)
  · change _ = (view sp q).isSome
    rw [contains_get, setPage_get]
    split
    · rw [Option.isSome_map, ← contains_get]
      exact h.exact_view q
    · rw [← contains_get]
      exact h.exact_view q
  · change view sp q = some false at v
    rw [setPage_get] at hit
    split at hit
    · rename_i same
      subst same
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hit
      exact shows v
    · exact h.shown_view hit v

private theorem id_pure {α : Type} (a : α) : (pure a : Id α) = a := rfl

/-- The child of a fork: the parent's regions with the lock flag cleared, and the parent's pages
with fresh backing where private, at the same keys and file states. -/
theorem Good.duplicate {sp : AddressSpace} (h : Good sp) (backing : BackingStore) :
    Good (sp.duplicate backing).1 := by
  let base : AddressSpace := {sp with regions := sp.regions.map fun _ r => {r with locked := false}}
  have baseGood : Good base := h.mapRegions _ (fun _ _ => rfl) (fun _ _ => rfl)
  suffices keeps : (sp.duplicate backing).1.regions = base.regions ∧
      ∀ q, ((sp.duplicate backing).1.pages.get? q).map (·.fileState) =
        (sp.pages.get? q).map (·.fileState) by
    refine baseGood.of_pages (baseGood.ordered.of_regions keeps.1) (view_congr keeps.1) (fun q => ?_)
    rw [keeps.2 q]
  unfold AddressSpace.duplicate
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  apply List.foldlRecOn (motive := fun acc : AddressSpace × BackingStore => acc.1.regions = base.regions ∧
      ∀ q, (acc.1.pages.get? q).map (·.fileState) = (sp.pages.get? q).map (·.fileState))
  · exact ⟨rfl, fun _ => rfl⟩
  · intro acc keeps entry mem
    dsimp only [Id.run]
    repeat' split
    all_goals first
      | exact keeps
      | skip
    all_goals refine ⟨keeps.1, fun q => ?_⟩
    all_goals simp only [id_pure]
    all_goals rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
    all_goals split
    all_goals first
      | rw [← Std.TreeMap.get?_eq_getElem?]; exact keeps.2 q
      | skip
    all_goals rename_i same
    all_goals have same : entry.1 = q := by simpa [Std.compare_eq_iff_eq] using same
    all_goals subst same
    all_goals rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem]
    all_goals rfl

/-! ### Stack growth -/

/-- The merge step of a stack growth: the fresh pages at `start`, whose region has exactly `count`
pages, join the stack region that starts where they end. -/
theorem Good.growMerge {sp : AddressSpace} (h : Good sp) (start count : Nat)
    (shape : ∀ r, sp.regions.get? start = some r → r.pageCount = count) :
    Good (match sp.regions.get? start, sp.regions.get? (start + count) with
      | some added, some previous =>
        let added := { added with wipeOnFork := previous.wipeOnFork }
        if !added.mayMerge previous then sp else
        let extended := { added with pageCount := count + previous.pageCount }
        { sp with regions := (sp.regions.erase (start + count)).insert start extended }
      | _, _ => sp) := by
  split
  · rename_i added previous atStart atEnd
    dsimp only
    split
    · exact h
    · rename_i merges
      have size := shape added atStart
      have startMem : (start, added) ∈ sp.regions.toList :=
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr (by simpa [Std.TreeMap.get?_eq_getElem?] using atStart)
      have endMem : (start + count, previous) ∈ sp.regions.toList :=
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr (by simpa [Std.TreeMap.get?_eq_getElem?] using atEnd)
      have positive := h.ordered.1 _ startMem
      have endPositive := h.ordered.1 _ endMem
      dsimp only at positive endPositive
      have kinds : cls previous.kind = cls added.kind := by
        simp only [AddressSpace.Region.mayMerge, Bool.not_eq_true', Bool.not_eq_false,
          Bool.and_eq_true, beq_iff_eq] at merges
        rw [← merges.2, cls_advance]
      let extended : AddressSpace.Region :=
        { added with wipeOnFork := previous.wipeOnFork, pageCount := count + previous.pageCount }
      have ext : extended.pageCount = count + previous.pageCount := rfl
      have parts (e : Nat × AddressSpace.Region) :
          e ∈ ((sp.regions.erase (start + count)).insert start extended).toList ↔
            (start, extended) = e ∨ (start ≠ e.1 ∧ start + count ≠ e.1 ∧ e ∈ sp.regions.toList) := by
        rw [insert_regions_member]
        constructor
        · rintro (same | ⟨ne, old⟩)
          · exact .inl same
          · rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some, Std.TreeMap.getElem?_erase] at old
            split at old
            · contradiction
            · rename_i other
              exact .inr ⟨ne, by simpa [Std.compare_eq_iff_eq] using other,
                Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr old⟩
        · rintro (same | ⟨ne, other, old⟩)
          · exact .inl same
          · refine .inr ⟨ne, ?_⟩
            rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some, Std.TreeMap.getElem?_erase]
            rw [ite_eq_right (by simpa [Std.compare_eq_iff_eq] using other)]
            exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp old
      have ob : Ordered ({ sp with regions := (sp.regions.erase (start + count)).insert start extended } :
          AddressSpace) := by
        constructor
        · intro e em
          rcases (parts e).mp em with rfl | ⟨_, _, old⟩
          · change 0 < count + previous.pageCount
            omega
          · exact h.ordered.1 e old
        · change (((sp.regions.erase (start + count)).insert start extended).toList).Pairwise _
          apply Std.TreeMap.ordered_keys_toList.imp_of_mem
          intro a b am bm lt
          have lt := Nat.compare_eq_lt.mp lt
          rcases (parts a).mp am with rfl | ⟨na, na', am⟩ <;>
            rcases (parts b).mp bm with rfl | ⟨nb, nb', bm⟩
          · omega
          · have afterStart := ordered_region_before _ h.ordered.2 (start, added) b startMem bm lt
            dsimp only at afterStart lt
            have afterEnd := ordered_region_before _ h.ordered.2 (start + count, previous) b endMem bm
              (by dsimp only; omega)
            dsimp only at afterEnd ⊢
            change start + (count + previous.pageCount) ≤ b.1
            omega
          · have := ordered_region_before _ h.ordered.2 a (start, added) am startMem lt
            exact this
          · exact ordered_region_before _ h.ordered.2 a b am bm lt
      refine h.of_view_eq ob rfl (fun q => view_ext h.ordered ob (fun c => ?_))
      constructor
      · rintro ⟨e, em, ⟨elo, ehi⟩, hc⟩
        rcases (parts e).mp em with rfl | ⟨_, _, old⟩
        · dsimp only at elo ehi hc
          by_cases low : q < start + count
          · exact ⟨(start, added), startMem, ⟨elo, by dsimp only; omega⟩, hc⟩
          · exact ⟨(start + count, previous), endMem, ⟨by dsimp only; omega, by dsimp only; omega⟩,
              by rw [kinds]; exact hc⟩
        · exact ⟨e, old, ⟨elo, ehi⟩, hc⟩
      · rintro ⟨e, em, ⟨elo, ehi⟩, hc⟩
        by_cases es : e.1 = start
        · have same := key_unique em startMem es
          subst same
          dsimp only at elo ehi hc
          exact ⟨(start, extended), (parts _).mpr (.inl rfl), ⟨elo, by dsimp only; omega⟩, hc⟩
        · by_cases ee : e.1 = start + count
          · have same := key_unique em endMem ee
            subst same
            dsimp only at elo ehi hc
            exact ⟨(start, extended), (parts _).mpr (.inl rfl), ⟨by dsimp only; omega,
              by dsimp only; omega⟩, by rw [← kinds]; exact hc⟩
          · exact ⟨e, (parts e).mpr (.inr ⟨Ne.symm es, Ne.symm ee, em⟩), ⟨elo, ehi⟩, hc⟩
  · exact h

end ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValid
