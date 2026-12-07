import ProvableZdr.Gate.Proof.BootLowPages
import LinuxUserProofs.VM.StackGrowthMerge

/-! # The image floor below PID 1's stack

A stack growth maps the unmapped pages from a faulting page up to the least mapped page above it,
which must grow down (`StackGrowth.outcome`). PID 1's first ELF segment starts at virtual page
`lowTop` (`0x100`), and the loader maps it with a region that does not grow down
(`image_floor`). While that page keeps such a mapping (`FloorAt`), no growth reaches below it.

* `mapPages_mapping_below`, `grow_mapping_below`: mapping pages at `start`, or growing a stack
  there, keeps the mapping of every page below `start`.
* `setPage_floor`: replacing a page entry keeps its mapping's presence and `growsDown`.
* `image_floor`: the loader's image maps `lowTop` with a region that does not grow down. -/

namespace ProvableZdr.Gate.Proof.Cut
open Spec Spec.Gate LinuxUser LinuxUser.Loader LinuxUserPrelude LinuxUserProofs

/-- The first virtual page of the first ELF segment (`0x100000`). -/
def lowTop : Nat := 0x100

/-- Page `P` of `sp` has a mapping that does not grow down. -/
def FloorAt (sp : AddressSpace) (P : Nat) : Prop :=
  ∃ m, sp.mapping? P = some m ∧ m.growsDown = false

namespace LowGrowth

/-- Copy of `LinuxUserProofs.VM.predecessor_cases` (private in `VM/StackGrowthMerge.lean`). -/
private theorem predecessor_cases {β : Type} (t : Std.TreeMap Nat β) (p : Nat) :
    (∀ k, k ≤ p → t[k]? = none) ∨
    ∃ f r, t[f]? = some r ∧ f ≤ p ∧ ∀ k, f < k → k ≤ p → t[k]? = none := by
  induction p with
  | zero =>
    cases found : t[0]? with
    | none => exact Or.inl fun k low => (Nat.eq_zero_of_le_zero low) ▸ found
    | some r => exact Or.inr ⟨0, r, found, by omega, by intros; omega⟩
  | succ p ih =>
    cases found : t[p+1]? with
    | some r => exact Or.inr ⟨p+1, r, found, by omega, by intros; omega⟩
    | none =>
      rcases ih with empty | ⟨f,r,entry,bound,last⟩
      · exact Or.inl fun k low => if eq : k = p+1 then eq ▸ found else empty k (by omega)
      · exact Or.inr ⟨f,r,entry,by omega,fun k gt low =>
          if eq : k = p+1 then eq ▸ found else last k gt (by omega)⟩

/-- Copy of `LinuxUserProofs.VM.predecessor_none` (private in `VM/StackGrowthMerge.lean`). -/
private theorem predecessor_none {β : Type} (t : Std.TreeMap Nat β) (p : Nat)
    (empty : ∀ k, k ≤ p → t[k]? = none) : t.getEntryLE? p = none := by
  change Std.DTreeMap.Internal.Impl.Const.getEntryLE? p t.inner.inner = _
  rw [Std.DTreeMap.Internal.Impl.Const.getEntryLE?_eq_map,
    Std.DTreeMap.Internal.Impl.getEntryLE?_eq_findRev? t.inner.wf.ordered,
    List.findRev?_eq_find?_reverse]
  have none : t.inner.inner.toListModel.reverse.find?
      (fun e => (compare e.1 p).isLE) = none := by
    apply List.find?_eq_none.mpr
    intro e mem ok
    have entry : (e.1,e.2) ∈ t.toList := by
      change _ ∈ Std.DTreeMap.Internal.Impl.Const.toList t.inner.inner
      rw [Std.DTreeMap.Internal.Impl.Const.toList_eq_toListModel_map]
      exact List.mem_map.mpr ⟨e, List.mem_reverse.mp mem, rfl⟩
    have present := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp entry
    rw [empty _ (Nat.isLE_compare.mp ok)] at present
    cases present
  rw [none]
  rfl

/-- Copy of `LinuxUserProofs.VM.keptRegion` (private in `VM/StackGrowthMerge.lean`). -/
private def keptRegion (start k : Nat) (r : AddressSpace.Region) : AddressSpace.Region :=
  if k < start then {r with pageCount := min r.pageCount (start - k)} else r

/-- Copy of `LinuxUserProofs.VM.outside_kept_region` (private in `VM/StackGrowthMerge.lean`). -/
private theorem outside_kept_region (f start count k : Nat) (r q : AddressSpace.Region)
    (apart : k < start ∨ start + count < k) :
    (k,q) ∈ r.outside f start count ↔ f = k ∧ q = keptRegion start k r := by
  by_cases same : f = k
  · subst f
    simp only [true_and]
    by_cases left : k < start
    · by_cases before : k + r.pageCount ≤ start
      · rw [VM.outside_of_apart r (Or.inl before)]
        simp [keptRegion, left, Nat.min_eq_left (show r.pageCount ≤ start-k by omega)]
      · have endpoint : ¬start + count ≤ k := by omega
        have advance : r.kind.advance 0 = r.kind := by
          cases r.kind <;> simp [AddressSpace.BackingKind.advance]
        simp only [AddressSpace.Region.outside, Bool.or_eq_true, decide_eq_true_eq, before,
          endpoint, or_self, ↓reduceIte, left, List.mem_append, List.mem_singleton,
          Prod.mk.injEq, true_and, keptRegion, AddressSpace.Region.slice, advance,
          Nat.min_eq_right (show start-k ≤ r.pageCount by omega)]
        split <;> simp [show k ≠ start+count by omega]
    · have after : start+count < k := by omega
      rw [VM.outside_of_apart r (Or.inr (Nat.le_of_lt after))]
      simp [keptRegion, left]
  · simp only [same, false_and, iff_false]
    intro member
    rcases (VM.mem_outside member).2.2.2 with eq | ⟨eq,_⟩ <;> omega

/-- Copy of `LinuxUserProofs.VM.mapPages_kept_region` (private in `VM/StackGrowthMerge.lean`). -/
private theorem mapPages_kept_region (space : AddressSpace) (start backing count k : Nat)
    (perm : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (down : Bool)
    (nonzero : count ≠ 0) (apart : k < start ∨ start + count < k) :
    (space.mapPages start backing count perm kind down).regions[k]? =
      (space.regions[k]?).map (keptRegion start k) := by
  unfold AddressSpace.mapPages
  rw [VM.mapRegion_regions _ _ _ _ nonzero]
  simp only [Std.TreeMap.getElem?_insert, Nat.compare_eq_eq, show ¬start=k by omega, ↓reduceIte]
  cases original : space.regions[k]? with
  | none =>
    rw [VM.getElem?_foldl_insert_of_not_mem]
    · rfl
    · intro e member eq
      obtain ⟨⟨f,r⟩, source, piece⟩ := List.mem_flatMap.mp member
      have piece' : (k,e.2) ∈ r.outside f start count := by simpa only [← eq] using piece
      have fk := ((outside_kept_region _ _ _ _ _ _ apart).mp piece').1
      subst f
      have entry := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp source
      rw [original] at entry
      cases entry
  | some r =>
    apply VM.getElem?_foldl_insert_of_unique
    · exact List.mem_flatMap.mpr ⟨(k,r),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr original,
        (outside_kept_region k start count k r _ apart).mpr ⟨rfl,rfl⟩⟩
    · intro q member
      obtain ⟨⟨f,r'⟩, source, piece⟩ := List.mem_flatMap.mp member
      obtain ⟨rfl, shape⟩ := (outside_kept_region _ _ _ _ _ _ apart).mp piece
      have entry := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp source
      rw [original] at entry
      cases entry
      exact shape

/-- A space whose page `P` and regions below `start > P` are the old ones, each region cut to end
by `start`, maps `P` as before. -/
private theorem mapping_below_of_kept {sp sp' : AddressSpace} {start P : Nat} (below : P < start)
    (pages : sp'.pages[P]? = sp.pages[P]?)
    (kept : ∀ k, k < start → sp'.regions[k]? = (sp.regions[k]?).map (keptRegion start k)) :
    sp'.mapping? P = sp.mapping? P := by
  unfold AddressSpace.mapping? AddressSpace.region?
  simp only [Std.TreeMap.get?_eq_getElem?, pages]
  rcases predecessor_cases sp.regions P with empty | ⟨f, r, entry, bound, last⟩
  · rw [predecessor_none _ _ empty,
      predecessor_none _ _ (fun k le => by rw [kept k (by omega), empty k le]; rfl)]
  · have lt : f < start := by omega
    have entry' : sp'.regions[f]? = some (keptRegion start f r) := by
      rw [kept f lt, entry]; rfl
    have oldMax : ∀ k v, sp.regions[k]? = some v → k ≤ P → k ≤ f := by
      intro k v hk hle
      by_cases gt : f < k
      · rw [last k gt hle] at hk; cases hk
      · omega
    have newMax : ∀ k v, sp'.regions[k]? = some v → k ≤ P → k ≤ f := by
      intro k v hk hle
      by_cases gt : f < k
      · rw [kept k (by omega), last k gt hle] at hk; cases hk
      · omega
    rw [VM.getEntryLE?_of_max _ entry bound oldMax, VM.getEntryLE?_of_max _ entry' bound newMax]
    have count : (keptRegion start f r).pageCount = min r.pageCount (start - f) := by
      simp only [keptRegion, lt, ite_true]
    cases sp.pages[P]? with
    | none => rfl
    | some data =>
      by_cases inside : P < f + r.pageCount
      · have inside' : P < f + (keptRegion start f r).pageCount := by rw [count]; omega
        simp only [Option.filter, inside, inside', decide_true,
          Option.pure_def, bind, Option.bind]
        simp [keptRegion, lt, AddressSpace.Region.mapping]
      · have outside' : ¬ P < f + (keptRegion start f r).pageCount := by rw [count]; omega
        simp [Option.filter, inside, outside', bind, Option.bind]

/-- Mapping pages at `start` keeps the mapping of every page below it. -/
theorem mapPages_mapping_below (sp : AddressSpace) (start backing count : Nat)
    (perm : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (down : Bool)
    {P : Nat} (below : P < start) :
    (sp.mapPages start backing count perm kind down).mapping? P = sp.mapping? P := by
  by_cases hc : count = 0
  · unfold AddressSpace.mapPages
    rw [VM.mapRegion_zero _ _ _ _ hc]
  · apply mapping_below_of_kept below
    · unfold AddressSpace.mapPages
      rw [VM.mapRegion_pages _ _ _ _ hc, if_neg (fun h => absurd h.1 (by omega))]
    · intro k lt
      exact mapPages_kept_region sp start backing count k perm kind down hc (.inl lt)

/-- A stack growth at `start` keeps the mapping of every page below it. -/
theorem grow_mapping_below (s : KernelData) (sid : AddressSpaceId) (sp : AddressSpace)
    (found : s.space? sid = some sp) (start count : Nat) (perm : AddressSpace.Permissions)
    (kind : AddressSpace.BackingKind) {P : Nat} (below : P < start) :
    ∃ grown, (StackGrowth.grow s sid start count perm kind).space? sid = some grown ∧
      grown.mapping? P = sp.mapping? P := by
  by_cases hc : count = 0
  · subst count
    exact ⟨sp, by simpa only [StackGrowth.grow, beq_self_eq_true, ite_true] using found, rfl⟩
  · change s.spaces[sid]? = some sp at found
    simp only [StackGrowth.grow, beq_iff_eq, hc, ite_false, KernelData.space?,
      KernelData.mapFreshPages, KernelData.allocateZeroed, KernelData.allocate,
      BackingStore.allocate, KernelData.modifySpace, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_modify_self, found, Option.map_some]
    refine ⟨_, rfl, ?_⟩
    split
    · split
      · exact mapPages_mapping_below _ _ _ _ _ _ _ below
      · apply mapping_below_of_kept below
        · change (sp.mapPages _ _ _ _ _ _).pages[P]? = _
          unfold AddressSpace.mapPages
          rw [VM.mapRegion_pages _ _ _ _ hc, if_neg (fun h => absurd h.1 (by omega))]
        · intro k lt
          simp only [Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_erase, Nat.compare_eq_eq,
            show ¬start = k by omega, show ¬start + count = k by omega, ↓reduceIte]
          exact mapPages_kept_region sp start _ count k perm kind true hc (.inl lt)
    · exact mapPages_mapping_below _ _ _ _ _ _ _ below

/-- Replacing a page entry keeps the presence and the `growsDown` of every page's mapping. -/
theorem setPage_floor {sp : AddressSpace} {P : Nat} (page : Nat) (d : AddressSpace.Page)
    (floor : FloorAt sp P) : FloorAt (sp.setPage page d) P := by
  obtain ⟨m, mapped, down⟩ := floor
  unfold AddressSpace.mapping? at mapped
  simp only [Std.TreeMap.get?_eq_getElem?, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at mapped
  obtain ⟨data, entry, ⟨first, region⟩, found, rfl⟩ := mapped
  refine ⟨region.mapping (P - first) (if page = P then d else data), ?_, down⟩
  have region' : (sp.setPage page d).region? P = some (first, region) := found
  unfold AddressSpace.mapping?
  simp only [Std.TreeMap.get?_eq_getElem?, region']
  simp only [AddressSpace.setPage, Std.TreeMap.getElem?_modify, Nat.compare_eq_eq]
  by_cases same : page = P
  · subst same
    simp [entry, bind, Option.bind]
  · simp [same, entry, bind, Option.bind]

end LowGrowth

/-! ## The loader's floor -/

namespace LowGrowth

/-- The first ELF segment of the gate image. -/
def firstSegment : LoadSegment := ⟨5, 0x1000, 0x100000, 0x1ce9f, 0x1ce9f, 4096⟩

/-- Copy of `Control.region` (private in `SegmentLayout.lean`) for the first segment. -/
private def firstRegion : AddressSpace.Region :=
  { pageCount := (firstSegment.bssEnd - firstSegment.vaddr) / pageSize,
    permissions := firstSegment.permissions, kind := .elfImage }

set_option maxRecDepth 100000 in
private theorem first_normalized (img : Loader.Image) :
    mapSegment Qemu.image img firstSegment =
      mapFresh img firstSegment.vaddr firstRegion.pageCount firstSegment.permissions
        [(0, VM.fileBytes Qemu.image firstSegment)] .elfImage false := rfl

/-- The loader's image maps `lowTop` with the first segment's region, which does not grow down. -/
theorem image_floor (arg : Loader.Input) (config : Loader.Launch) (choice : Loader.Choice) :
    FloorAt (Loader.image Qemu.image arg config choice).space lowTop := by
  have split : Qemu.image.loads = firstSegment :: Qemu.image.loads.tail := rfl
  have later : ∀ t ∈ Qemu.image.loads.tail, t.filesz ≤ t.memsz ∧
      (lowTop + firstRegion.pageCount) * BackingStore.pageSize ≤ pageStart t.vaddr := by
    decide +kernel
  have count : firstRegion.pageCount = 0x1d := by decide
  rw [VM.image_eq_stack]
  dsimp only
  rw [Qemu.foldl_unshifted, split, List.foldl_cons]
  generalize VM.stackImage Qemu.image arg config choice = img
  let data : AddressSpace.Page := {backing := some img.backing.nextPage}
  have start : firstSegment.vaddr / pageSize = lowTop := by decide
  have space : (mapSegment Qemu.image img firstSegment).space =
      img.space.mapPages lowTop img.backing.nextPage firstRegion.pageCount firstSegment.permissions
        .elfImage false := by
    rw [first_normalized, VM.mapFresh_space, start]
  have held : VM.PageHeld (mapSegment Qemu.image img firstSegment) lowTop firstRegion lowTop := by
    unfold VM.PageHeld
    rw [space]
    refine ⟨VM.owns_mapRegion_new _ _ _ _ (by rw [count]; decide), Nat.le_refl _,
      by rw [count]; decide, data, img.backing.nextPage, ?_, rfl, ?_⟩
    · unfold AddressSpace.mapPages
      rw [VM.mapRegion_pages _ _ _ _ (by rw [count]; decide), if_pos (by rw [count]; decide)]
      rfl
    · rw [first_normalized, VM.mapFresh_nextPage, count]
      exact Nat.lt_add_of_pos_right (by decide)
  have final := VM.PageHeld.foldl (mapSegment Qemu.image) Qemu.image.loads.tail _
    (fun im t member prior => prior.mapSegment_apart (later t member).1
      (.inr (.inr (later t member).2))) held
  obtain ⟨own, lo, hi, d, _, page, _, _⟩ := final
  exact ⟨_, VM.mapping?_of_owns own lo hi page, rfl⟩

end LowGrowth

end ProvableZdr.Gate.Proof.Cut
