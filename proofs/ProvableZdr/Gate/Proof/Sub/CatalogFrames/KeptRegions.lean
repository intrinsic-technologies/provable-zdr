import ProvableZdr.Gate.Proof.Sub.CatalogFrames.Kept
import ProvableZdr.Llama2c.Basic.Space.Regions

/-! # Region edits keep the frame of `.kept`

`mprotect`, `munmap` and `brk` change the regions and pages of the caller's space: they split
regions at a range's ends (`AddressSpace.splitRange`), change a region property over a range
(`AddressSpace.modifyRegions`, under `protectPages`), remove a range (`AddressSpace.unmapPages`),
map fresh zeroed pages (`KernelData.mapFreshPages`) and move the program break. None changes the
file system, a file byte, a tty, a pipe, an open description or a VM, and each keeps the pages
sealed:

- an edit that keeps or drops pages and whose every region lies, at each page it covers, in an
  earlier region whose private file kind it keeps (`Edited`), keeps every field of
  `FilePagesSealed` (`sealed_modifySpace`);
- splits, property changes that keep page counts and kinds, removals, and changes outside the
  regions and pages are such edits;
- fresh pages lie at and above the allocator's old cursor, above every file page
  (`sealed_mapFreshPages`, after `Handlers.sealed_grow`).

The leaves register as a `hwalk_leaf` closer (`regions_leaf`). -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk
open LinuxUserProofs.Memory.Regions

set_option maxRecDepth 8000

/-- Regions nonempty and disjoint in key order (`FilePagesSealed.disjoint`). -/
abbrev RegionsDisjoint (sp : AddressSpace) : Prop :=
  (∀ e ∈ sp.regions.toList, 0 < e.2.pageCount) ∧
    sp.regions.toList.Pairwise (fun l r => l.1 + l.2.pageCount ≤ r.1)

/-- An edit of a space that keeps or drops pages, and whose every region lies, at each page it
covers, in a region of the old space whose private file kind it keeps; the edit keeps the regions
disjoint and unshared. -/
structure Edited (sp sp' : AddressSpace) : Prop where
  pages : ∀ q d, sp'.pages.get? q = some d → sp.pages.get? q = some d
  refines : Refines sp sp' 0 0
  disjoint : RegionsDisjoint sp'
  unshared : RegionsUnshared sp'

namespace Edited

theorem refl {sp : AddressSpace} (d : RegionsDisjoint sp) (u : RegionsUnshared sp) : Edited sp sp :=
  ⟨fun _ _ h => h, .refl sp 0 0, d, u⟩

theorem trans {a b c : AddressSpace} (ab : Edited a b) (bc : Edited b c) : Edited a c :=
  ⟨fun q d h => ab.pages q d (bc.pages q d h), ab.refines.trans bc.refines, bc.disjoint, bc.unshared⟩

/-- An edit outside the regions and pages. -/
theorem same {sp sp' : AddressSpace} (d : RegionsDisjoint sp) (u : RegionsUnshared sp)
    (regions : sp'.regions = sp.regions) (pages : sp'.pages = sp.pages) : Edited sp sp' :=
  ⟨fun _ _ h => by rw [pages] at h; exact h,
    fun s r mem _ lo hi _ => ⟨s, r, by rw [regions] at mem; exact mem, lo, hi, id⟩,
    by unfold RegionsDisjoint; rw [regions]; exact d,
    by intro e mem; rw [regions] at mem; exact u e mem⟩

end Edited

/-- A space function whose every application to a sealed space is an `Edited` edit. -/
def SpaceEdit (f : AddressSpace → AddressSpace) : Prop :=
  ∀ sp, RegionsDisjoint sp → RegionsUnshared sp → Edited sp (f sp)

private theorem space?_modifySpace' (k : KernelData) (id j : AddressSpaceId)
    (f : AddressSpace → AddressSpace) :
    (k.modifySpace id f).space? j = if id = j then (k.space? j).map f else k.space? j := by
  by_cases h : id = j
  · subst h
    simp [KernelData.space?, KernelData.modifySpace, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_modify_self]
  · simp [KernelData.space?, KernelData.modifySpace, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_modify, h]

/-- The edited space of `j` in `k.modifySpace id f` comes from a space of `k`: the same one, or
`f` applied to it. -/
private theorem modified_space {f : AddressSpace → AddressSpace} (hf : SpaceEdit f) {k : KernelData}
    (sealed : FilePagesSealed k) {id j : AddressSpaceId} {sp' : AddressSpace}
    (found : (k.modifySpace id f).space? j = some sp') :
    ∃ sp, k.space? j = some sp ∧ Edited sp sp' := by
  rw [space?_modifySpace'] at found
  cases hsp : k.space? j with
  | none => rw [hsp] at found; split at found <;> cases found
  | some sp =>
    rw [hsp] at found
    have d := sealed.disjoint j sp hsp
    have u := sealed.unshared j sp hsp
    split at found
    · simp only [Option.map_some, Option.some.injEq] at found
      subst found
      exact ⟨sp, rfl, hf sp d u⟩
    · simp only [Option.some.injEq] at found
      subst found
      exact ⟨sp, rfl, .refl d u⟩

/-- **Space edits keep the pages sealed.** -/
theorem sealed_modifySpace {f : AddressSpace → AddressSpace} (hf : SpaceEdit f) (k : KernelData)
    (id : AddressSpaceId) : SealedFrame k (k.modifySpace id f) := by
  intro sealed
  refine ⟨⟨rfl, fun _ _ _ _ => rfl⟩, ⟨sealed.allocated, ?_, ?_, ?_, ?_⟩⟩
  · intro j sp' found q data bp stored backed mem s r member lo hi
    obtain ⟨sp, at_, e⟩ := modified_space hf sealed found
    obtain ⟨s', r', member', lo', hi', pf⟩ := e.refines s r member q lo hi (Or.inr (Nat.zero_le _))
    obtain ⟨pf', st⟩ := sealed.covered j sp at_ q data bp (e.pages q data stored) backed mem
      s' r' member' lo' hi'
    exact ⟨pf pf', st⟩
  · intro j sp' found q d bp stored backed
    obtain ⟨sp, at_, e⟩ := modified_space hf sealed found
    exact sealed.stored j sp at_ q d bp (e.pages q d stored) backed
  · intro j sp' found
    obtain ⟨_, _, e⟩ := modified_space hf sealed found
    exact e.disjoint
  · intro j sp' found
    obtain ⟨_, _, e⟩ := modified_space hf sealed found
    exact e.unshared

/-! ## The edits -/

/-- An edit outside the regions and pages, such as a move of the program break. -/
theorem SpaceEdit.same {f : AddressSpace → AddressSpace}
    (h : ∀ sp, (f sp).regions = sp.regions ∧ (f sp).pages = sp.pages) : SpaceEdit f :=
  fun sp d u => .same d u (h sp).1 (h sp).2

theorem splitAt_pages (sp : AddressSpace) (c : Nat) : (sp.splitAt c).pages = sp.pages := by
  unfold AddressSpace.splitAt
  split
  · rfl
  · split <;> rfl

/-- The regions after a split at `c`: the old ones, or the two halves of the region around `c`. -/
theorem splitAt_member (sp : AddressSpace) (c : Nat) (e : Nat × AddressSpace.Region)
    (mem : e ∈ (sp.splitAt c).regions.toList) :
    e ∈ sp.regions.toList ∨ ∃ first region, (first, region) ∈ sp.regions.toList ∧ first < c ∧
      c < first + region.pageCount ∧
      (e = (first, region.slice 0 (c - first)) ∨
        e = (c, region.slice (c - first) (region.pageCount - (c - first)))) := by
  unfold AddressSpace.splitAt at mem
  split at mem
  · exact .inl mem
  · rename_i first region atCut
    obtain ⟨member, lo, hi⟩ := region?_eq_some _ _ _ atCut
    dsimp only at lo hi
    split at mem
    · exact .inl mem
    · rename_i ne
      have ne : c ≠ first := by simpa using ne
      rcases (insert_regions_member _ _ _ e).mp mem with h | ⟨_, h⟩
      · exact .inr ⟨first, region, member, by omega, hi, .inr h.symm⟩
      · rcases (insert_regions_member _ _ _ e).mp h with h | ⟨_, h⟩
        · exact .inr ⟨first, region, member, by omega, hi, .inl h.symm⟩
        · exact .inl h

theorem edited_splitAt (sp : AddressSpace) (c : Nat) (d : RegionsDisjoint sp)
    (u : RegionsUnshared sp) : Edited sp (sp.splitAt c) := by
  refine ⟨fun q dd h => by rw [splitAt_pages] at h; exact h, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro s r mem q lo hi _
    rcases splitAt_member sp c _ mem with old | ⟨first, region, member, l, h, eq | eq⟩
    · exact ⟨s, r, old, lo, hi, id⟩
    · simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      refine ⟨s, region, member, lo, ?_, fun pf => (IsPF.advance _ _).mpr pf⟩
      simp only [AddressSpace.Region.slice] at hi
      omega
    · simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      refine ⟨first, region, member, by omega, ?_, fun pf => (IsPF.advance _ _).mpr pf⟩
      simp only [AddressSpace.Region.slice] at hi
      omega
  · intro e mem
    rcases splitAt_member sp c _ mem with old | ⟨first, region, member, l, h, rfl | rfl⟩
    · exact d.1 e old
    · show 0 < c - first
      omega
    · show 0 < region.pageCount - (c - first)
      omega
  · exact (ProvableZdr.Llama2c.Basic.Space.Regions.splitAt sp c d.2).1
  · intro e mem
    rcases splitAt_member sp c _ mem with old | ⟨first, region, member, _, _, rfl | rfl⟩
    · exact u e old
    · exact NotShared.advance (u _ member) _
    · exact NotShared.advance (u _ member) _

theorem edited_splitRange (sp : AddressSpace) (start count : Nat) (d : RegionsDisjoint sp)
    (u : RegionsUnshared sp) : Edited sp (sp.splitRange start count) := by
  unfold AddressSpace.splitRange
  split
  · exact .refl d u
  · have one := edited_splitAt sp start d u
    exact one.trans (edited_splitAt _ _ one.disjoint one.unshared)

theorem SpaceEdit.splitRange (start count : Nat) :
    SpaceEdit (fun sp => sp.splitRange start count) :=
  fun sp d u => edited_splitRange sp start count d u

/-- A split at `c`, when a condition holds, after an edit. -/
theorem Edited.splitIf {sp a : AddressSpace} (h : Edited sp a) (c : Nat) (b : Bool) :
    Edited sp (if b = true then a.splitAt c else a) := by
  cases b
  · exact h
  · exact h.trans (edited_splitAt a c h.disjoint h.unshared)

/-- A change of every region by a function that keeps page counts and kinds. -/
theorem edited_mapRegions (sp : AddressSpace) (g : Nat → AddressSpace.Region → AddressSpace.Region)
    (hg : ∀ a r, (g a r).pageCount = r.pageCount ∧ (g a r).kind = r.kind)
    (d : RegionsDisjoint sp) (u : RegionsUnshared sp) :
    Edited sp { sp with regions := sp.regions.map g } := by
  have mem_iff : ∀ e, e ∈ (sp.regions.map g).toList ↔
      ∃ x ∈ sp.regions.toList, (x.1, g x.1 x.2) = e := by
    intro e
    rw [Std.TreeMap.toList_map, List.mem_map]
  refine ⟨fun _ _ h => h, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro s r mem q lo hi _
    obtain ⟨⟨s', r'⟩, member, eq⟩ := (mem_iff _).mp mem
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    refine ⟨s', r', member, lo, by rw [(hg s' r').1] at hi; exact hi, ?_⟩
    intro pf
    show IsPF (g s' r').kind
    rw [(hg s' r').2]
    exact pf
  · intro e mem
    obtain ⟨⟨s', r'⟩, member, rfl⟩ := (mem_iff _).mp mem
    show 0 < (g s' r').pageCount
    rw [(hg s' r').1]
    exact d.1 _ member
  · show (sp.regions.map g).toList.Pairwise _
    rw [Std.TreeMap.toList_map, List.pairwise_map]
    apply d.2.imp
    intro x y h
    show x.1 + (g x.1 x.2).pageCount ≤ y.1
    rw [(hg x.1 x.2).1]
    exact h
  · intro e mem
    obtain ⟨⟨s', r'⟩, member, rfl⟩ := (mem_iff _).mp mem
    show NotShared (g s' r').kind
    rw [(hg s' r').2]
    exact u _ member

theorem Edited.mapRegions {sp a : AddressSpace} (h : Edited sp a)
    (g : Nat → AddressSpace.Region → AddressSpace.Region)
    (hg : ∀ a r, (g a r).pageCount = r.pageCount ∧ (g a r).kind = r.kind) :
    Edited sp { a with regions := a.regions.map g } :=
  h.trans (edited_mapRegions a g hg h.disjoint h.unshared)

/-- A change of a region property over a range (`modifyRegions`) by a change that keeps page counts
and kinds: endpoint splits, then the change. -/
theorem edited_modifyRegions (sp : AddressSpace) (start count : Nat)
    (change : AddressSpace.Region → AddressSpace.Region)
    (hc : ∀ r, (change r).pageCount = r.pageCount ∧ (change r).kind = r.kind)
    (d : RegionsDisjoint sp) (u : RegionsUnshared sp) :
    Edited sp (sp.modifyRegions start count change) := by
  unfold AddressSpace.modifyRegions
  dsimp only
  split
  · exact .refl d u
  · refine Edited.mapRegions (Edited.splitIf (Edited.splitIf (.refl d u) _ _) _ _) _ ?_
    intro a r
    (try dsimp only)
    split
    · exact hc r
    · exact ⟨rfl, rfl⟩

theorem SpaceEdit.protectPages (start count : Nat) (p : AddressSpace.Permissions) :
    SpaceEdit (fun sp => sp.protectPages start count p) :=
  fun sp d u => edited_modifyRegions sp start count (fun r => { r with permissions := p })
    (fun _ => ⟨rfl, rfl⟩) d u

/-- A piece of a region outside an interval has the region's kind, advanced. -/
private theorem outside_isPF {O q : AddressSpace.Region} {f start count k : Nat}
    (h : (k, q) ∈ O.outside f start count) : IsPF q.kind ↔ IsPF O.kind := by
  unfold AddressSpace.Region.outside at h
  by_cases hd : f + O.pageCount ≤ start ∨ start + count ≤ f
  · have : (decide (f + O.pageCount ≤ start) || decide (start + count ≤ f)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hd
    simp only [this, ite_true, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact Iff.rfl
  · have : (decide (f + O.pageCount ≤ start) || decide (start + count ≤ f)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [this, Bool.false_eq_true, ite_false, List.mem_append] at h
    rcases h with h | h
    · split at h
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        exact IsPF.advance _ _
      · exact nomatch h
    · split at h
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        exact IsPF.advance _ _
      · exact nomatch h

theorem edited_unmapPages (sp : AddressSpace) (start count : Nat) (d : RegionsDisjoint sp)
    (u : RegionsUnshared sp) : Edited sp (sp.unmapPages start count) := by
  by_cases zero : count = 0
  · subst zero
    have same : sp.unmapPages start 0 = sp := by simp [AddressSpace.unmapPages]
    rw [same]
    exact .refl d u
  refine ⟨?_, ?_, ⟨unmapPages_regions_positive sp start count d.1 d.2,
    unmapPages_regions_ordered sp start count d.1 d.2⟩, ?_⟩
  · intro q dd h
    rw [unmapPages_page] at h
    split at h
    · exact h
    · cases h
  · intro s r mem q lo hi _
    obtain ⟨⟨f, O⟩, source, piece⟩ :=
      (unmapPages_regions_member sp start count (by omega) d.1 d.2 _).mp mem
    dsimp only at piece
    obtain ⟨_, flo, fhi, _⟩ := VM.mem_outside piece
    exact ⟨f, O, source, by omega, by omega, (outside_isPF piece).mpr⟩
  · intro e mem
    obtain ⟨O, source, piece⟩ :=
      (unmapPages_regions_member sp start count (by omega) d.1 d.2 _).mp mem
    exact outside_unshared (u O source) piece

theorem SpaceEdit.unmapPages (start count : Nat) : SpaceEdit (fun sp => sp.unmapPages start count) :=
  fun sp d u => edited_unmapPages sp start count d u

/-! ## Fresh pages -/

theorem mapFreshPages_eq (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (perm : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (gd : Bool) :
    k.mapFreshPages id start count perm kind gd =
      { k with backing := grownBacking k count }.modifySpace id
        (·.mapPages start k.backing.nextPage count perm kind gd) := rfl

/-- **`KernelData.mapFreshPages`.** Fresh zeroed pages lie at and above the allocator's old cursor:
the file pages lie below it, so their bytes stay; the new pages name no file page; and every region
covering an older page lies, there, in a region that covered it before, of the same private-file
kind. -/
theorem sealed_mapFreshPages (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (perm : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (gd : Bool)
    (nk : NotShared kind) :
    SealedFrame k (k.mapFreshPages id start count perm kind gd) := by
  intro sealed
  rw [mapFreshPages_eq]
  have bytes : ∀ p ∈ k.fileSystem.pages, ∀ off < BackingStore.pageSize,
      (grownBacking k count).read p off = k.backing.read p off := by
    intro p hp off hoff
    show (BackingStore.clearPages _ _ _).read p off = _
    rw [LinuxUserProofs.Memory.read_clearPages]
    have old := sealed.allocated p hp
    have below : p * BackingStore.pageSize + off < k.backing.nextPage * BackingStore.pageSize := by
      calc
        _ < p * BackingStore.pageSize + BackingStore.pageSize := Nat.add_lt_add_left hoff _
        _ = (p + 1) * BackingStore.pageSize := (Nat.succ_mul _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ old
    rw [ite_eq_left (Or.inl below)]
    rfl
  by_cases hc : count = 0
  · subst hc
    have mid : FilePagesSealed { k with backing := grownBacking k 0 } :=
      sealed.same rfl (Nat.add_zero _) rfl
    have e : SpaceEdit (·.mapPages start k.backing.nextPage 0 perm kind gd) :=
      SpaceEdit.same fun sp => by simp [AddressSpace.mapPages, AddressSpace.mapRegion]
    exact ⟨⟨rfl, bytes⟩, (sealed_modifySpace e _ id mid).2⟩
  refine ⟨⟨rfl, bytes⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p hp
    exact Nat.lt_of_lt_of_le (sealed.allocated p hp) (Nat.le_add_right _ count)
  · intro j space' found' q data bp stored backed mem s r member lo hi
    rw [space?_modifySpace'] at found'
    by_cases hj : id = j
    · subst hj
      simp only [ite_true] at found'
      change (k.space? id).map (·.mapPages start k.backing.nextPage count perm kind gd) =
        some space' at found'
      cases hsp : k.space? id with
      | none => rw [hsp] at found'; cases found'
      | some sp =>
        rw [hsp] at found'
        simp only [Option.map_some, Option.some.injEq] at found'
        subst found'
        have hR : ({ pageCount := count, permissions := perm, kind := kind, growsDown := gd } :
            AddressSpace.Region).pageCount ≠ 0 := hc
        have r1 : Refines sp (sp.mapPages start k.backing.nextPage count perm kind gd) start count :=
          mapRegion_refines sp start _
            (fun offset => ({ backing := some (k.backing.nextPage + offset) } : AddressSpace.Page)) hR
        have pageAt : (sp.mapPages start k.backing.nextPage count perm kind gd).pages[q]? =
            if start ≤ q ∧ q < start + count then
              some ({ backing := some (k.backing.nextPage + (q - start)) } : AddressSpace.Page)
            else sp.pages[q]? :=
          VM.mapRegion_pages sp start _
            (fun offset => ({ backing := some (k.backing.nextPage + offset) } : AddressSpace.Page)) hR q
        rw [Std.TreeMap.get?_eq_getElem?, pageAt] at stored
        split at stored
        · simp only [Option.some.injEq] at stored
          subst stored
          simp only [Option.some.injEq] at backed
          subst backed
          exact absurd (sealed.allocated _ mem) (Nat.not_lt.mpr (Nat.le_add_right _ _))
        · rename_i outside
          have apart : q < start ∨ start + count ≤ q := by omega
          obtain ⟨s', r', member', lo', hi', pf⟩ := r1 s r member q lo hi apart
          obtain ⟨pf', st⟩ := sealed.covered id sp hsp q data bp
            (by rw [Std.TreeMap.get?_eq_getElem?]; exact stored) backed mem s' r' member' lo' hi'
          exact ⟨pf pf', st⟩
    · simp only [hj, ite_false] at found'
      exact sealed.covered j space' found' q data bp stored backed mem s r member lo hi
  · intro j space' found' q data bp stored backed
    rw [space?_modifySpace'] at found'
    by_cases hj : id = j
    · subst hj
      simp only [ite_true] at found'
      change (k.space? id).map (·.mapPages start k.backing.nextPage count perm kind gd) =
        some space' at found'
      cases hsp : k.space? id with
      | none => rw [hsp] at found'; cases found'
      | some sp =>
        rw [hsp] at found'
        simp only [Option.map_some, Option.some.injEq] at found'
        subst found'
        have hR : ({ pageCount := count, permissions := perm, kind := kind, growsDown := gd } :
            AddressSpace.Region).pageCount ≠ 0 := hc
        have pageAt : (sp.mapPages start k.backing.nextPage count perm kind gd).pages[q]? =
            if start ≤ q ∧ q < start + count then
              some ({ backing := some (k.backing.nextPage + (q - start)) } : AddressSpace.Page)
            else sp.pages[q]? :=
          VM.mapRegion_pages sp start _
            (fun offset => ({ backing := some (k.backing.nextPage + offset) } : AddressSpace.Page)) hR q
        rw [Std.TreeMap.get?_eq_getElem?, pageAt] at stored
        split at stored
        · rename_i inside
          simp only [Option.some.injEq] at stored
          subst stored
          simp only [Option.some.injEq] at backed
          subst backed
          show k.backing.nextPage + (q - start) < k.backing.nextPage + count
          exact Nat.add_lt_add_left (by omega) _
        · exact Nat.lt_of_lt_of_le (sealed.stored id sp hsp q data bp
            (by rw [Std.TreeMap.get?_eq_getElem?]; exact stored) backed) (Nat.le_add_right _ count)
    · simp only [hj, ite_false] at found'
      exact Nat.lt_of_lt_of_le (sealed.stored j space' found' q data bp stored backed)
        (Nat.le_add_right _ count)
  · intro j space' found'
    rw [space?_modifySpace'] at found'
    by_cases hj : id = j
    · subst hj
      simp only [ite_true] at found'
      change (k.space? id).map (·.mapPages start k.backing.nextPage count perm kind gd) =
        some space' at found'
      cases hsp : k.space? id with
      | none => rw [hsp] at found'; cases found'
      | some sp =>
        rw [hsp] at found'
        simp only [Option.map_some, Option.some.injEq] at found'
        subst found'
        obtain ⟨pos, ord⟩ := sealed.disjoint id sp hsp
        exact ⟨mapRegion_regions_positive sp start _ _ pos ord,
          mapRegion_regions_ordered sp start _ _ pos ord⟩
    · simp only [hj, ite_false] at found'
      exact sealed.disjoint j space' found'
  · intro j space' found'
    rw [space?_modifySpace'] at found'
    by_cases hj : id = j
    · subst hj
      simp only [ite_true] at found'
      change (k.space? id).map (·.mapPages start k.backing.nextPage count perm kind gd) =
        some space' at found'
      cases hsp : k.space? id with
      | none => rw [hsp] at found'; cases found'
      | some sp =>
        rw [hsp] at found'
        simp only [Option.map_some, Option.some.injEq] at found'
        subst found'
        obtain ⟨pos, ord⟩ := sealed.disjoint id sp hsp
        exact RegionsUnshared.mapRegion (sealed.unshared id sp hsp) pos ord start _ _ nk
    · simp only [hj, ite_false] at found'
      exact sealed.unshared j space' found'

/-! ## The leaves -/

namespace Kept

theorem modifySpace {row : Footprint} {f : AddressSpace → AddressSpace} (hf : SpaceEdit f)
    (k : KernelData) (id : AddressSpaceId) : Kept row k (k.modifySpace id f) :=
  ⟨.of_ttys rfl, fun _ => rfl, fun _ => sealed_modifySpace hf k id, fun _ => rfl, fun _ => rfl,
    fun free => ⟨free.files, free.vms⟩, Nat.le_refl _⟩

/-- A space edit after a kept change. -/
theorem modifySpace_after {row : Footprint} {a k : KernelData} {f : AddressSpace → AddressSpace}
    {id : AddressSpaceId} (h : Kept row a k) (hf : SpaceEdit f) : Kept row a (k.modifySpace id f) :=
  h.trans (modifySpace hf k id)

theorem unmapPages (row : Footprint) (k : KernelData) (id : AddressSpaceId) (start count : Nat) :
    Kept row k (k.unmapPages id start count) :=
  modifySpace (SpaceEdit.unmapPages start count) k id

theorem mapFreshPages (row : Footprint) (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (perm : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (gd : Bool)
    (nk : NotShared kind) : Kept row k (k.mapFreshPages id start count perm kind gd) := by
  have s := sealed_mapFreshPages k id start count perm kind gd nk
  rw [mapFreshPages_eq] at s ⊢
  exact ⟨.of_ttys rfl, fun _ => rfl, fun _ => s, fun _ => rfl, fun _ => rfl,
    fun free => ⟨free.files, free.vms⟩, Nat.le_add_right _ _⟩

end Kept

theorem notShared_privateAnonymous : NotShared .privateAnonymous := by
  intro _ _ h
  cases h

/-- Close a `SpaceEdit` goal for one of the modelled region edits. -/
macro "space_edit" : tactic => `(tactic| first
  | with_reducible exact SpaceEdit.protectPages _ _ _
  | with_reducible exact SpaceEdit.splitRange _ _
  | with_reducible exact SpaceEdit.unmapPages _ _
  | exact SpaceEdit.same fun _ => ⟨rfl, rfl⟩)

/-- The region closers for `Kept row k u`. -/
macro "regions_base" : tactic => `(tactic| first
  | with_reducible exact Kept.unmapPages _ _ _ _ _
  | with_reducible exact Kept.mapFreshPages _ _ _ _ _ _ _ _ notShared_privateAnonymous
  | with_reducible refine Kept.modifySpace_after ?_ (by space_edit))

/-- `kept_leaf` with the region closers. -/
macro "regions_leaf" : tactic => `(tactic| repeat' ((try dsimp only) <;> first
  | kept_base
  | regions_base
  | (intros; injections; subst_vars; done)
  | (intros; injections; subst_vars; kept_base)
  | ((with_reducible show Walk.ExP _ _); intro _ _; (try dsimp only); kept_base)
  | ((with_reducible show Walk.OptP _ _); intro _ _; (try dsimp only); kept_base)
  | ((with_reducible show Walk.ExP _ _); rintro ⟨_, _⟩ _; (try dsimp only); kept_base)
  | ((with_reducible show Walk.OptP _ _); rintro ⟨_, _⟩ _; (try dsimp only); kept_base)
  | owalk
  | split
  | hunfold
  | ktrans
  | eq_route))

macro_rules | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show Kept _ _ _); regions_leaf; done))

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
