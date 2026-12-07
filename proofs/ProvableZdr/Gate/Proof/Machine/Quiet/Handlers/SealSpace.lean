import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealWalk
import ProvableZdr.Llama2c.Basic.Space.Regions

/-! # The seal of one address space

`SpaceSealed P N sp` is the seal's part for one space, with the file pages `P` and the backing
cursor `N`, where `covered` is stated per page, through `mapping?`. For ordered regions this is
the region form of `FilePagesSealed` (`SpaceSealed.of_sealed`, `FilePagesSealed.of_spaceSealed`).
Unmapping a range, splitting regions and mapping a region whose pages name no file page keep it,
so a step that changes spaces only by these keeps the seal (`SealKept.modifySpace`). -/

set_option linter.unusedSectionVars false

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUserProofs.Memory.Regions

/-- The seal's clauses for one space. -/
structure SpaceSealed (P : List BackingStore.PageId) (N : Nat) (sp : AddressSpace) : Prop where
  covered : ∀ q d bp, sp.pages.get? q = some d → d.backing = some bp → bp ∈ P →
    ∀ m, sp.mapping? q = some m → IsPF m.kind ∧ m.fileState = .file
  stored : ∀ q d bp, sp.pages.get? q = some d → d.backing = some bp → bp < N
  positive : ∀ e ∈ sp.regions.toList, 0 < e.2.pageCount
  ordered : sp.regions.toList.Pairwise (fun l r => l.1 + l.2.pageCount ≤ r.1)
  unshared : RegionsUnshared sp

theorem mapping?_eq_some {sp : AddressSpace} {q : Nat} {m : AddressSpace.Mapping}
    (h : sp.mapping? q = some m) :
    ∃ d s r, sp.pages.get? q = some d ∧ sp.region? q = some (s, r) ∧ m = r.mapping (q - s) d := by
  unfold AddressSpace.mapping? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨d, hd, ⟨s, r⟩, hr, rfl⟩ := h
  exact ⟨d, s, r, hd, hr, rfl⟩

theorem SpaceSealed.of_sealed {k : KernelData} (sealed : FilePagesSealed k) {id : AddressSpaceId}
    {sp : AddressSpace} (found : k.space? id = some sp) :
    SpaceSealed k.fileSystem.pages k.backing.nextPage sp where
  covered q d bp hd hb mem m hm := by
    obtain ⟨d', s, r, hd', hr, rfl⟩ := mapping?_eq_some hm
    rw [hd] at hd'
    cases hd'
    obtain ⟨member, lo, hi⟩ := region?_eq_some sp q _ hr
    obtain ⟨pf, st⟩ := sealed.covered id sp found q d bp hd hb mem s r member lo hi
    exact ⟨(IsPF.advance r.kind (q - s)).mpr pf, st⟩
  stored := sealed.stored id sp found
  positive := (sealed.disjoint id sp found).1
  ordered := (sealed.disjoint id sp found).2
  unshared := sealed.unshared id sp found

theorem FilePagesSealed.of_spaceSealed {u : KernelData}
    (allocated : ∀ p ∈ u.fileSystem.pages, p < u.backing.nextPage)
    (spaces : ∀ id sp, u.space? id = some sp →
      SpaceSealed u.fileSystem.pages u.backing.nextPage sp) : FilePagesSealed u where
  allocated := allocated
  covered id sp found q d bp hd hb mem s r member lo hi := by
    have ss := spaces id sp found
    have hr := region?_of_mem sp ss.ordered (s, r) member q ⟨lo, hi⟩
    have hd' := hd
    rw [Std.TreeMap.get?_eq_getElem?] at hd'
    have hm : sp.mapping? q = some (r.mapping (q - s) d) := by
      simp [AddressSpace.mapping?, hd', hr]
    obtain ⟨pf, st⟩ := ss.covered q d bp hd hb mem _ hm
    exact ⟨(IsPF.advance r.kind (q - s)).mp pf, st⟩
  stored id sp found := (spaces id sp found).stored
  disjoint id sp found := ⟨(spaces id sp found).positive, (spaces id sp found).ordered⟩
  unshared id sp found := (spaces id sp found).unshared

theorem SpaceSealed.mono {P P' : List BackingStore.PageId} {N N' : Nat} {sp : AddressSpace}
    (h : SpaceSealed P N sp) (sub : ∀ p ∈ P', p ∈ P) (le : N ≤ N') : SpaceSealed P' N' sp where
  covered q d bp hd hb mem := h.covered q d bp hd hb (sub bp mem)
  stored q d bp hd hb := Nat.lt_of_lt_of_le (h.stored q d bp hd hb) le
  positive := h.positive
  ordered := h.ordered
  unshared := h.unshared

/-! ## Unmapping -/

theorem SpaceSealed.unmapPages {P : List BackingStore.PageId} {N : Nat} {sp : AddressSpace}
    (h : SpaceSealed P N sp) (start count : Nat) : SpaceSealed P N (sp.unmapPages start count) where
  covered q d bp hd hb mem m hm := by
    rw [unmapPages_page] at hd
    rw [← get?_mappings, unmapPages_mapping _ _ _ _ h.positive h.ordered, get?_mappings] at hm
    by_cases hq : q < start ∨ start + count ≤ q
    · simp only [hq, ↓reduceIte] at hd hm
      exact h.covered q d bp hd hb mem m hm
    · simp only [hq, ↓reduceIte] at hd
      cases hd
  stored q d bp hd hb := by
    rw [unmapPages_page] at hd
    by_cases hq : q < start ∨ start + count ≤ q
    · simp only [hq, ↓reduceIte] at hd
      exact h.stored q d bp hd hb
    · simp only [hq, ↓reduceIte] at hd
      cases hd
  positive := unmapPages_regions_positive sp start count h.positive h.ordered
  ordered := unmapPages_regions_ordered sp start count h.positive h.ordered
  unshared := by
    by_cases hc : count = 0
    · have same : sp.unmapPages start count = sp := by simp [AddressSpace.unmapPages, hc]
      rw [same]
      exact h.unshared
    · intro e member
      obtain ⟨original, mem, piece⟩ :=
        (unmapPages_regions_member sp start count (by omega) h.positive h.ordered e).mp member
      exact outside_unshared (h.unshared original mem) piece

/-! ## Splitting -/

theorem splitAt_pages (sp : AddressSpace) (page : Nat) : (sp.splitAt page).pages = sp.pages := by
  unfold AddressSpace.splitAt
  split
  · rfl
  · dsimp only
    split <;> rfl

theorem splitAt_mem {sp : AddressSpace} {page : Nat} {e : Nat × AddressSpace.Region}
    (member : e ∈ (sp.splitAt page).regions.toList) :
    e ∈ sp.regions.toList ∨ ∃ f r, (f, r) ∈ sp.regions.toList ∧ f < page ∧
      page < f + r.pageCount ∧
      (e.2 = r.slice 0 (page - f) ∨ e.2 = r.slice (page - f) (r.pageCount - (page - f))) := by
  unfold AddressSpace.splitAt at member
  split at member
  · exact .inl member
  · rename_i f r found
    obtain ⟨fmem, lo, hi⟩ := region?_eq_some sp page _ found
    dsimp only at lo hi member
    split at member
    · exact .inl member
    · rename_i ne
      have lt : f < page := by
        have : page ≠ f := by simpa using ne
        omega
      rcases (insert_regions_member _ _ _ e).mp member with same | ⟨_, rest⟩
      · exact .inr ⟨f, r, fmem, lt, hi, .inr (by rw [← same])⟩
      · rcases (insert_regions_member _ _ _ e).mp rest with same | ⟨_, old⟩
        · exact .inr ⟨f, r, fmem, lt, hi, .inl (by rw [← same])⟩
        · exact .inl old

theorem splitAt_positive {sp : AddressSpace} (page : Nat)
    (pos : ∀ e ∈ sp.regions.toList, 0 < e.2.pageCount) :
    ∀ e ∈ (sp.splitAt page).regions.toList, 0 < e.2.pageCount := by
  intro e member
  rcases splitAt_mem member with old | ⟨f, r, _, lt, hi, piece | piece⟩
  · exact pos e old
  · rw [piece]
    show 0 < page - f
    omega
  · rw [piece]
    show 0 < r.pageCount - (page - f)
    omega

theorem splitAt_unshared {sp : AddressSpace} (page : Nat) (h : RegionsUnshared sp) :
    RegionsUnshared (sp.splitAt page) := by
  intro e member
  rcases splitAt_mem member with old | ⟨f, r, fmem, _, _, piece | piece⟩
  · exact h e old
  · rw [piece]
    exact NotShared.advance (h _ fmem) _
  · rw [piece]
    exact NotShared.advance (h _ fmem) _

theorem SpaceSealed.splitAt {P : List BackingStore.PageId} {N : Nat} {sp : AddressSpace}
    (h : SpaceSealed P N sp) (page : Nat) : SpaceSealed P N (sp.splitAt page) := by
  obtain ⟨ord, _, same⟩ := ProvableZdr.Llama2c.Basic.Space.Regions.splitAt sp page h.ordered
  exact {
    covered := fun q d bp hd hb mem m hm => by
      rw [splitAt_pages] at hd
      rw [same] at hm
      exact h.covered q d bp hd hb mem m hm
    stored := fun q d bp hd hb => by
      rw [splitAt_pages] at hd
      exact h.stored q d bp hd hb
    positive := splitAt_positive page h.positive
    ordered := ord
    unshared := splitAt_unshared page h.unshared }

theorem SpaceSealed.splitRange {P : List BackingStore.PageId} {N : Nat} {sp : AddressSpace}
    (h : SpaceSealed P N sp) (start count : Nat) : SpaceSealed P N (sp.splitRange start count) := by
  unfold AddressSpace.splitRange
  split
  · exact h
  · exact (h.splitAt start).splitAt (start + count)

/-! ## Mapping a region -/

/-- A region whose kind maps no file shared, and whose pages name no file page and lie below
the cursor. -/
theorem SpaceSealed.mapRegion {P : List BackingStore.PageId} {N : Nat} {sp : AddressSpace}
    (h : SpaceSealed P N sp) (start : Nat) (R : AddressSpace.Region)
    (pageAt : Nat → AddressSpace.Page) (kind : NotShared R.kind)
    (fresh : ∀ o bp, o < R.pageCount → (pageAt o).backing = some bp → bp ∉ P ∧ bp < N) :
    SpaceSealed P N (sp.mapRegion start R pageAt) where
  covered q d bp hd hb mem m hm := by
    rw [mapRegion_page] at hd
    rw [← get?_mappings, mapRegion_mapping _ _ _ _ _ h.positive h.ordered, get?_mappings] at hm
    by_cases hq : start ≤ q ∧ q < start + R.pageCount
    · simp only [hq, ↓reduceIte, and_self] at hd
      cases hd
      exact absurd mem (fresh (q - start) bp (by omega) hb).1
    · simp only [hq, ↓reduceIte] at hd hm
      exact h.covered q d bp hd hb mem m hm
  stored q d bp hd hb := by
    rw [mapRegion_page] at hd
    by_cases hq : start ≤ q ∧ q < start + R.pageCount
    · simp only [hq, ↓reduceIte, and_self] at hd
      cases hd
      exact (fresh (q - start) bp (by omega) hb).2
    · simp only [hq, ↓reduceIte] at hd
      exact h.stored q d bp hd hb
  positive := mapRegion_regions_positive sp start R pageAt h.positive h.ordered
  ordered := mapRegion_regions_ordered sp start R pageAt h.positive h.ordered
  unshared := RegionsUnshared.mapRegion h.unshared h.positive h.ordered start R pageAt kind

/-! ## Kernel steps -/

theorem space?_modifySpace_eq (k : KernelData) (id j : AddressSpaceId)
    (f : AddressSpace → AddressSpace) :
    (k.modifySpace id f).space? j = if id = j then (k.space? j).map f else k.space? j := by
  by_cases h : id = j
  · subst h
    simp [KernelData.space?, KernelData.modifySpace, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_modify_self]
  · simp [KernelData.space?, KernelData.modifySpace, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_modify, h]

theorem space?_modifySpace_some {k : KernelData} {id j : AddressSpaceId}
    {f : AddressSpace → AddressSpace} {sp' : AddressSpace}
    (found : (k.modifySpace id f).space? j = some sp') :
    ∃ sp, k.space? j = some sp ∧ (sp' = f sp ∨ sp' = sp) := by
  rw [space?_modifySpace_eq] at found
  by_cases hj : id = j
  · subst hj
    simp only [ite_true] at found
    cases hsp : k.space? id with
    | none => rw [hsp] at found; cases found
    | some sp =>
      rw [hsp] at found
      simp only [Option.map_some, Option.some.injEq] at found
      exact ⟨sp, rfl, .inl found.symm⟩
  · simp only [hj, ite_false] at found
    exact ⟨sp', found, .inr rfl⟩

/-- A step that keeps the files, does not lower the cursor, keeps the open files and the VMs,
and changes each space to one that keeps its seal. -/
theorem SealKept.ofSpaces {k u : KernelData} (fs : u.fileSystem = k.fileSystem)
    (next : k.backing.nextPage ≤ u.backing.nextPage)
    (openFiles : u.openFiles = k.openFiles) (kvm : u.drivers.kvm = k.drivers.kvm)
    (spaces : (∀ p ∈ k.fileSystem.pages, p < k.backing.nextPage) →
      ∀ j sp', u.space? j = some sp' → ∃ sp, k.space? j = some sp ∧
        (SpaceSealed k.fileSystem.pages k.backing.nextPage sp →
          SpaceSealed k.fileSystem.pages u.backing.nextPage sp')) : SealKept k u := by
  rintro ⟨sealed, free, dev⟩
  refine ⟨FilePagesSealed.of_spaceSealed ?_ ?_, noKvm_same openFiles kvm free,
    NoKvmDevice.of_sameMetadata (by rw [fs]) dev⟩
  · intro p hp
    rw [fs] at hp
    exact Nat.lt_of_lt_of_le (sealed.allocated p hp) next
  · intro j sp' found'
    obtain ⟨sp, found, step⟩ := spaces sealed.allocated j sp' found'
    rw [fs]
    exact step (SpaceSealed.of_sealed sealed found)

theorem SealKept.modifySpace (k : KernelData) (id : AddressSpaceId)
    (f : AddressSpace → AddressSpace)
    (step : ∀ sp, SpaceSealed k.fileSystem.pages k.backing.nextPage sp →
      SpaceSealed k.fileSystem.pages k.backing.nextPage (f sp)) :
    SealKept k (k.modifySpace id f) := by
  refine SealKept.ofSpaces rfl (Nat.le_refl _) rfl rfl fun _ j sp' found' => ?_
  obtain ⟨sp, found, same | same⟩ := space?_modifySpace_some found'
  · subst same
    exact ⟨sp, found, step sp⟩
  · subst same
    exact ⟨sp', found, fun h => h⟩

theorem SealKept.splitRange (k : KernelData) (id : AddressSpaceId) (start count : Nat) :
    SealKept k (k.modifySpace id (·.splitRange start count)) :=
  SealKept.modifySpace k id _ fun _ h => h.splitRange start count

theorem SealKept.unmapPages (k : KernelData) (id : AddressSpaceId) (start count : Nat) :
    SealKept k (k.unmapPages id start count) :=
  SealKept.modifySpace k id _ fun _ h => h.unmapPages start count

theorem mapFreshPages_eq (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (perm : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (growsDown : Bool) :
    k.mapFreshPages id start count perm kind growsDown =
      ({ k with backing := grownBacking k count } : KernelData).modifySpace id
        (·.mapPages start k.backing.nextPage count perm kind growsDown) := rfl

/-- Fresh zeroed pages above the old cursor, in a region that maps no file shared. -/
theorem SealKept.mapFreshPages (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (perm : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (growsDown : Bool)
    (nk : NotShared kind) : SealKept k (k.mapFreshPages id start count perm kind growsDown) := by
  rw [mapFreshPages_eq]
  refine SealKept.ofSpaces rfl (Nat.le_add_right _ count) rfl rfl fun alloc j sp' found' => ?_
  obtain ⟨sp, found, same | same⟩ := space?_modifySpace_some found'
  · subst same
    refine ⟨sp, found, fun h => ?_⟩
    refine (h.mono (fun _ m => m) (Nat.le_add_right _ count)).mapRegion start _ _ nk ?_
    intro o bp lt hb
    simp only [Option.some.injEq] at hb
    subst hb
    exact ⟨fun mem => absurd (alloc _ mem) (Nat.not_lt.mpr (Nat.le_add_right _ _)),
      Nat.add_lt_add_left lt _⟩
  · subst same
    exact ⟨sp', found, fun h => h.mono (fun _ m => m) (Nat.le_add_right _ count)⟩

end ProvableZdr.Gate.Proof.Quiet.Handlers
