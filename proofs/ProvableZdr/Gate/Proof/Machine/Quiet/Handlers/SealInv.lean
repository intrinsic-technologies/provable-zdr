import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.Sealed
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.Walk
import ProvableZdr.Gate.Proof.Machine.Quiet.SealedRows

/-! # The seal invariant of the rows that change files

`SealInv k`: the file pages are sealed (`FilePagesSealed`), there is no KVM object (`VM.NoKvm`)
and no inode is the KVM device (`NoKvmDevice`). `SealKept k u` says a step keeps it; it is a
preorder, so a handler's frame follows from a walk (`Walk.Act SealKept`).

The file-content leaves are here. A `Fresh` step keeps the spaces and gives the files only old
pages or pages it allocated: an old stored backing lies below the old cursor, so it names a file
page only if it named one before. `KernelData.syncFile` then fills holes (a `Fresh` step) and points
the pages of private file mappings at the file's pages, in the only region that covers them. -/

set_option linter.unusedSectionVars false

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- The seal, no KVM object and no KVM device inode. -/
structure SealInv (k : KernelData) : Prop where
  sealed : FilePagesSealed k
  noKvm : VM.NoKvm k
  device : NoKvmDevice k

/-- A step keeps `SealInv`. -/
def SealKept (k u : KernelData) : Prop := SealInv k → SealInv u

instance : Pre SealKept where
  refl _ := id
  trans ab bc := bc ∘ ab

theorem SealKept.trans' {a b c : KernelData} (ab : SealKept a b) (bc : SealKept b c) : SealKept a c :=
  bc ∘ ab

/-! ## File pages -/

theorem mem_pages_of_get {fs : FileSystem} {file : FileId} {c : FileContents}
    (found : fs.contents.get? file = some c) {p : BackingStore.PageId} (hp : p ∈ c.pages) :
    p ∈ fs.pages := by
  unfold FileSystem.pages
  refine List.mem_flatMap.mpr ⟨(file, c), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr ?_, hp⟩
  rw [← Std.TreeMap.get?_eq_getElem?]; exact found

theorem pages_insert {fs : FileSystem} {file : FileId} {c : FileContents} {p : BackingStore.PageId}
    (hp : p ∈ FileSystem.pages { fs with contents := fs.contents.insert file c }) :
    p ∈ fs.pages ∨ p ∈ c.pages := by
  unfold FileSystem.pages at hp
  obtain ⟨⟨key, v⟩, mem, hv⟩ := List.mem_flatMap.mp hp
  rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some, Std.TreeMap.getElem?_insert] at mem
  split at mem
  · cases mem; exact .inr hv
  · exact .inl (List.mem_flatMap.mpr
      ⟨(key, v), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr mem, hv⟩)

theorem pages_setContents {fs : FileSystem} {file : FileId} {c : FileContents}
    {p : BackingStore.PageId} (hp : p ∈ (fs.setContents file c).pages) :
    p ∈ fs.pages ∨ p ∈ c.pages := pages_insert hp

theorem mem_known_pages {size : Nat} {pages : Std.TreeMap Nat BackingStore.PageId}
    {p : BackingStore.PageId} :
    p ∈ (FileContents.known size pages).pages ↔ ∃ i, pages.get? i = some p := by
  simp only [FileContents.pages, List.mem_map]
  constructor
  · rintro ⟨⟨i, v⟩, mem, rfl⟩
    exact ⟨i, by rw [Std.TreeMap.get?_eq_getElem?]; exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem⟩
  · rintro ⟨i, h⟩
    refine ⟨(i, p), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr ?_, rfl⟩
    rw [← Std.TreeMap.get?_eq_getElem?]; exact h

theorem get?_insert_cases {pages : Std.TreeMap Nat BackingStore.PageId} {index i : Nat}
    {page p : BackingStore.PageId} (h : (pages.insert index page).get? i = some p) :
    (index = i ∧ p = page) ∨ pages.get? i = some p := by
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at h
  split at h
  · rename_i same
    cases h
    exact .inl ⟨Nat.compare_eq_eq.mp same, rfl⟩
  · rw [Std.TreeMap.get?_eq_getElem?]; exact .inr h

/-! ## Fresh steps -/

/-- A step that keeps the spaces, the open files, the VMs and the inode metadata, only advances the
allocation cursor, and gives the files only old pages or pages it allocated. -/
structure Fresh (k u : KernelData) : Prop where
  spaces : u.spaces = k.spaces
  openFiles : u.openFiles = k.openFiles
  kvm : u.drivers.kvm = k.drivers.kvm
  metadata : u.fileSystem.metadata = k.fileSystem.metadata
  grows : k.backing.nextPage ≤ u.backing.nextPage
  pages : ∀ p ∈ u.fileSystem.pages,
    p ∈ k.fileSystem.pages ∨ (k.backing.nextPage ≤ p ∧ p < u.backing.nextPage)

theorem Fresh.refl (k : KernelData) : Fresh k k :=
  ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ hp => .inl hp⟩

theorem Fresh.trans {a b c : KernelData} (ab : Fresh a b) (bc : Fresh b c) : Fresh a c where
  spaces := bc.spaces.trans ab.spaces
  openFiles := bc.openFiles.trans ab.openFiles
  kvm := bc.kvm.trans ab.kvm
  metadata := bc.metadata.trans ab.metadata
  grows := Nat.le_trans ab.grows bc.grows
  pages p hp := by
    rcases bc.pages p hp with old | ⟨lo, hi⟩
    · rcases ab.pages p old with o | ⟨lo', hi'⟩
      · exact .inl o
      · exact .inr ⟨lo', Nat.lt_of_lt_of_le hi' bc.grows⟩
    · exact .inr ⟨Nat.le_trans ab.grows lo, hi⟩

theorem Fresh.foldl {β : Type} (f : KernelData → β → KernelData) (step : ∀ t x, Fresh t (f t x)) :
    ∀ (l : List β) (s : KernelData), Fresh s (l.foldl f s)
  | [], s => Fresh.refl s
  | x :: l, s => (step s x).trans (Fresh.foldl f step l (f s x))

theorem Fresh.space? {k u : KernelData} (f : Fresh k u) (id : AddressSpaceId) :
    u.space? id = k.space? id := by
  simp only [KernelData.space?, f.spaces]

theorem Fresh.seal {k u : KernelData} (f : Fresh k u) : SealKept k u := by
  rintro ⟨sealed, nk, dev⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    rcases f.pages p hp with old | ⟨_, hi⟩
    · exact Nat.lt_of_lt_of_le (sealed.allocated p old) f.grows
    · exact hi
  · intro id sp found q d bp stored back mem
    rw [f.space?] at found
    have below := sealed.stored id sp found q d bp stored back
    rcases f.pages bp mem with old | ⟨lo, _⟩
    · exact sealed.covered id sp found q d bp stored back old
    · exact absurd lo (Nat.not_le.mpr below)
  · intro id sp found q d bp stored back
    rw [f.space?] at found
    exact Nat.lt_of_lt_of_le (sealed.stored id sp found q d bp stored back) f.grows
  · intro id sp found; rw [f.space?] at found; exact sealed.disjoint id sp found
  · intro id sp found; rw [f.space?] at found; exact sealed.unshared id sp found
  · intro id file found; rw [f.openFiles] at found; exact nk.files id file found
  · rw [f.kvm]; exact nk.vms
  · exact NoKvmDevice.of_sameMetadata f.metadata dev

/-- New contents for one file whose pages are old or fresh. -/
theorem Fresh.of_insert {k u : KernelData} {file : FileId} {c : FileContents}
    (spaces : u.spaces = k.spaces) (openFiles : u.openFiles = k.openFiles) (kvm : u.drivers.kvm = k.drivers.kvm)
    (metadata : u.fileSystem.metadata = k.fileSystem.metadata)
    (grows : k.backing.nextPage ≤ u.backing.nextPage)
    (contents : u.fileSystem.contents = k.fileSystem.contents.insert file c)
    (cpages : ∀ p ∈ c.pages, p ∈ k.fileSystem.pages ∨ (k.backing.nextPage ≤ p ∧ p < u.backing.nextPage)) :
    Fresh k u where
  spaces := spaces
  openFiles := openFiles
  kvm := kvm
  metadata := metadata
  grows := grows
  pages p hp := by
    have hp' : p ∈ FileSystem.pages { k.fileSystem with contents := k.fileSystem.contents.insert file c } := by
      unfold FileSystem.pages at hp ⊢; rw [contents] at hp; exact hp
    rcases pages_insert hp' with old | new
    · exact .inl old
    · exact cpages p new

/-- One hole filled: a fresh zeroed page at the cursor. -/
theorem fresh_hole (t : KernelData) (file : FileId) (size : Nat)
    (pages : Std.TreeMap Nat BackingStore.PageId)
    (found : t.fileSystem.contents.get? file = some (.known size pages)) (index : Nat) :
    Fresh t { (t.allocate 1).2 with
      backing := (t.allocate 1).2.backing.clearPages (t.allocate 1).1 1
      fileSystem := { (t.allocate 1).2.fileSystem with
        contents := (t.allocate 1).2.fileSystem.contents.insert file
          (.known size (pages.insert index (t.allocate 1).1)) } } := by
  refine Fresh.of_insert rfl rfl rfl rfl (Nat.le_succ _) rfl ?_
  intro p hp
  obtain ⟨i, hi⟩ := mem_known_pages.mp hp
  rcases get?_insert_cases hi with ⟨_, rfl⟩ | old
  · exact .inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  · exact .inl (mem_pages_of_get found (mem_known_pages.mpr ⟨i, old⟩))

theorem fresh_fillHoles (s : KernelData) (file : FileId) (indices : List Nat) :
    Fresh s (s.fillHoles file indices) := by
  unfold KernelData.fillHoles
  refine Fresh.foldl _ (fun t index => ?_) indices s
  dsimp only
  split
  · rename_i size pages found
    split
    · exact Fresh.refl _
    · exact fresh_hole t file size pages found index
  · exact Fresh.refl _

/-! ## `syncFile` -/

theorem space?_mapSpaces (s : KernelData) (f : AddressSpaceId → AddressSpace → AddressSpace)
    (id : AddressSpaceId) :
    ({ s with spaces := s.spaces.map f } : KernelData).space? id = (s.space? id).map (f id) := by
  simp only [KernelData.space?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]

/-- What a page map does to one stored page under the seal: it keeps the page, drops its backing,
or makes it show a file page through the private-file region the lookup selects. -/
def PageSynced (s : KernelData) (sp : AddressSpace) (q : Nat) (d d' : AddressSpace.Page) : Prop :=
  d' = d ∨ d'.backing = none ∨
    (d'.fileState = .file ∧
      (∃ start region, sp.region? q = some (start, region) ∧ ∃ file, region.kind = .privateFile file) ∧
      ∀ bp, d'.backing = some bp → bp ∈ s.fileSystem.pages)

theorem seal_mapPages {s : KernelData} (inv : SealInv s)
    (g : AddressSpace → Nat → AddressSpace.Page → AddressSpace.Page)
    (good : SealInv s → ∀ id sp, s.space? id = some sp → ∀ q d, sp.pages.get? q = some d →
      PageSynced s sp q d (g sp q d)) :
    SealInv { s with spaces := s.spaces.map fun _ space => { space with pages := space.pages.map (g space) } } := by
  have good := good inv
  obtain ⟨sealed, nk, dev⟩ := inv
  have found : ∀ id sp', ({ s with spaces := s.spaces.map fun _ space =>
      { space with pages := space.pages.map (g space) } } : KernelData).space? id = some sp' →
      ∃ sp, s.space? id = some sp ∧ sp' = { sp with pages := sp.pages.map (g sp) } := by
    intro id sp' h
    rw [space?_mapSpaces] at h
    cases hs : s.space? id with
    | none => rw [hs] at h; cases h
    | some sp => rw [hs] at h; cases h; exact ⟨sp, rfl, rfl⟩
  have stored : ∀ (sp : AddressSpace) q d',
      ({ sp with pages := sp.pages.map (g sp) } : AddressSpace).pages.get? q = some d' →
      ∃ d, sp.pages.get? q = some d ∧ d' = g sp q d := by
    intro sp q d' h
    simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at h ⊢
    cases hq : sp.pages[q]? with
    | none => rw [hq] at h; cases h
    | some d => rw [hq] at h; cases h; exact ⟨d, rfl, rfl⟩
  refine ⟨⟨sealed.allocated, ?_, ?_, ?_, ?_⟩, ⟨nk.files, nk.vms⟩, dev⟩
  · intro id sp' hsp q d' bp hq back mem start region member lo hi
    obtain ⟨sp, hs, rfl⟩ := found id sp' hsp
    obtain ⟨d, hd, rfl⟩ := stored sp q d' hq
    rcases good id sp hs q d hd with same | none_ | ⟨st, ⟨s0, r0, sel, pf⟩, _⟩
    · rw [same] at back ⊢
      exact sealed.covered id sp hs q d bp hd back mem start region member lo hi
    · rw [none_] at back; cases back
    · obtain ⟨_, ord⟩ := sealed.disjoint id sp hs
      have unique := LinuxUserProofs.Memory.Regions.region?_of_mem sp ord (start, region)
        member q ⟨lo, hi⟩
      rw [sel] at unique
      simp only [Option.some.injEq, Prod.mk.injEq] at unique
      obtain ⟨rfl, rfl⟩ := unique
      exact ⟨pf, st⟩
  · intro id sp' hsp q d' bp hq back
    obtain ⟨sp, hs, rfl⟩ := found id sp' hsp
    obtain ⟨d, hd, rfl⟩ := stored sp q d' hq
    rcases good id sp hs q d hd with same | none_ | ⟨_, _, inFs⟩
    · rw [same] at back
      exact sealed.stored id sp hs q d bp hd back
    · rw [none_] at back; cases back
    · exact sealed.allocated bp (inFs bp back)
  · intro id sp' hsp
    obtain ⟨sp, hs, rfl⟩ := found id sp' hsp
    exact sealed.disjoint id sp hs
  · intro id sp' hsp
    obtain ⟨sp, hs, rfl⟩ := found id sp' hsp
    exact sealed.unshared id sp hs

/-- **`KernelData.syncFile`.** Filling holes allocates fresh pages; the page map points pages of
private mappings of the file at its pages (or drops them past the end), and no region maps a file
shared. -/
theorem seal_syncFile (s : KernelData) (file : FileId) : SealKept s (s.syncFile file) := by
  intro inv
  unfold KernelData.syncFile
  dsimp only
  split
  · exact inv
  · split
    · rename_i size pages found
      refine seal_mapPages ((fresh_fillHoles s file _).seal inv) _ ?_
      intro inv' id sp hs q d hd
      cases hm : sp.mapping? q with
      | none => left; rfl
      | some m =>
        have hm' := hm
        unfold AddressSpace.mapping? at hm'
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hm'
        obtain ⟨data, _, ⟨start, region⟩, sel, rfl⟩ := hm'
        obtain ⟨member, _, _⟩ := LinuxUserProofs.Memory.Regions.region?_eq_some sp q _ sel
        simp only [Option.map_some, AddressSpace.Region.mapping]
        cases hk : region.kind with
        | privateFile page =>
          simp only [AddressSpace.BackingKind.advance]
          split
          · left; rfl
          · split
            · right; left; rfl
            · split
              · left; rfl
              · right; right
                refine ⟨rfl, ⟨start, region, sel, page, hk⟩, ?_⟩
                intro bp hbp
                exact mem_pages_of_get found (mem_known_pages.mpr ⟨_, hbp⟩)
        | sharedFile page w => exact absurd hk (inv'.sealed.unshared id sp hs _ member page w)
        | _ => simp only [AddressSpace.BackingKind.advance]; left; rfl
    · exact (fresh_fillHoles s file _).seal inv

/-! ## `writeFile` -/

theorem foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β) (step : ∀ b x, P b → P (f b x)) :
    ∀ (l : List α) (b : β), P b → P (l.foldl f b)
  | [], _, h => h
  | x :: l, b, h => foldl_inv P f step l (f b x) (step b x h)

/-- The backing and page map `writeFile` builds: the cursor only grows, and every page is an old
page of the file or one it allocated. -/
def WriteAcc (k : KernelData) (old : Std.TreeMap Nat BackingStore.PageId)
    (acc : BackingStore × Std.TreeMap Nat BackingStore.PageId) : Prop :=
  k.backing.nextPage ≤ acc.1.nextPage ∧ ∀ i v, acc.2.get? i = some v →
    (∃ j, old.get? j = some v) ∨ (k.backing.nextPage ≤ v ∧ v < acc.1.nextPage)

/-- **`KernelData.writeFile`.** Known contents get old pages or fresh ones, then `syncFile`. -/
theorem seal_writeFile (k : KernelData) (file : FileId) (position : Nat) (bytes : List UInt8) :
    SealKept k (k.writeFile file position bytes) := by
  unfold KernelData.writeFile
  split
  · exact id
  · split
    · rename_i size pages found
      split
      rename_i backing pages' heq
      have acc : WriteAcc k pages (backing, pages') := by
        rw [← heq]
        refine foldl_inv _ _ ?_ _ _ ⟨Nat.le_refl _, fun i v h => .inl ⟨i, h⟩⟩
        rintro ⟨b, ps⟩ ⟨byte, off⟩ ⟨grows, vals⟩
        dsimp only
        split
        · exact ⟨grows, vals⟩
        · refine ⟨Nat.le_succ_of_le grows, fun i v h => ?_⟩
          rcases get?_insert_cases h with ⟨_, rfl⟩ | old
          · exact .inr ⟨grows, Nat.lt_succ_self _⟩
          · rcases vals i v old with o | ⟨lo, hi⟩
            · exact .inl o
            · exact .inr ⟨lo, Nat.lt_succ_of_lt hi⟩
      intro inv
      apply seal_syncFile
      refine Fresh.seal ?_ inv
      refine Fresh.of_insert (file := file) rfl rfl rfl rfl acc.1 rfl ?_
      intro p hp
      obtain ⟨i, hi⟩ := mem_known_pages.mp hp
      rcases acc.2 i p hi with ⟨j, hj⟩ | fresh
      · exact .inl (mem_pages_of_get found (mem_known_pages.mpr ⟨j, hj⟩))
      · exact .inr fresh
    · refine Fresh.seal ?_
      refine Fresh.of_insert (file := file) rfl rfl rfl rfl (Nat.le_refl _) rfl ?_
      intro p hp
      simp [FileContents.pages] at hp
    · exact id

end ProvableZdr.Gate.Proof.Quiet.Handlers
