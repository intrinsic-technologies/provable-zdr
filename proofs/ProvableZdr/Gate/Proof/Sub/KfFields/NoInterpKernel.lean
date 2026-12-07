import LinuxUserProofs.Step.Execution
import LinuxUser.Memory.StackGrowth
import LinuxUser.Memory.FileMapping
import LinuxUser.Memory.UserCopy

/-! # No address space maps an ELF interpreter, under the kernel's space edits

`Clean sp`: the address space `sp` records no ELF interpreter (`AddressSpace.interpreter`). Only
the loader's image sets that field (`Loader.Layout.image`); every other edit of an address space
is a `{ space with … }` update of its regions, pages or program break, or a fold of such updates
(`AddressSpace.duplicate`), and keeps it.

`NoInterp k`: every address space of `k` is `Clean`. The kernel-level edits keep it, as they keep
`SpaceValid.SpacesValid` (`SpaceValidKernel.lean`, whose case split this family follows). -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.Interp
open LinuxUser

/-- The address space records no ELF interpreter. -/
def Clean (sp : AddressSpace) : Prop :=
  sp.interpreter = none

/-! ### The address-space edits keep the interpreter -/

theorem splitAt_interpreter (sp : AddressSpace) (cut : Nat) :
    (sp.splitAt cut).interpreter = sp.interpreter := by
  unfold AddressSpace.splitAt
  split
  · rfl
  · split <;> rfl

theorem splitRange_interpreter (sp : AddressSpace) (start count : Nat) :
    (sp.splitRange start count).interpreter = sp.interpreter := by
  unfold AddressSpace.splitRange
  split
  · rfl
  · rw [splitAt_interpreter, splitAt_interpreter]

theorem unmapPages_interpreter (sp : AddressSpace) (start count : Nat) :
    (sp.unmapPages start count).interpreter = sp.interpreter := by
  unfold AddressSpace.unmapPages
  split <;> rfl

theorem mapRegion_interpreter (sp : AddressSpace) (start : Nat) (region : AddressSpace.Region)
    (pageAt : Nat → AddressSpace.Page) :
    (sp.mapRegion start region pageAt).interpreter = sp.interpreter := by
  unfold AddressSpace.mapRegion
  split
  · rfl
  · exact unmapPages_interpreter sp start region.pageCount

theorem modifyRegions_interpreter (sp : AddressSpace) (start count : Nat)
    (change : AddressSpace.Region → AddressSpace.Region) :
    (sp.modifyRegions start count change).interpreter = sp.interpreter := by
  unfold AddressSpace.modifyRegions
  dsimp only
  split
  · rfl
  · simp only [apply_ite AddressSpace.interpreter, splitAt_interpreter, ite_self]

private theorem id_pure {α : Type} (a : α) : (pure a : Id α) = a := rfl

theorem duplicate_interpreter (sp : AddressSpace) (backing : BackingStore) :
    (sp.duplicate backing).1.interpreter = sp.interpreter := by
  unfold AddressSpace.duplicate
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  apply List.foldlRecOn (motive := fun acc : AddressSpace × BackingStore =>
    acc.1.interpreter = sp.interpreter)
  · rfl
  · intro acc keeps entry _
    dsimp only [Id.run]
    repeat' split
    all_goals try simp only [id_pure]
    all_goals exact keeps

namespace Clean

theorem splitRange {sp : AddressSpace} (h : Clean sp) (start count : Nat) :
    Clean (sp.splitRange start count) :=
  (splitRange_interpreter sp start count).trans h

theorem unmapPages {sp : AddressSpace} (h : Clean sp) (start count : Nat) :
    Clean (sp.unmapPages start count) :=
  (unmapPages_interpreter sp start count).trans h

theorem mapRegion {sp : AddressSpace} (h : Clean sp) (start : Nat) (region : AddressSpace.Region)
    (pageAt : Nat → AddressSpace.Page) : Clean (sp.mapRegion start region pageAt) :=
  (mapRegion_interpreter sp start region pageAt).trans h

theorem mapPages {sp : AddressSpace} (h : Clean sp) (start backing count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (growsDown : Bool) :
    Clean (sp.mapPages start backing count permissions kind growsDown) :=
  h.mapRegion _ _ _

theorem setPage {sp : AddressSpace} (h : Clean sp) (page : Nat) (data : AddressSpace.Page) :
    Clean (sp.setPage page data) :=
  h

theorem modifyRegions {sp : AddressSpace} (h : Clean sp) (start count : Nat)
    (change : AddressSpace.Region → AddressSpace.Region) :
    Clean (sp.modifyRegions start count change) :=
  (modifyRegions_interpreter sp start count change).trans h

theorem protectPages {sp : AddressSpace} (h : Clean sp) (start count : Nat)
    (permissions : AddressSpace.Permissions) : Clean (sp.protectPages start count permissions) :=
  h.modifyRegions start count _

theorem lockPages {sp : AddressSpace} (h : Clean sp) (start count : Nat) (locked : Bool) :
    Clean (sp.lockPages start count locked) :=
  h.modifyRegions start count _

/-- The child of a fork keeps the parent's interpreter. -/
theorem duplicate {sp : AddressSpace} (h : Clean sp) (backing : BackingStore) :
    Clean (sp.duplicate backing).1 :=
  (duplicate_interpreter sp backing).trans h

/-- The merge step of a stack growth (`SpaceValid.Good.growMerge`) edits regions only. -/
theorem growMerge {sp : AddressSpace} (h : Clean sp) (start count : Nat) :
    Clean (match sp.regions.get? start, sp.regions.get? (start + count) with
      | some added, some previous =>
        let added := { added with wipeOnFork := previous.wipeOnFork }
        if !added.mayMerge previous then sp else
        let extended := { added with pageCount := count + previous.pageCount }
        { sp with regions := (sp.regions.erase (start + count)).insert start extended }
      | _, _ => sp) := by
  split
  · dsimp only
    split
    · exact h
    · exact h
  · exact h

theorem mapPageData {sp : AddressSpace} (h : Clean sp)
    (g : Nat → AddressSpace.Page → AddressSpace.Page) :
    Clean ({sp with pages := sp.pages.map g} : AddressSpace) :=
  h

end Clean

/-! ### Every address space of the kernel -/

/-- No address space of the kernel records an ELF interpreter. -/
def NoInterp (k : KernelData) : Prop :=
  ∀ id sp, k.space? id = some sp → Clean sp

namespace NoInterp

theorem of_spaces {k u : KernelData} (same : u.spaces = k.spaces) (h : NoInterp k) : NoInterp u := by
  intro id sp found
  exact h id sp (by simpa only [KernelData.space?, same] using found)

theorem space?_modifySpace (k : KernelData) (id j : AddressSpaceId) (f : AddressSpace → AddressSpace) :
    (k.modifySpace id f).space? j = if id = j then (k.space? j).map f else k.space? j := by
  change (k.spaces.modify id f)[j]? = if id = j then Option.map f k.spaces[j]? else k.spaces[j]?
  rw [Std.TreeMap.getElem?_modify]
  by_cases same : id = j
  · subst j
    simp
  · simp [same]

/-- An edit of one address space that keeps it clean. -/
theorem modifySpace {k : KernelData} (h : NoInterp k) (id : AddressSpaceId)
    (f : AddressSpace → AddressSpace)
    (keeps : ∀ sp, k.space? id = some sp → Clean sp → Clean (f sp)) :
    NoInterp (k.modifySpace id f) := by
  intro j sp found
  rw [space?_modifySpace] at found
  split at found
  · subst j
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
    exact keeps old was (h id old was)
  · exact h j sp found

theorem insert {k : KernelData} (h : NoInterp k) (id : AddressSpaceId) {sp : AddressSpace}
    (clean : Clean sp) : NoInterp {k with spaces := k.spaces.insert id sp} := by
  intro j found row
  change (k.spaces.insert id sp)[j]? = some found at row
  rw [Std.TreeMap.getElem?_insert] at row
  split at row
  · cases row
    exact clean
  · exact h j found row

/-- A change applied to every address space that keeps each one clean. -/
theorem mapSpaces {k : KernelData} (h : NoInterp k) (f : AddressSpaceId → AddressSpace → AddressSpace)
    (keeps : ∀ id sp, Clean sp → Clean (f id sp)) :
    NoInterp {k with spaces := k.spaces.map f} := by
  intro j found row
  change (k.spaces.map f)[j]? = some found at row
  rw [Std.TreeMap.getElem?_map] at row
  obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp row
  exact keeps _ _ (h j old was)

theorem unmapPages {k : KernelData} (h : NoInterp k) (id : AddressSpaceId) (start count : Nat) :
    NoInterp (k.unmapPages id start count) :=
  h.modifySpace id _ (fun _ _ clean => clean.unmapPages start count)

theorem mapFreshPages {k : KernelData} (h : NoInterp k) (id : AddressSpaceId) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (growsDown : Bool) :
    NoInterp (k.mapFreshPages id start count permissions kind growsDown) := by
  unfold KernelData.mapFreshPages KernelData.allocateZeroed KernelData.allocate
  exact NoInterp.modifySpace (k := {k with backing := _}) h id _
    (fun _ _ clean => clean.mapPages ..)

/-- A stack growth maps fresh pages and may join them to the stack region above. -/
theorem grow {k : KernelData} (h : NoInterp k) (id : AddressSpaceId) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    NoInterp (StackGrowth.grow k id start count permissions kind) := by
  unfold StackGrowth.grow
  split
  · exact h
  · apply NoInterp.modifySpace (h.mapFreshPages id start count permissions kind true) id
    intro sp _ clean
    exact clean.growMerge start count

/-- A page copy edits one page of one space. -/
theorem copyFilePage {k u : KernelData} (h : NoInterp k) {id : AddressSpaceId} {page : Nat}
    (copied : k.copyFilePage id page = some u) : NoInterp u := by
  unfold KernelData.copyFilePage at copied
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copied
  obtain ⟨sp, found, ⟨copy, backing⟩, made, rfl⟩ := copied
  exact NoInterp.modifySpace (k := {k with backing := _}) h id _ (fun _ _ clean => clean.setPage _ _)

theorem fillHoles_spaces (s : KernelData) (file : FileId) (indices : List Nat) :
    (s.fillHoles file indices).spaces = s.spaces := by
  unfold KernelData.fillHoles
  induction indices generalizing s with
  | nil => rfl
  | cons i rest ih =>
    rw [List.foldl_cons, ih]
    dsimp only
    split
    · split
      · rfl
      · rfl
    · rfl

/-- A file synchronization rewrites page data in every space and changes nothing else. -/
theorem syncFile {k : KernelData} (h : NoInterp k) (file : FileId) :
    NoInterp (k.syncFile file) := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact h
  · have filled (indices : List Nat) : NoInterp (k.fillHoles file indices) :=
      h.of_spaces (fillHoles_spaces k file indices)
    split
    · apply (filled _).mapSpaces
      intro _ sp clean
      exact clean.mapPageData _
    · exact filled _

end NoInterp

/-! ### `Extra.NoInterpreter` -/

/-- `NoInterp` is `KernelData.interpreterMapped` false for every file (`Extra.NoInterpreter`). -/
theorem interpreterMapped_false {k : KernelData} (h : NoInterp k) (file : FileId) :
    k.interpreterMapped file = false := by
  unfold KernelData.interpreterMapped
  rw [List.any_eq_false]
  rintro ⟨id, sp⟩ mem
  have found : k.spaces[id]? = some sp := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  have clean : sp.interpreter = none := h id sp found
  simp [clean]

theorem of_interpreterMapped {k : KernelData} (h : ∀ file, k.interpreterMapped file = false) :
    NoInterp k := by
  intro id sp found
  change k.spaces[id]? = some sp at found
  cases hi : sp.interpreter with
  | none => exact hi
  | some file =>
    have none := h file
    unfold KernelData.interpreterMapped at none
    rw [List.any_eq_false] at none
    have := none (id, sp) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
    simp [hi] at this

end ProvableZdr.Gate.Proof.Sub.KfFields.Interp
