import ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValidOps
import LinuxUserProofs.Step.Execution
import LinuxUser.Memory.StackGrowth
import LinuxUser.Memory.FileMapping
import LinuxUser.Memory.UserCopy

/-! # Valid address spaces under the kernel's space edits

`SpacesValid k`: every address space of `k` is `Good` (equivalently valid, `valid_iff`). The
kernel-level edits keep it: one-space edits (`modifySpace`), inserting a valid space, erasing,
whole-table page maps that keep the file shown outside private file regions (`syncFile`), fresh
mappings, stack growth and the copy of a page that showed its file. -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValid
open LinuxUser

theorem empty_good : Good ({} : AddressSpace) :=
  (valid_iff _).mp (by rfl)

/-- Every address space of the kernel is valid. -/
def SpacesValid (k : KernelData) : Prop :=
  ∀ id sp, k.space? id = some sp → Good sp

namespace SpacesValid

theorem valid {k : KernelData} (h : SpacesValid k) {id sp} (found : k.space? id = some sp) :
    sp.valid = true :=
  (valid_iff sp).mpr (h id sp found)

/-- The current address space, or the empty one, is valid. -/
theorem currentSpace {k : KernelData} (h : SpacesValid k) : (k.currentSpace?.getD {}).valid = true := by
  cases found : k.currentSpace? with
  | none => exact (valid_iff _).mpr empty_good
  | some sp =>
    unfold KernelData.currentSpace? at found
    simp only [Option.bind_eq_some_iff] at found
    obtain ⟨_, _, found⟩ := found
    exact h.valid found

theorem of_spaces {k u : KernelData} (same : u.spaces = k.spaces) (h : SpacesValid k) : SpacesValid u := by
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

/-- An edit of one address space that keeps it valid. -/
theorem modifySpace {k : KernelData} (h : SpacesValid k) (id : AddressSpaceId)
    (f : AddressSpace → AddressSpace)
    (keeps : ∀ sp, k.space? id = some sp → Good sp → Good (f sp)) :
    SpacesValid (k.modifySpace id f) := by
  intro j sp found
  rw [space?_modifySpace] at found
  split at found
  · subst j
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
    exact keeps old was (h id old was)
  · exact h j sp found

theorem insert {k : KernelData} (h : SpacesValid k) (id : AddressSpaceId) {sp : AddressSpace}
    (good : Good sp) : SpacesValid {k with spaces := k.spaces.insert id sp} := by
  intro j found row
  change (k.spaces.insert id sp)[j]? = some found at row
  rw [Std.TreeMap.getElem?_insert] at row
  split at row
  · cases row
    exact good
  · exact h j found row

/-- A change applied to every address space that keeps each one valid. -/
theorem mapSpaces {k : KernelData} (h : SpacesValid k) (f : AddressSpaceId → AddressSpace → AddressSpace)
    (keeps : ∀ id sp, Good sp → Good (f id sp)) :
    SpacesValid {k with spaces := k.spaces.map f} := by
  intro j found row
  change (k.spaces.map f)[j]? = some found at row
  rw [Std.TreeMap.getElem?_map] at row
  obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp row
  exact keeps _ _ (h j old was)

theorem unmapPages {k : KernelData} (h : SpacesValid k) (id : AddressSpaceId) (start count : Nat) :
    SpacesValid (k.unmapPages id start count) :=
  h.modifySpace id _ (fun _ _ good => good.unmapPages start count)

theorem mapFreshPages {k : KernelData} (h : SpacesValid k) (id : AddressSpaceId) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (growsDown : Bool) :
    SpacesValid (k.mapFreshPages id start count permissions kind growsDown) := by
  unfold KernelData.mapFreshPages KernelData.allocateZeroed KernelData.allocate
  exact SpacesValid.modifySpace (k := {k with backing := _}) h id _
    (fun _ _ good => good.mapPages ..)

/-- A stack growth maps fresh pages and may join them to the stack region above. -/
theorem grow {k : KernelData} (h : SpacesValid k) (id : AddressSpaceId) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    SpacesValid (StackGrowth.grow k id start count permissions kind) := by
  unfold StackGrowth.grow
  split
  · exact h
  · rename_i nonzero
    have positive : count ≠ 0 := by simpa using nonzero
    apply SpacesValid.modifySpace (h.mapFreshPages id start count permissions kind true) id
    intro sp found good
    apply good.growMerge
    intro r atStart
    unfold KernelData.mapFreshPages KernelData.allocateZeroed KernelData.allocate at found
    rw [space?_modifySpace, ite_eq_left rfl] at found
    obtain ⟨old, _, rfl⟩ := Option.map_eq_some_iff.mp found
    unfold AddressSpace.mapPages AddressSpace.mapRegion at atStart
    rw [ite_eq_right (by simpa using positive)] at atStart
    dsimp only at atStart
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self] at atStart
    cases atStart
    rfl

end SpacesValid

/-! ### Page edits by mapping kind -/

/-- A mapping's kind is its region's kind at the page's offset. -/
theorem view_of_mapping {sp : AddressSpace} {q : Nat} {m : AddressSpace.Mapping}
    (found : sp.mapping? q = some m) : view sp q = some (cls m.kind) := by
  unfold AddressSpace.mapping? at found
  cases hp : sp.pages[q]? with
  | none => simp [hp] at found
  | some data =>
    cases hr : sp.region? q with
    | none => simp [hp, hr] at found
    | some e =>
      obtain ⟨start, r⟩ := e
      simp only [Std.TreeMap.get?_eq_getElem?, hp, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at found
      subst found
      simp [view, hr, AddressSpace.Region.mapping, cls_advance]

/-- The copy of a page that showed its file lies in a private file region. -/
theorem copyFilePage_view {sp : AddressSpace} {backing : BackingStore} {page : Nat}
    {r : AddressSpace.Mapping × BackingStore} (made : sp.copyFilePage backing page = some r) :
    view sp page ≠ some false := by
  intro v
  unfold AddressSpace.copyFilePage at made
  cases hm : sp.mapping? page with
  | none =>
    rw [hm] at made
    cases made
  | some m =>
    rw [hm] at made
    have c := view_of_mapping hm
    rw [v, Option.some.injEq] at c
    revert made c
    rcases m with ⟨b, perms, kind, gd, fs⟩
    cases kind <;> cases b <;> cases fs <;> simp [cls]

theorem SpacesValid.copyFilePage {k u : KernelData} (h : SpacesValid k) {id : AddressSpaceId} {page : Nat}
    (copied : k.copyFilePage id page = some u) : SpacesValid u := by
  unfold KernelData.copyFilePage at copied
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copied
  obtain ⟨sp, found, ⟨copy, backing⟩, made, rfl⟩ := copied
  refine SpacesValid.modifySpace (k := {k with backing := _}) h id _ (fun sp' found' good => good.setPage _ _ ?_)
  intro v
  have same : sp' = sp := by
    change k.spaces[id]? = some sp' at found'
    change k.spaces[id]? = some sp at found
    rw [found'] at found
    cases found
    rfl
  subst same
  exact absurd v (copyFilePage_view made)

/-- Rewriting page data key by key, keeping the file state outside private file regions. -/
theorem Good.mapPageData {sp : AddressSpace} (h : Good sp) (g : Nat → AddressSpace.Page → AddressSpace.Page)
    (keeps : ∀ q d, view sp q = some false → (g q d).fileState = d.fileState) :
    Good ({sp with pages := sp.pages.map g} : AddressSpace) := by
  have get (q : Nat) : (sp.pages.map g).get? q = (sp.pages.get? q).map (g q) := by
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map, Std.TreeMap.get?_eq_getElem?]
  refine good_of_view h.ordered (fun q => ?_) (fun q d hit v => ?_)
  · change _ = (view sp q).isSome
    rw [contains_get, get, Option.isSome_map, ← contains_get]
    exact h.exact_view q
  · change view sp q = some false at v
    change (sp.pages.map g).get? q = some d at hit
    rw [get] at hit
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp hit
    rw [keeps q old v]
    exact h.shown_view was v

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

theorem SpacesValid.syncFile {k : KernelData} (h : SpacesValid k) (file : FileId) :
    SpacesValid (k.syncFile file) := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact h
  · have filled (indices : List Nat) : SpacesValid (k.fillHoles file indices) :=
      h.of_spaces (fillHoles_spaces k file indices)
    split
    · apply (filled _).mapSpaces
      intro _ sp good
      apply good.mapPageData
      intro q d v
      cases hk : (sp.mapping? q).map AddressSpace.Mapping.kind with
      | none => rfl
      | some kind =>
        obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hk
        have c := view_of_mapping hm
        rw [v, Option.some.injEq] at c
        cases kd : m.kind with
        | privateFile page =>
          rw [kd] at c
          cases c
        | sharedFile page mayWrite =>
          dsimp only
          split
          · rfl
          · split <;> rfl
        | _ => rfl
    · exact filled _

end ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValid
