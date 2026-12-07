import ProvableZdr.Llama2c.Basic.Space

namespace ProvableZdr.Llama2c.ReadCheckpoint.Mmap
open LinuxUser LinuxUserProofs LinuxUserProofs.Memory.Regions

private def collectPage (file : FileId) (xs : List Nat) (m : AddressSpace.Mapping) : List Nat :=
  match m.kind.filePage? with
  | some pg => if pg.file == file then pg.index :: xs else xs
  | none => xs

private theorem foldKeeps {α : Type} {step : List Nat → α → List Nat}
    (keeps : ∀ xs e j, j ∈ xs → j ∈ step xs e) (es : List α) {xs j} (mem : j ∈ xs) :
    j ∈ es.foldl step xs := by
  induction es generalizing xs with
  | nil => exact mem
  | cons e es ih => exact ih (keeps _ _ _ mem)

private theorem foldFound {α : Type} {step : List Nat → α → List Nat}
    (keeps : ∀ xs e j, j ∈ xs → j ∈ step xs e) {es : List α} {e j}
    (found : e ∈ es) (adds : ∀ xs, j ∈ step xs e) (xs : List Nat) : j ∈ es.foldl step xs := by
  induction es generalizing xs with
  | nil => cases found
  | cons y ys ih =>
    rcases List.mem_cons.mp found with rfl | later
    · exact foldKeeps keeps ys (adds xs)
    · exact ih later _

private def collectSpace (file : FileId) (xs : List Nat) (sp : AddressSpace) : List Nat :=
  sp.mappings.foldl (fun acc _ m => collectPage file acc m) xs

private theorem collected {k : KernelData} {id : AddressSpaceId} {sp : AddressSpace} {q : Nat} {m : AddressSpace.Mapping} {file idx}
    (selected : k.spaces[id]? = some sp) (mapped : sp.mapping? q = some m)
    (kind : m.kind = .privateFile ⟨file,idx⟩) :
    idx ∈ k.spaces.foldl (fun acc _ s => collectSpace file acc s) [] := by
  have step : ∀ xs (e : Nat × AddressSpace.Mapping) j, j ∈ xs → j ∈ collectPage file xs e.2 := by
    intro xs e j mem; unfold collectPage
    split
    · split <;> simp [mem]
    · exact mem
  have keep : ∀ xs (e : AddressSpaceId × AddressSpace) j, j ∈ xs → j ∈ collectSpace file xs e.2 := by
    intro xs e j mem
    unfold collectSpace
    rw [Std.TreeMap.foldl_eq_foldl_toList]
    exact foldKeeps step _ mem
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  apply foldFound keep (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr selected)
  intro xs
  unfold collectSpace
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  have hit : sp.mappings[q]? = some m := (get?_mappings sp q).trans mapped
  apply foldFound step (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hit)
  intro acc
  simp [collectPage, kind, AddressSpace.BackingKind.filePage?]

private theorem selectedSpace {k : KernelData} {t : Task} {sp : AddressSpace}
    (cur : k.currentTask? = some t) (found : k.space? t.space = some sp) : Memory.space k = sp := by
  simp [Memory.space, KernelData.currentSpace?, cur, found]

theorem noHoles {k : KernelData} {file size pages}
    (known : k.fileSystem.contents.get? file = some (.known size pages))
    (dense : ∀ i < BackingStore.pageCount size, (pages.get? i).isSome = true) (xs : List Nat) :
    k.fillHoles file xs = k := by
  unfold KernelData.fillHoles
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldl_cons, known]
    dsimp only
    by_cases past : BackingStore.pageCount size ≤ i
    · simpa [past] using ih
    · rw [dense i (by omega)]
      simpa only [Bool.or_true, ↓reduceIte] using ih

/-- A dense file requires no backing allocations during sync. Only the
address spaces can change. -/
theorem syncOnlySpaces {k : KernelData} {file size pages}
    (known : k.fileSystem.contents.get? file = some (.known size pages))
    (dense : ∀ i < BackingStore.pageCount size, (pages.get? i).isSome = true) :
    { k.syncFile file with spaces := k.spaces } = k := by
  suffices ∃ spaces, k.syncFile file = { k with spaces := spaces } by
    obtain ⟨_, change_⟩ := this
    rw [change_]
  unfold KernelData.syncFile
  dsimp only
  split
  · exact ⟨_,rfl⟩
  · rw [noHoles known dense, known]
    exact ⟨_,rfl⟩

/-- Synchronizing a newly installed private file page attaches the actual dense
file backing at its index, even on the last partial page. -/
theorem syncPage {k : KernelData} {t : Task} {sp : AddressSpace} {q m file idx size pages page}
    (cur : k.currentTask? = some t) (found : k.space? t.space = some sp)
    (mapped : sp.mapping? q = some m) (kind : m.kind = .privateFile ⟨file,idx⟩)
    (state : m.fileState = .file)
    (known : k.fileSystem.contents.get? file = some (.known size pages))
    (dense : ∀ i < BackingStore.pageCount size, (pages.get? i).isSome = true)
    (inside : idx < BackingStore.pageCount size) (filePage : pages.get? idx = some page) :
    ∃ m', (Memory.space (k.syncFile file)).mapping? q = some m' ∧
      m'.backing = some page ∧ m'.permissions = m.permissions := by
  have mem := collected (id := t.space) (k := k) found mapped kind
  let indices := k.spaces.foldl (fun acc _ s => collectSpace file acc s) []
  have nonempty : indices.isEmpty = false := by
    cases eq : indices with
    | nil => change idx ∈ indices at mem; rw [eq] at mem; cases mem
    | cons => rfl
  unfold KernelData.syncFile
  change ∃ m', (Memory.space (if indices.isEmpty then k else _)).mapping? q = some m' ∧ _
  rw [nonempty, ite_eq_right (by decide : ¬false = true), noHoles known dense]
  dsimp only
  rw [known]
  dsimp only
  rw [selectedSpace (t := t) (by exact cur) (by
    change (k.spaces.map _)[t.space]? = some _
    rw [Std.TreeMap.getElem?_map, show k.spaces[t.space]? = some sp from found]
    rfl)]
  have sameRegion (pages' : Std.TreeMap Nat AddressSpace.Page compare) :
      ({sp with pages := pages'} : AddressSpace).region? q = sp.region? q := rfl
  unfold AddressSpace.mapping? at mapped ⊢
  rw [sameRegion]
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at mapped ⊢
  cases hd : sp.pages[q]? with
  | none => simp [hd] at mapped
  | some d =>
    cases hr : sp.region? q with
    | none => simp [hd,hr] at mapped
    | some reg =>
      simp [hd,hr] at mapped
      cases mapped
      change d.fileState = .file at state
      change reg.2.kind.advance (q-reg.1) = _ at kind
      change pages[idx]? = some page at filePage
      simp [AddressSpace.Region.mapping, kind, state,
        Nat.not_le.mpr inside, filePage]

end ProvableZdr.Llama2c.ReadCheckpoint.Mmap
