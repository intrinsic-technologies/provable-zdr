import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealWalk

/-! # `SealKept` for `open`

An open's lasting effect is `Open.effect`: it may create an empty regular file, truncate one, and
install a description. No inode is the KVM device (`NoKvmDevice`), so the description is not a
KVM object, and truncation only drops pages from the file system. -/

set_option linter.ambiguousOpen false

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- An update whose file pages are among the old ones, at the same cursor and spaces. -/
theorem SealKept.of_pagesSub {k u : KernelData}
    (pages : ∀ p ∈ u.fileSystem.pages, p ∈ k.fileSystem.pages)
    (next : u.backing.nextPage = k.backing.nextPage) (spaces : u.spaces = k.spaces)
    (nk : VM.NoKvm k → VM.NoKvm u) (dev : NoKvmDevice k → NoKvmDevice u) : SealKept k u := by
  rintro ⟨sealed, free, d⟩
  have sp : ∀ id, u.space? id = k.space? id := fun id => by simp only [KernelData.space?, spaces]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, nk free, dev d⟩
  · intro p hp; rw [next]; exact sealed.allocated p (pages p hp)
  · intro id s f q d' bp st back mem; rw [sp] at f; exact sealed.covered id s f q d' bp st back (pages bp mem)
  · intro id s f; rw [sp] at f; rw [next]; exact sealed.stored id s f
  · intro id s f; rw [sp] at f; exact sealed.disjoint id s f
  · intro id s f; rw [sp] at f; exact sealed.unshared id s f

/-! ## Truncation -/

theorem write_nextPage (b : BackingStore) (page offset byte) :
    (b.write page offset byte).nextPage = b.nextPage := rfl

theorem foldl_write_nextPage (page : BackingStore.PageId) (tail : Nat) :
    ∀ (l : List Nat) (b : BackingStore),
      (l.foldl (fun backing offset => backing.write page (tail + offset) 0) b).nextPage = b.nextPage
  | [], _ => rfl
  | _ :: l, b => (foldl_write_nextPage page tail l _).trans (write_nextPage b _ _ _)

theorem keepPages_sub (pages : Std.TreeMap Nat BackingStore.PageId compare) (count : Nat) :
    ∀ i p, ((privconst% LinuxUser.FileSystem.Operations LinuxUser.keepPages) pages count).get? i = some p →
      pages.get? i = some p := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.FileSystem.Operations `LinuxUser.keepPages))))
  apply List.foldlRecOn (motive := fun (kept : Std.TreeMap Nat BackingStore.PageId compare) =>
    ∀ i p, kept.get? i = some p → pages.get? i = some p)
  · intro i p h; simp at h
  · intro kept ih x mem i p h
    dsimp only at h
    split at h
    · rcases get?_insert_cases h with ⟨rfl, rfl⟩ | old
      · rw [Std.TreeMap.get?_eq_getElem?]; exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
      · exact ih i p old
    · exact ih i p h

theorem truncate_spec (b : BackingStore) (c : FileContents) (size : Nat) :
    (c.truncate b size).1.nextPage = b.nextPage ∧ ∀ p ∈ (c.truncate b size).2.pages, p ∈ c.pages := by
  unfold FileContents.truncate
  split
  · split <;> exact ⟨rfl, fun p hp => by simp [FileContents.pages] at hp⟩
  · rename_i oldSize pages
    split
    · exact ⟨rfl, fun p hp => hp⟩
    · refine ⟨?_, ?_⟩
      · dsimp only
        split
        · rfl
        · split
          · rfl
          · exact foldl_write_nextPage _ _ _ _
      · intro p hp
        obtain ⟨i, hi⟩ := mem_known_pages.mp hp
        exact mem_known_pages.mpr ⟨i, keepPages_sub pages _ i p hi⟩

theorem SealKept.truncateFileContents (k : KernelData) (file : FileId) (size : Nat) :
    SealKept k (k.truncateFileContents file size) := by
  unfold KernelData.truncateFileContents
  split
  · exact SealKept.refl _
  · rename_i c found
    have spec := truncate_spec k.backing c size
    generalize c.truncate k.backing size = r at spec ⊢
    obtain ⟨b', c'⟩ := r
    dsimp only
    refine SealKept.trans' ?_ (seal_syncFile _ _)
    refine SealKept.of_pagesSub ?_ spec.1 rfl (noKvm_same rfl rfl) (NoKvmDevice.of_sameMetadata rfl)
    intro p hp
    rcases pages_setContents hp with old | new
    · exact old
    · exact mem_pages_of_get found (spec.2 p new)

theorem SealKept.truncateFile (k : KernelData) (file : FileId) (size : Nat) (cred : Credentials) :
    SealKept k (k.truncateFile file size cred) := by
  unfold KernelData.truncateFile
  split
  · exact SealKept.refl _
  · refine SealKept.trans' (SealKept.truncateFileContents k file size) ?_
    exact SealKept.of_parts rfl rfl rfl (noKvm_same rfl rfl)
      (fun d => NoKvmDevice.modify' d (removePrivileges_kind cred) rfl)

/-! ## Creation and installation -/

theorem SealKept.createRegular (k : KernelData) (parent : FileId) (name : List UInt8)
    (md : FileMetadata) (file : FileId) (hreg : md.kind = .regular) :
    SealKept k { k with fileSystem := k.fileSystem.createRegular parent name md file } := by
  refine SealKept.of_pagesSub ?_ rfl rfl (noKvm_same rfl rfl) (fun d => NoKvmDevice.createRegular d hreg)
  intro p hp
  have hp' : p ∈ FileSystem.pages { k.fileSystem with
      contents := k.fileSystem.contents.insert file (.known 0 {}) } := by
    unfold FileSystem.pages at hp ⊢; exact hp
  rcases pages_insert hp' with old | new
  · exact old
  · simp [FileContents.pages] at new

theorem SealKept.installOpenFile (k : KernelData) (table : FileTableId) (fd : DescriptorNumber)
    (f : OpenFile) (flag : Bool) (hf : ∀ o, f.target ≠ .driver (.kvm o)) :
    SealKept k (k.installOpenFile table fd f flag) := by
  refine SealKept.of_open rfl rfl rfl ?_ rfl rfl
  intro j g found
  simp only [KernelData.installOpenFile, KernelData.modifyFileTable, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_insert] at found
  split at found
  · cases found; exact .inl hf
  · exact .inr (by rw [Std.TreeMap.get?_eq_getElem?]; exact found)

/-! ## The effect -/

theorem createdMetadata_regular (rs : Files.Open.Resources) (req : Files.Open.Request)
    (pmd : FileMetadata) (inode : Nat) :
    ((privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.createdMetadata)
      rs req pmd inode).kind = .regular := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.createdMetadata))))
  rfl

theorem SealKept.openEffect (k : KernelData) (rs : Files.Open.Resources) (req : Files.Open.Request)
    (choice : Files.Open.Choice k rs req) : SealKept k (Files.Open.effect k rs req choice).kernel := by
  intro inv
  cases choice with
  | openedExisting res path cop file md hlookup hafter target openedK hopen =>
    obtain ⟨rfl, hnotKvm⟩ := NoKvmDevice.openTarget inv.device (NoKvmDevice.openLookup_found hlookup) hopen
    simp only [Files.Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.installOpen))))
    split
    · exact SealKept.installOpenFile _ _ _ _ _ hnotKvm (SealKept.truncateFile _ _ _ _ inv)
    · exact SealKept.installOpenFile _ _ _ _ _ hnotKvm inv
  | created res path cop parent name pmd hlookup inode hfresh =>
    simp only [Files.Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.create))))
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.installOpen))))
    exact SealKept.installOpenFile _ _ _ _ _ (fun _ => by nofun)
      (SealKept.createRegular _ _ _ _ _ (createdMetadata_regular rs req pmd inode) inv)
  | failed err why =>
    simp only [Files.Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.kernelAfterFailure))))
    cases why with
    | createdAfterLookup _ _ _ parent name pmd _ inode _ _ _ =>
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.create))))
      exact SealKept.createRegular _ _ _ _ _ (createdMetadata_regular rs req pmd inode) inv
    | truncation _ _ _ file _ _ _ _ _ st =>
      cases st with
      | unchanged => exact inv
      | sizeChanged => exact SealKept.truncateFileContents k file 0 inv
    | _ => exact inv

/-! ## The call -/

theorem From.openApply {k x : KernelData} {rs : Files.Open.Resources} {req : Files.Open.Request}
    (choice : Files.Open.Choice x rs req) (h : SealKept k x) :
    Walk.From SealKept k (applyEffect (Files.Open.effect x rs req choice)) := by
  unfold applyEffect
  exact Walk.From.seq (Walk.From.setKernel (SealKept.trans' h (SealKept.openEffect x rs req choice)))
    (fun _ => Walk.From.ret _)

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "applyEffect"; exact From.openApply _ (by assumption)))

set_option maxHeartbeats 3000000 in
theorem sk_openExecute (a : Files.Open.Arguments) : Walk.Act SealKept (Files.Open.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

end ProvableZdr.Gate.Proof.Quiet.Handlers

