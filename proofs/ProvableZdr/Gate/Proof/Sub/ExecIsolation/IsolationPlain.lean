import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRowsIO
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.Sealed

/-! # PID 1's retry handlers preserve isolation and keep space 0 free of file regions

The I/O page row supplies the property and its file-edit and handler-body instances.
The PID-1 retry walk also needs to handle growth of space 0 itself. Stack growth inherits
the kind of its upper mapping, so it preserves the absence of file regions.
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationProof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame Sub.ChildExecPath
open Sub.PhaseWindows.ChildReadsIO

/-- A truncation edits the file and the backing, then synchronizes the file. -/
theorem truncateFileContents_space0 {k : KernelData} (plain : Space0Plain k) (file : FileId) (size : Nat) :
    (k.truncateFileContents file size).space? ⟨0⟩ = k.space? ⟨0⟩ := by
  unfold KernelData.truncateFileContents
  split
  · rfl
  · generalize FileContents.truncate _ _ _ = acc
    obtain ⟨b, c⟩ := acc
    dsimp only
    let mid := {k with backing := b, fileSystem := k.fileSystem.setContents file c}
    exact (sync_reads (k := mid) (plain.of_eq rfl) file).2

theorem truncateFile_space0 {k : KernelData} (plain : Space0Plain k) (file : FileId) (size : Nat)
    (cred : Credentials) : (k.truncateFile file size cred).space? ⟨0⟩ = k.space? ⟨0⟩ := by
  unfold KernelData.truncateFile
  split
  · rfl
  · exact truncateFileContents_space0 plain file size

/-! ## Stack growth keeps space 0 file-free

Adapted from `Machine/PrefixDecisions.lean:24-120` (`foldl_insert_prop`, `parentRegion_unmapPages`,
`parentRegion_mapRegion`), with a no-file kind in place of `ParentRegion`. -/

private theorem foldl_insert_prop {α : Type} {P : Nat → α → Prop}
    (xs : List (Nat × α)) (acc : Std.TreeMap Nat α compare)
    (hacc : ∀ p v, acc[p]? = some v → P p v)
    (hxs : ∀ x ∈ xs, P x.1 x.2) :
    ∀ p v, (xs.foldl (fun m x => m.insert x.1 x.2) acc)[p]? = some v → P p v := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x rest ih =>
    rw [List.foldl_cons]
    refine ih _ (fun p v hp => ?_) (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    rw [Std.TreeMap.getElem?_insert] at hp
    split at hp
    · rename_i heq
      have hx : x.1 = p := Nat.compare_eq_eq.mp heq
      cases hp; rw [← hx]; exact hxs x List.mem_cons_self
    · exact hacc p v hp

theorem noFile_slice {r : AddressSpace.Region} (ok : r.kind.filePage? = none) (offset count : Nat) :
    (r.slice offset count).kind.filePage? = none := by
  cases hk : r.kind <;> simp_all [AddressSpace.Region.slice, AddressSpace.BackingKind.advance,
    AddressSpace.BackingKind.filePage?]

theorem noFile_unmapPages {sp : AddressSpace} (start count : Nat) (h : NoFileRegions sp) :
    NoFileRegions (sp.unmapPages start count) := by
  intro p r found
  unfold AddressSpace.unmapPages at found
  split at found
  · exact h p r found
  · dsimp only at found
    rw [Std.TreeMap.get?_eq_getElem?] at found
    refine foldl_insert_prop (P := fun _ rg => rg.kind.filePage? = none)
      _ ∅ (fun _ _ h0 => by cases h0) ?_ p r found
    intro x hx
    rw [List.mem_flatMap] at hx
    obtain ⟨⟨f0, r0⟩, hmem, hout⟩ := hx
    have h0 := h f0 r0 (by simpa [Std.TreeMap.get?_eq_getElem?] using Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hmem)
    unfold AddressSpace.Region.outside at hout
    dsimp only at hout
    split at hout
    · simp only [List.mem_singleton] at hout; cases hout; exact h0
    · rw [List.mem_append] at hout
      rcases hout with h1 | h2
      · split at h1 <;> simp at h1
        cases h1; exact noFile_slice h0 _ _
      · split at h2 <;> simp at h2
        cases h2; exact noFile_slice h0 _ _

theorem noFile_mapRegion {sp : AddressSpace} (start : Nat) (region : AddressSpace.Region)
    (pageAt : Nat → AddressSpace.Page) (hr : region.kind.filePage? = none) (h : NoFileRegions sp) :
    NoFileRegions (sp.mapRegion start region pageAt) := by
  intro p r found
  unfold AddressSpace.mapRegion at found
  split at found
  · exact h p r found
  · dsimp only at found
    simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at found
    split at found
    · cases found; exact hr
    · exact noFile_unmapPages start region.pageCount h p r (by simpa [Std.TreeMap.get?_eq_getElem?] using found)

/-- `StackGrowth.grow`'s merge keeps the kind of the region it extends. -/
theorem noFile_growMerge {sp : AddressSpace} (start count : Nat) (h : NoFileRegions sp) :
    NoFileRegions (Quiet.Handlers.growMerge start count sp) := by
  unfold Quiet.Handlers.growMerge
  split
  · rename_i added previous gotAdded _
    dsimp only
    split
    · exact h
    · intro p r found
      simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
        Std.TreeMap.getElem?_erase] at found
      split at found
      · cases found; exact h start added gotAdded
      · split at found
        · cases found
        · exact h p r (by simpa [Std.TreeMap.get?_eq_getElem?] using found)
  · exact h

/-- A stack grows with the kind of the stack mapping above it, which in a file-free space 0 is no
file kind. -/
theorem plain_grow {k : KernelData} {id : AddressSpaceId} {start n : Nat} {stack : AddressSpace.Mapping}
    (plain : Space0Plain k) (upper : k.mappingAt? id ((start+n)*BackingStore.pageSize) = some stack) :
    Space0Plain (StackGrowth.grow k id start n stack.permissions stack.kind) := by
  by_cases zero : id = ⟨0⟩
  · subst zero
    obtain ⟨sp, vm, nf⟩ := plain
    have kind : stack.kind.filePage? = none := by
      simp only [KernelData.mappingAt?, vm, Option.bind_some, AddressSpace.mappingAt?] at upper
      exact ParentBssValid.mapping_noFile nf upper
    by_cases hc : n = 0
    · subst hc
      exact ⟨sp, by simp only [StackGrowth.grow, beq_self_eq_true, ite_true]; exact vm, nf⟩
    · rw [Quiet.Handlers.grow_eq k ⟨0⟩ start n _ _ hc]
      refine ⟨Quiet.Handlers.growMerge start n
        (sp.mapPages start k.backing.nextPage n stack.permissions stack.kind true), ?_, ?_⟩
      · simp only [KernelData.space?, KernelData.modifySpace] at vm ⊢
        simp [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify_self] at vm ⊢
        simp [vm]
      · exact noFile_growMerge _ _ (noFile_mapRegion _ _ _ kind nf)
  · refine plain.of_eq ?_
    unfold StackGrowth.grow
    split
    · rfl
    · rw [TwoProcessFrame.modifySpace_peer _ zero _]
      exact TwoProcessFrame.modifySpace_peer _ zero _

/-! ## The carried property -/

/-- The isolation and a file-free space 0. -/
abbrev IsoKeep := Sub.CatalogFrames.PageRows.IsoPlain

theorem IsoKeep.step {k u : KernelData} (h : IsoKeep k) (step : PageStep k u)
    (same : u.space? ⟨0⟩ = k.space? ⟨0⟩) : IsoKeep u :=
  ⟨(Keeps.same step same).apply h.1, h.2.of_eq same⟩

theorem IsoKeep.tables {k u : KernelData} (h : IsoKeep k) (tasks : u.tasks = k.tasks)
    (spaces : u.spaces = k.spaces) (fs : u.fileSystem = k.fileSystem)
    (backing : u.backing = k.backing) : IsoKeep u :=
  h.step (Sub.CatalogFrames.PageRows.contents_step tasks spaces backing (congrArg FileSystem.contents fs))
    (by simp only [KernelData.space?, spaces])

theorem IsoKeep.stores {k u : KernelData} (h : IsoKeep k) (edits : StoreEdits k u) : IsoKeep u :=
  ⟨(storeEdits_keeps edits).apply h.1, h.2.of_eq (stores_space0 h.2 edits)⟩

theorem IsoKeep.setTask {k : KernelData} {i t a} (h : IsoKeep k) (hit : k.task? i = some t)
    (same : a.space = t.space) : IsoKeep (k.setTask i a) :=
  h.step (PageStep.setTask _ _ _ hit same.symm) rfl

theorem IsoKeep.queue {k : KernelData} (h : IsoKeep k) (id : Tid) (info : Signal.Info) :
    IsoKeep (k.modifyTask id fun t => {t with pendingSignals := t.pendingSignals ++ [info]}) :=
  h.step (PageStep.modifyTask _ id
    (fun t => {t with pendingSignals := t.pendingSignals ++ [info]}) (fun _ => rfl)) rfl

theorem IsoKeep.fatal {k : KernelData} (h : IsoKeep k) (pid proc status members) :
    IsoKeep (VM.startGroupExitMembers k pid proc status members) := by
  have kept := Stored.groupExit k pid proc status members
  have spaces : (VM.startGroupExitMembers k pid proc status members).spaces = k.spaces := by
    have := congrArg KernelData.spaces kept.fields; exact this
  exact ⟨(groupExit_keeps k pid proc status members).apply h.1, h.2.of_eq
    (by change (VM.startGroupExitMembers k pid proc status members).spaces.get? ⟨0⟩ =
          k.spaces.get? ⟨0⟩; rw [spaces])⟩

theorem IsoKeep.reap {k : KernelData} (h : IsoKeep k) (pid parent : ProcessId) (total : ResourceUsage) :
    IsoKeep ((k.reapProcess pid).modifyProcess parent
      fun p => {p with reapedUsage := p.reapedUsage.add total}) :=
  ⟨(reap_keeps k pid parent total).apply h.1, h.2.of_eq rfl⟩

theorem IsoKeep.grow {k : KernelData} {id : AddressSpaceId} {start n : Nat} {stack : AddressSpace.Mapping}
    (upper : k.mappingAt? id ((start+n)*BackingStore.pageSize) = some stack) (h : IsoKeep k) :
    IsoKeep (StackGrowth.grow k id start n stack.permissions stack.kind) :=
  ⟨(retryGrow_keeps upper).apply h.1, plain_grow h.2 upper⟩

theorem IsoKeep.truncateFile {k : KernelData} (h : IsoKeep k) (file : FileId) (size : Nat)
    (cred : Credentials) : IsoKeep (k.truncateFile file size cred) :=
  h.step (fun alloc => (ParentFileMemory.truncateFile k h.1.2 file size cred).pages alloc)
    (truncateFile_space0 h.2 file size cred)

theorem IsoKeep.truncateFileContents {k : KernelData} (h : IsoKeep k) (file : FileId) (size : Nat) :
    IsoKeep (k.truncateFileContents file size) :=
  h.step (fun alloc => (ParentFileMemory.truncateContents k h.1.2 file size).pages alloc)
    (truncateFileContents_space0 h.2 file size)

/-! ## The walk classes -/

instance isoRetry : Sub.KfFields.RetryWalk.Property IsoKeep where
  tables h tasks spaces fs backing _ _ :=
    h.tables tasks spaces fs backing
  task h hit _ same _ := h.setTask hit same
  stores h edits := h.stores edits
  queue id info h := h.queue id info
  fatal pid proc status members h := h.fatal pid proc status members
  reap pid parent total h := h.reap pid parent total
  grow upper h := h.grow upper

instance isoExact : Sub.PhaseWindows.ExactWalk.BodyProperty IsoKeep where
  toBodyCore := Sub.CatalogFrames.PageRows.isoPlainBody
  grow upper h := h.grow upper

end ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationProof
