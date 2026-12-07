import ProvableZdr.Gate.Proof.Machine.KernelFrame.Teardown

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame Released

/-- Every open description left by releasing the old resources has its
original file offset. Descriptions erased by release need no lookup. -/
def FileOffsets (before after : OpenFileTable) : Prop :=
  ∀ id file, after.openFiles.get? id = some file →
    ∃ old, before.openFiles.get? id = some old ∧ old.offset = file.offset

private theorem FileOffsets.refl (files : OpenFileTable) : FileOffsets files files :=
  fun _ f found => ⟨f,found,rfl⟩

private theorem FileOffsets.trans {a b c} (first : FileOffsets a b) (last : FileOffsets b c) : FileOffsets a c := by
  intro id f found
  obtain ⟨mid,got,offset⟩ := last id f found
  obtain ⟨old,prior,eq⟩ := first id mid got
  exact ⟨old,prior,eq.trans offset⟩

private theorem mapEpolls_offsets (files : OpenFileTable) (f : Epoll.State → Epoll.State) :
    FileOffsets files (files.mapEpolls f) := by
  intro id after found
  simp only [OpenFileTable.mapEpolls,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map] at found
  obtain ⟨old,prior,change⟩ := Option.map_eq_some_iff.mp found
  refine ⟨old,prior,?_⟩
  split at change <;> cases change <;> rfl

private theorem erase_offsets (files : OpenFileTable) (id : OpenFileId) : FileOffsets files (files.erase id) := by
  unfold OpenFileTable.erase
  apply FileOffsets.trans _ (mapEpolls_offsets _ _)
  intro fd after found
  simp only [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_erase] at found
  split at found
  · contradiction
  · exact ⟨after,found,rfl⟩

private theorem resources_offsets {k : KernelData} (free : VM.NoKvm k) (fd : OpenFileId) :
    FileOffsets k.openFiles (VM.releasedFileResources k fd).openFiles := by
  unfold VM.releasedFileResources
  rw [VM.releaseDriver_noKvm free]
  have drop (m : KernelData) : m.dropUnopenedPipes.openFiles = m.openFiles := rfl
  rw [drop]
  repeat' split
  all_goals first
    | exact erase_offsets _ _
    | exact ((erase_offsets _ _).trans (mapEpolls_offsets _ _)).trans (mapEpolls_offsets _ _)

private theorem release_offsets_pure {k : KernelData} (fd : OpenFileId) (free : VM.NoKvm k) :
    FileOffsets k.openFiles (k.releaseOpenFile fd).openFiles := by
  rw [KernelData.releaseOpenFile_eq]
  split
  · exact .refl _
  · split
    all_goals exact resources_offsets free fd

private theorem release_offsets {k u : KernelData} {fd es}
    (free : VM.NoKvm k) (_socks : OnlyVsockSockets k) (ran : k.releaseOpenFileE fd = .ok (u,es)) :
    FileOffsets k.openFiles u.openFiles := by
  obtain ⟨rfl, -⟩ := KernelData.releaseOpenFileE_ok ran
  exact release_offsets_pure fd free

/-- The release walk used by exec can erase the old table, its open
descriptions, the old address space and unreferenced backing pages. It
preserves offsets for every description still present after those stages. -/
theorem offsets_after_departure {k u : KernelData} {departed : Task} {es}
    (free : VM.NoKvm k) (socks : OnlyVsockSockets k) (ran : k.releaseDepartedE [departed] = .ok (u,es)) :
    FileOffsets k.openFiles u.openFiles := by
  let A (v : KernelData) := FileOffsets k.openFiles v.openFiles ∧ VM.NoKvm v ∧ OnlyVsockSockets v
  have one {g v : KernelData} {fd events} (old : A g) (run : g.releaseOpenFileE fd = .ok (v,events)) : A v :=
    ⟨old.1.trans (release_offsets old.2.1 old.2.2 run),release_file_devices old.2.1 old.2.2 run⟩
  have post : ReleaseAfter A := by
    refine ⟨?_,?_,?_⟩
    · rintro g fd old ⟨v,events⟩ ok
      rw [KernelData.releaseOpenFileCheckedE_eq] at ok
      split at ok <;> first | contradiction | exact one old ok
    · rintro g fd old ⟨v,events⟩ ok
      exact one old ok
    · intro g old time v eq
      rcases eq with rfl | rfl <;> exact ⟨old.1,⟨old.2.1.files,old.2.1.vms⟩,old.2.2⟩
  have pre : ReleaseBefore departed A := by
    exact ⟨fun old _ => ⟨old.1,⟨old.2.1.files,old.2.1.vms⟩,old.2.2⟩,post.checked⟩
  apply (release_table_fold pre post (show A k from ⟨.refl _,free,socks⟩) _ ran).1
  intro g old sp ft fs _ _ _ _
  exact ⟨old.1,⟨old.2.1.files,old.2.1.vms⟩,old.2.2⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
