import ProvableZdr.Gate.Proof.EngineProjection.FilePosition
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecOffsets

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame Released

private theorem boundedOfFrames {k u : KernelData} (old : Bounded k.openFiles)
    (offsets : Extra.ChildTrack.FileOffsets k.openFiles u.openFiles) (files : FilesKept k u) :
    Bounded u.openFiles := by
  intro id f inode row target
  obtain ⟨prior,was,offset⟩ := offsets id f row
  obtain ⟨other,eq,_,kept⟩ := files.opened id f row
  cases Option.some.inj (was.symm.trans eq)
  rw [← offset]
  apply old was
  rcases kept with same | ⟨_,_,tag,_⟩ | ⟨_,_,tag,_⟩ | ⟨_,_,tag,_⟩
  · exact same.symm.trans target
  all_goals rw [target] at tag; cases tag

/-- State used during a release walk. Device and socket restrictions survive each
release, so the next pending reference can be processed with the same rules. -/
structure ReleaseState (k : KernelData) : Prop where
  bounded : Bounded k.openFiles
  free : VM.NoKvm k
  sockets : OnlyVsockSockets k

private theorem releaseOne {k u : KernelData} {fd es} (old : ReleaseState k)
    (ran : k.releaseOpenFileE fd = .ok (u,es)) : ReleaseState u := by
  have ofs := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildExecOffsets
    ProvableZdr.Gate.Proof.Extra.ChildTrack.release_offsets) old.free old.sockets ran
  have kept := (Quiet.releaseOpenFile old.sockets ran).files
  obtain ⟨free,net⟩ := release_file_devices old.free old.sockets ran
  exact ⟨boundedOfFrames old.bounded ofs kept,free,net⟩

private theorem releaseRules (base : KernelData) : ReleaseRules base ReleaseState := by
  constructor
  · intro k old table f
    exact ⟨old.bounded,⟨old.free.files,old.free.vms⟩,old.sockets⟩
  · intro k old time last eq
    rcases eq with rfl | rfl <;> exact ⟨old.bounded,⟨old.free.files,old.free.vms⟩,old.sockets⟩
  · rintro k fd old ⟨u,es⟩ ran
    rw [KernelData.releaseOpenFileCheckedE_eq] at ran
    split at ran <;> first | contradiction | exact releaseOne old ran
  · rintro k fd old ⟨u,es⟩ ran
    exact releaseOne old ran
  · intro k old t sp ft fs _ _ _
    exact ⟨old.bounded,⟨old.free.files,old.free.vms⟩,old.sockets⟩

theorem releaseList {k u : KernelData} {fds es} (old : ReleaseState k)
    (ran : k.releaseOpenFilesChecked fds = .ok (u,es)) : ReleaseState u :=
  KernelData.releaseFold_rec ReleaseState old
    (fun _ file _ h _ eq => by subst eq; exact releaseOne (fd := file) h rfl)
    (KernelData.releaseOpenFilesChecked_ok ran).1

theorem departed {k u : KernelData} {t es} (old : ReleaseState k)
    (ran : k.releaseDepartedE [t] = .ok (u,es)) : ReleaseState u :=
  release_fold (releaseRules k) old ran

end ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
