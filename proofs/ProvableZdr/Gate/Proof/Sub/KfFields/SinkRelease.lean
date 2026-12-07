import ProvableZdr.Gate.Proof.Machine.Quiet.FileRelease

/-! # The pipe table across a release

A release drops the pipes no open description names any more (`dropUnopenedPipes`) and leaves every
other pipe as it was: the pipes after are a part of the pipes before, each with its old queue
(`PipesSub`). The proofs follow `Quiet.OpenRelease` (`Machine/Quiet/FileRelease`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SinkRelease
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Files

/-- Every pipe of `u` is a pipe of `k`, with the same state. -/
def PipesSub (k u : KernelData) : Prop := ∀ id p, u.pipe? id = some p → k.pipe? id = some p

namespace PipesSub

theorem refl (k : KernelData) : PipesSub k k := fun _ _ h => h

theorem trans {a b c : KernelData} (ab : PipesSub a b) (bc : PipesSub b c) : PipesSub a c :=
  fun id p h => ab id p (bc id p h)

theorem of_eq {k u : KernelData} (same : u.pipes = k.pipes := by rfl) : PipesSub k u := by
  intro id p h
  simpa only [KernelData.pipe?, same] using h

theorem drop (k : KernelData) : PipesSub k k.dropUnopenedPipes := by
  intro id p h
  unfold KernelData.dropUnopenedPipes KernelData.pipe? at h
  unfold KernelData.pipe?
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_filter] at h ⊢
  cases found : k.pipes[id]? with
  | none => simp [found] at h
  | some q =>
    simp only [found, Option.pfilter_some] at h
    split at h
    · exact h
    · cases h

end PipesSub

private theorem counter_pipes (u : KernelData) (fd : OpenFileId) :
    (u.consumeEventfdCounter fd).2.pipes = u.pipes := by
  unfold KernelData.consumeEventfdCounter
  repeat first | rfl | split

private theorem irq_pipes (k : KernelData) (vm : KvmVmId) : (k.releaseKvmVmIrqfds vm).pipes = k.pipes := by
  unfold KernelData.releaseKvmVmIrqfds
  split
  · rfl
  · apply List.foldlRecOn (motive := fun u : KernelData => u.pipes = k.pipes) _ _ rfl
    intro u before reg _
    dsimp only
    split <;> exact (counter_pipes u reg.openFileId).trans before

private theorem driver_pipes (k : KernelData) (fd : OpenFileId) :
    ((k.releaseDriverFile fd).releaseDriverReferences fd).pipes = k.pipes := by
  have first : (k.releaseDriverFile fd).pipes = k.pipes := by
    unfold KernelData.releaseDriverFile
    repeat first | rfl | exact irq_pipes _ _ | split
  have irq (u : KernelData) : (u.releaseEventfdIrqfd fd).pipes = u.pipes := by
    unfold KernelData.releaseEventfdIrqfd
    exact List.foldlRecOn (motive := fun v : KernelData => v.pipes = u.pipes) _ _ rfl (fun _ ih _ _ => ih)
  have io (u : KernelData) : (u.releaseEventfdIoeventfds fd).pipes = u.pipes := by
    unfold KernelData.releaseEventfdIoeventfds
    exact List.foldlRecOn (motive := fun v : KernelData => v.pipes = u.pipes) _ _ rfl (fun _ ih _ _ => ih)
  unfold KernelData.releaseDriverReferences
  repeat first | exact first | exact ((io _).trans (irq _)).trans first | split

theorem releaseFileResources (k : KernelData) (file : OpenFileId) :
    PipesSub k (LinuxUserProofs.VM.releasedFileResources k file) := by
  unfold LinuxUserProofs.VM.releasedFileResources
  dsimp only
  have h0 : PipesSub k { (k.releaseDriverFile file).releaseDriverReferences file with
      openFiles := ((k.releaseDriverFile file).releaseDriverReferences file).openFiles.erase file } :=
    PipesSub.of_eq (driver_pipes k file)
  refine (PipesSub.trans h0 ?_).trans (PipesSub.drop _)
  repeat' first
    | exact PipesSub.refl _
    | (unfold KernelData.notifyPipeWriters KernelData.notifyPipeReaders; exact PipesSub.of_eq)
    | split

theorem releaseOpenFilePure (k : KernelData) (file : OpenFileId) :
    PipesSub k (k.releaseOpenFile file) := by
  rw [KernelData.releaseOpenFile_eq]
  split
  · exact PipesSub.refl _
  · split
    · exact (releaseFileResources k file).trans PipesSub.of_eq
    all_goals exact releaseFileResources k file

theorem releaseOpenFileChecked {k u : KernelData} {file es}
    (ok : k.releaseOpenFileCheckedE file = .ok (u, es)) : PipesSub k u := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok ok
  exact releaseOpenFilePure k file

theorem releaseOpenFilesChecked {k u : KernelData} {files es}
    (ok : k.releaseOpenFilesChecked files = .ok (u, es)) : PipesSub k u := by
  obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok ok
  exact KernelData.releaseFold_trans PipesSub (PipesSub.refl k)
    (fun g file h _ => h.trans (releaseOpenFilePure g file)) fold

end ProvableZdr.Gate.Proof.Sub.KfFields.SinkRelease
