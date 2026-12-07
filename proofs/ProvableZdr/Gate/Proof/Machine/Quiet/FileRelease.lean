import ProvableZdr.Gate.Proof.Files.MetadataRelease
import ProvableZdr.Gate.Proof.Machine.Quiet.HandlerFrame
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReleaseWalk

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Files

/-- Closing an open description may alter pipes, sockets and other open descriptions.
The address spaces, memory, inode tree and tty table do survive the entire release. -/
structure OpenRelease (k u : KernelData) : Prop where
  spaces : u.spaces = k.spaces
  backing : u.backing = k.backing
  files : u.fileSystem = k.fileSystem
  ttys : u.ttys = k.ttys
  noKvm : VM.NoKvm k → VM.NoKvm u

theorem OpenRelease.of_fields {k u : KernelData}
    (spaces : u.spaces = k.spaces := by rfl) (back : u.backing = k.backing := by rfl)
    (fs : u.fileSystem = k.fileSystem := by rfl) (ttys : u.ttys = k.ttys := by rfl)
    (free : VM.NoKvm k → VM.NoKvm u := by
      intro h; first | exact ⟨h.files, h.vms⟩ | exact VM.noKvm_mapEpolls h _) :
    OpenRelease k u := ⟨spaces, back, fs, ttys, free⟩

theorem OpenRelease.refl (k : KernelData) : OpenRelease k k := .of_fields

theorem OpenRelease.trans {a b c : KernelData} (ab : OpenRelease a b) (bc : OpenRelease b c) :
    OpenRelease a c :=
  ⟨bc.spaces.trans ab.spaces, bc.backing.trans ab.backing, bc.files.trans ab.files,
    bc.ttys.trans ab.ttys, bc.noKvm ∘ ab.noKvm⟩

private def releaseView (k : KernelData) := (k.spaces, k.backing, k.fileSystem, k.ttys)

private theorem irq_release_view (k : KernelData) (vm : KvmVmId) :
    releaseView (k.releaseKvmVmIrqfds vm) = releaseView k := by
  have counter (u : KernelData) (fd : OpenFileId) :
      releaseView (u.consumeEventfdCounter fd).2 = releaseView u := by
    unfold KernelData.consumeEventfdCounter
    repeat first | rfl | split
  unfold KernelData.releaseKvmVmIrqfds
  split
  · rfl
  · apply List.foldlRecOn (motive := fun u => releaseView u = releaseView k) _ _ rfl
    intro u before reg _
    dsimp only
    split <;> exact (counter u reg.openFileId).trans before

private theorem driver_release (k : KernelData) (fd : OpenFileId) :
    OpenRelease k ((k.releaseDriverFile fd).releaseDriverReferences fd) := by
  have first : releaseView (k.releaseDriverFile fd) = releaseView k := by
    unfold KernelData.releaseDriverFile
    repeat first | rfl | exact irq_release_view _ _ | split
  have irq (u : KernelData) : releaseView (u.releaseEventfdIrqfd fd) = releaseView u := by
    unfold KernelData.releaseEventfdIrqfd
    exact List.foldlRecOn (motive := fun v => releaseView v = releaseView u) _ _ rfl
      (fun _ ih _ _ => ih)
  have io (u : KernelData) : releaseView (u.releaseEventfdIoeventfds fd) = releaseView u := by
    unfold KernelData.releaseEventfdIoeventfds
    exact List.foldlRecOn (motive := fun v => releaseView v = releaseView u) _ _ rfl
      (fun _ ih _ _ => ih)
  have both : releaseView ((k.releaseDriverFile fd).releaseDriverReferences fd) = releaseView k := by
    unfold KernelData.releaseDriverReferences
    repeat first | exact first | exact ((io _).trans (irq _)).trans first | split
  exact ⟨congrArg Prod.fst both, congrArg (fun x => x.2.1) both,
    congrArg (fun x => x.2.2.1) both, congrArg (fun x => x.2.2.2) both,
    fun h => (VM.releaseDriver_noKvm h fd).symm ▸ h⟩

theorem OpenRelease.notifyPipe (k : KernelData) (id : PipeId) (ev : BitVec 32) :
    OpenRelease k (k.notifyPipeReaders id ev) ∧ OpenRelease k (k.notifyPipeWriters id ev) := by
  constructor <;> (first | unfold KernelData.notifyPipeReaders | unfold KernelData.notifyPipeWriters) <;>
    exact OpenRelease.of_fields

private theorem releaseFileResources_release (k : KernelData) (file : OpenFileId) :
    OpenRelease k (LinuxUserProofs.VM.releasedFileResources k file) := by
  unfold LinuxUserProofs.VM.releasedFileResources
  dsimp only
  have h0 : OpenRelease k { (k.releaseDriverFile file).releaseDriverReferences file with
      openFiles := ((k.releaseDriverFile file).releaseDriverReferences file).openFiles.erase file } :=
    (driver_release k file).trans (OpenRelease.of_fields (free := fun h => VM.noKvm_eraseOpenFile h file))
  have hdrop (u : KernelData) : OpenRelease u u.dropUnopenedPipes := by
    unfold KernelData.dropUnopenedPipes; exact OpenRelease.of_fields
  refine (OpenRelease.trans h0 ?_).trans (hdrop _)
  repeat' first
    | exact OpenRelease.refl _
    | exact (OpenRelease.notifyPipe _ _ _).1.trans (OpenRelease.notifyPipe _ _ _).2
    | split

theorem OpenRelease.releaseOpenFilePure (k : KernelData) (file : OpenFileId) :
    OpenRelease k (k.releaseOpenFile file) := by
  rw [KernelData.releaseOpenFile_eq]
  split
  · exact OpenRelease.refl _
  · split
    · exact (releaseFileResources_release k file).trans OpenRelease.of_fields
    all_goals exact releaseFileResources_release k file

theorem OpenRelease.releaseOpenFile {k u : KernelData} {file es}
    (ok : k.releaseOpenFileE file = .ok (u, es)) : OpenRelease k u := by
  obtain ⟨rfl, -⟩ := KernelData.releaseOpenFileE_ok ok
  exact OpenRelease.releaseOpenFilePure k file

theorem OpenRelease.releaseOpenFileChecked {k u : KernelData} {file es}
    (ok : k.releaseOpenFileCheckedE file = .ok (u, es)) : OpenRelease k u := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok ok
  exact OpenRelease.releaseOpenFilePure k file

theorem OpenRelease.releaseOpenFilesChecked {k u : KernelData} {files es}
    (ok : k.releaseOpenFilesChecked files = .ok (u, es)) : OpenRelease k u := by
  obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok ok
  exact KernelData.releaseFold_trans OpenRelease (OpenRelease.refl k)
    (fun g file h _ => h.trans (OpenRelease.releaseOpenFilePure g file)) fold

/-- Releasing a departing task can erase its address space and trim backing. Neither operation
writes to a tty. -/
theorem released_task_ttys {k u : KernelData} {task es}
    (ran : k.releaseDepartedE [task] = .ok (u,es)) : u.ttys = k.ttys :=
  KernelData.releaseDeparted_rec (fun g => g.ttys = k.ttys) rfl
    (fun _ _ _ _ h _ _ _ => h)
    (fun g file h => (OpenRelease.releaseOpenFilePure g file).ttys.trans h)
    (fun _ _ h => h) (fun _ _ h => h) (KernelData.releaseDepartedE_ok ran).1

end ProvableZdr.Gate.Proof.Quiet
