import ProvableZdr.Gate.Proof.Sub.HandlerWalks.LiveDefs
import ProvableZdr.Gate.Proof.Machine.Quiet.FileRelease
import ProvableZdr.Gate.LinuxLemmas.Close

/-! # `PipeFrame` across the release of an open description

The release erases the description and its epoll interests, wakes epoll interests, releases what
a driver ties to it (an eventfd payload changes, nothing names a pipe), drops each pipe no
description names any more (`dropUnopenedPipes`) and, for a socket, erases it (the pure
`KernelData.releaseOpenFile`, AF_VSOCK only). The structure follows `Quiet.OpenRelease`. -/

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks.Live
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Files
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers

namespace PipeFrame

theorem notifyReady (k : KernelData) (file : OpenFileId) (ev : BitVec 32) :
    PipeFrame k (k.notifyReady file ev) := mapEpolls k _

theorem notifyPipeReaders (k : KernelData) (id : PipeId) (ev : BitVec 32) :
    PipeFrame k (k.notifyPipeReaders id ev) := mapEpolls k _

theorem notifyPipeWriters (k : KernelData) (id : PipeId) (ev : BitVec 32) :
    PipeFrame k (k.notifyPipeWriters id ev) := mapEpolls k _

theorem notifyTty (k : KernelData) (id : TtyId) (ev : BitVec 32) :
    PipeFrame k (k.notifyTty id ev) := mapEpolls k _

/-! ## Driver references -/

theorem modifyKvmVm (k : KernelData) (vm : KvmVmId) (f : Kvm.Vm → Kvm.Vm) :
    PipeFrame k (k.modifyKvmVm vm f) := same

theorem consumeEventfdCounter (k : KernelData) (fd : OpenFileId) :
    PipeFrame k (k.consumeEventfdCounter fd).2 := by
  unfold KernelData.consumeEventfdCounter
  repeat' first
    | exact refl _
    | exact insertPlain _ _ _ (fun _ h => nomatch h)
    | split

theorem releaseKvmVmIrqfds (k : KernelData) (vm : KvmVmId) : PipeFrame k (k.releaseKvmVmIrqfds vm) := by
  unfold KernelData.releaseKvmVmIrqfds
  split
  · exact refl _
  · refine PipeFrame.trans ?_ (modifyKvmVm _ _ _)
    apply List.foldlRecOn (motive := PipeFrame k) _ _ (refl _)
    intro u before reg _
    dsimp only
    split
    · exact (before.trans (consumeEventfdCounter u reg.openFileId)).trans (notifyReady _ _ _)
    · exact before.trans (consumeEventfdCounter u reg.openFileId)

theorem releaseDriver (k : KernelData) (fd : OpenFileId) :
    PipeFrame k ((k.releaseDriverFile fd).releaseDriverReferences fd) := by
  have first : PipeFrame k (k.releaseDriverFile fd) := by
    unfold KernelData.releaseDriverFile
    repeat first | exact refl _ | exact releaseKvmVmIrqfds _ _ | split
  have irq (u : KernelData) : PipeFrame u (u.releaseEventfdIrqfd fd) := by
    unfold KernelData.releaseEventfdIrqfd
    exact List.foldlRecOn (motive := PipeFrame u) _ _ (refl _)
      (fun v ih _ _ => ih.trans (modifyKvmVm _ _ _))
  have io (u : KernelData) : PipeFrame u (u.releaseEventfdIoeventfds fd) := by
    unfold KernelData.releaseEventfdIoeventfds
    exact List.foldlRecOn (motive := PipeFrame u) _ _ (refl _)
      (fun v ih _ _ => ih.trans (modifyKvmVm _ _ _))
  refine first.trans ?_
  unfold KernelData.releaseDriverReferences
  repeat first | exact refl _ | exact (irq _).trans (io _) | split


/-! ## Releases -/

theorem releasedFileResources (k : KernelData) (file : OpenFileId) :
    PipeFrame k (VM.releasedFileResources k file) := by
  unfold VM.releasedFileResources
  dsimp only
  refine ((releaseDriver k file).trans (erase _ file)).trans ?_
  refine PipeFrame.trans ?_ (dropUnopenedPipes _)
  repeat' first
    | exact refl _
    | exact (notifyPipeReaders _ _ _).trans (notifyPipeWriters _ _ _)
    | split

/-- The pure release: the proofs package's `releasedFileResources`, then the erase of a socket. -/
theorem releaseOpenFilePure (k : KernelData) (file : OpenFileId) :
    PipeFrame k (k.releaseOpenFile file) := by
  rw [KernelData.releaseOpenFile_eq]
  split
  · exact refl _
  · split
    · exact (releasedFileResources k file).trans same
    all_goals exact releasedFileResources k file

theorem releaseOpenFileCheckedPure {k u : KernelData} {file}
    (ok : k.releaseOpenFileChecked file = .ok u) : PipeFrame k u := by
  obtain ⟨-, rfl⟩ := KernelData.releaseOpenFileChecked_ok ok
  exact releaseOpenFilePure k file

/-- The checked release fold (`resumeStep`'s release tail). -/
theorem releaseFold {k u : KernelData} {files : List OpenFileId}
    (ok : files.foldlM (fun current file => current.releaseOpenFileChecked file) k = .ok u) :
    PipeFrame k u :=
  KernelData.releaseFold_trans PipeFrame (refl k)
    (fun g file h _ => h.trans (releaseOpenFilePure g file)) ok

theorem releaseOpenFile {k u : KernelData} {file es}
    (ok : k.releaseOpenFileE file = .ok (u, es)) : PipeFrame k u := by
  obtain ⟨rfl, -⟩ := KernelData.releaseOpenFileE_ok ok
  exact releaseOpenFilePure k file

theorem releaseOpenFileChecked {k u : KernelData} {file es}
    (ok : k.releaseOpenFileCheckedE file = .ok (u, es)) : PipeFrame k u := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok ok
  exact releaseOpenFilePure k file

theorem releaseOpenFilesChecked {k u : KernelData} {files es}
    (ok : k.releaseOpenFilesChecked files = .ok (u, es)) : PipeFrame k u :=
  releaseFold (KernelData.releaseOpenFilesChecked_ok ok).1

end PipeFrame

end ProvableZdr.Gate.Proof.Sub.HandlerWalks.Live
