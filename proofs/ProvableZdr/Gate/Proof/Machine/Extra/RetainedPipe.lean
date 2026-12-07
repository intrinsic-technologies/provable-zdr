import ProvableZdr.Gate.Proof.Machine.ChildDescriptors
import ProvableZdr.Gate.Proof.Files.SocketClose
import LinuxUserProofs.Process.CloseFrame
import LinuxUserProofs.VM.Close

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

private theorem mapEpolls_pipe {files : OpenFileTable} {fd file pipe} (f : Epoll.State → Epoll.State)
    (old : files.openFiles.get? fd = some file) (target : file.target = .pipe pipe) :
    (files.mapEpolls f).openFiles.get? fd = some file := by
  simp only [OpenFileTable.mapEpolls,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map]
  rw [Std.TreeMap.get?_eq_getElem?] at old
  simp [old,target,OpenTarget.testEpoll]

private theorem releaseResources_pipe {k : KernelData} (clean : VM.NoKvm k) {closing id file pipe}
    (ne : closing ≠ id) (old : k.openFiles.openFiles.get? id = some file) (target : file.target = .pipe pipe) :
    (VM.releasedFileResources k closing).openFiles.openFiles.get? id = some file := by
  have erased : (k.openFiles.erase closing).openFiles.get? id = some file := by
    unfold OpenFileTable.erase
    apply mapEpolls_pipe _ _ target
    have cmp : compare closing id ≠ .eq := fun eq => ne (Std.LawfulEqCmp.eq_of_compare eq)
    simpa only [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_erase,cmp,↓reduceIte] using old
  unfold VM.releasedFileResources
  rw [VM.releaseDriver_noKvm clean]
  have drop (m : KernelData) : m.dropUnopenedPipes.openFiles = m.openFiles := rfl
  rw [drop]
  repeat' split
  all_goals first
    | exact erased
    | exact mapEpolls_pipe _ (mapEpolls_pipe _ erased target) target

/-- Closing a descriptor after replacement preserves the full open description
of every pipe still in a descriptor slot, including its offset and flags. The
release cases follow the EntriesKept walk. -/
theorem releaseChecked_pipe {k u : KernelData} {closing es file pipe}
    (clean : VM.NoKvm k) (sockets : OnlyVsockSockets k)
    (ran : k.releaseOpenFileCheckedE closing = .ok (u,es)) {id fd table} {e : DescriptorEntry}
    (tab : k.fileTable? id = some table) (slot : table.descriptors.get? fd = some e)
    (old : k.openFiles.openFiles.get? e.openFileId = some file) (target : file.target = .pipe pipe) :
    u.openFiles.openFiles.get? e.openFileId = some file := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok ran
  rw [KernelData.releaseOpenFile_eq]
  split
  · exact old
  · rename_i unused
    have held := TwoProcessFrame.held_of_descriptor k tab slot
    have kept := releaseResources_pipe clean (closing := closing) (fun eq => unused (eq ▸ held)) old target
    split
    all_goals exact kept

end ProvableZdr.Gate.Proof.Extra.ChildTrack
