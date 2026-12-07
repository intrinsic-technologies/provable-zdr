import LinuxUser.Syscalls.Files.Close
import ProvableZdr.Gate.LinuxLemmas.Close

namespace ProvableZdr.Gate.Contracts.Sink
open LinuxUser

/-- Notifying epoll waiters updates only epoll descriptions. A pipe end stays
available under its original open-file ID. -/
theorem pipe_mapEpolls (files : OpenFileTable) (notify : Epoll.State → Epoll.State)
    {reader : OpenFileId} {f : OpenFile} {sink : PipeId}
    (found : files.openFiles.get? reader = some f) (target : f.target = .pipe sink) :
    (files.mapEpolls notify).openFiles.get? reader = some f := by
  change files.openFiles[reader]? = some f at found
  simp [OpenFileTable.mapEpolls, Std.TreeMap.getElem?_map, found, target, OpenTarget.testEpoll]

private theorem kept_pipe (k : KernelData) {reader : OpenFileId} {f : OpenFile} {sink : PipeId}
    (found : k.openFiles.openFiles.get? reader = some f) (target : f.target = .pipe sink) :
    k.dropUnopenedPipes.pipe? sink = k.pipe? sink := by
  have existsEnd : k.openFiles.openFiles.toList.any
      (fun (_, opened) => match opened.target.testPipe with
        | .is id => id == sink | .isNot | .unknown => false) = true :=
    List.any_eq_true.mpr ⟨(reader, f), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found,
      by simp [target, OpenTarget.testPipe]⟩
  simp only [KernelData.pipe?, KernelData.dropUnopenedPipes, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_filter']
  cases k.pipes[sink]? with
  | none => rfl
  | some p =>
    apply Option.filter_some_pos
    rw [Bool.or_eq_true]
    exact .inr existsEnd

/-- Releasing another pipe end keeps a reader's open description, its pipe (cached pages
included) and the task table. On lean-x86 the release is a pure kernel update. This also
covers an end of a different pipe. -/
theorem release_pipe_keeps_reader {k : KernelData}
    {other reader : OpenFileId} {otherFile rd : OpenFile} {otherPipe sink : PipeId}
    (different : other ≠ reader)
    (closing : k.openFiles.openFiles.get? other = some otherFile) (pipe : otherFile.target = .pipe otherPipe)
    (reading : k.openFiles.openFiles.get? reader = some rd) (target : rd.target = .pipe sink) :
    (k.releaseOpenFile other).pipe? sink = k.pipe? sink ∧
      (k.releaseOpenFile other).openFiles.openFiles.get? reader = some rd ∧
      (k.releaseOpenFile other).tasks = k.tasks := by
  have noDriver : (k.releaseDriverFile other).releaseDriverReferences other = k := by
    have c : k.openFiles.openFiles[other]? = some otherFile := closing
    simp [KernelData.releaseDriverFile, KernelData.releaseDriverReferences, c, pipe,
      OpenTarget.testKvmObject, OpenTarget.testEventfd]
  let erase : KernelData := { k with openFiles := k.openFiles.erase other }
  have kept : erase.openFiles.openFiles.get? reader = some rd := by
    dsimp only [erase]
    unfold OpenFileTable.erase
    apply pipe_mapEpolls _ _ _ target
    simpa [Std.TreeMap.getElem?_erase, different, Ne.symm different] using reading
  have w1 : (erase.notifyPipeReaders otherPipe Epoll.anyEvents).openFiles.openFiles.get? reader =
      some rd := pipe_mapEpolls _ _ kept target
  have w2 : ((erase.notifyPipeReaders otherPipe Epoll.anyEvents).notifyPipeWriters otherPipe
      Epoll.anyEvents).openFiles.openFiles.get? reader = some rd := pipe_mapEpolls _ _ w1 target
  unfold KernelData.releaseOpenFile
  split
  · exact ⟨rfl, reading, rfl⟩
  · simp only [noDriver, closing, Option.map_some, pipe, OpenTarget.testPipe, OpenTarget.testSocket]
    split
    · exact ⟨kept_pipe _ kept target, kept, rfl⟩
    · exact ⟨kept_pipe _ w2 target, w2, rfl⟩

/-- Releasing a regular-file description keeps a pipe reader's open description, its pipe and the
task table. -/
theorem release_file_keeps_reader {k : KernelData}
    {other reader : OpenFileId} {otherFile rd : OpenFile} {inode} {sink : PipeId}
    (different : other ≠ reader)
    (closing : k.openFiles.openFiles.get? other = some otherFile) (regular : otherFile.target = .file inode)
    (reading : k.openFiles.openFiles.get? reader = some rd) (target : rd.target = .pipe sink) :
    (k.releaseOpenFile other).pipe? sink = k.pipe? sink ∧
      (k.releaseOpenFile other).openFiles.openFiles.get? reader = some rd ∧
      (k.releaseOpenFile other).tasks = k.tasks := by
  have noDriver : (k.releaseDriverFile other).releaseDriverReferences other = k := by
    have c : k.openFiles.openFiles[other]? = some otherFile := closing
    simp [KernelData.releaseDriverFile, KernelData.releaseDriverReferences, c, regular,
      OpenTarget.testKvmObject, OpenTarget.testEventfd]
  let erase : KernelData := { k with openFiles := k.openFiles.erase other }
  have kept : erase.openFiles.openFiles.get? reader = some rd := by
    dsimp only [erase]
    unfold OpenFileTable.erase
    apply pipe_mapEpolls _ _ _ target
    simpa [Std.TreeMap.getElem?_erase, different, Ne.symm different] using reading
  unfold KernelData.releaseOpenFile
  split
  · exact ⟨rfl, reading, rfl⟩
  · simp only [noDriver, closing, Option.map_some, regular, OpenTarget.testPipe, OpenTarget.testSocket]
    exact ⟨kept_pipe _ kept target, kept, rfl⟩

end ProvableZdr.Gate.Contracts.Sink
