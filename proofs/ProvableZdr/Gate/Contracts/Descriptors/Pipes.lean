import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Proof.Machine.Extra.OpenPipe

/-! # The pipes PID 1 creates for an attempt

Two facts the attempt-pipe separation consumes (`Attempt/PipeSeparation.lean`), stated
at the completed `pipe2` edge.

* `Pipe2Fresh`: the pipe a completed `pipe2` records is not a pipe of the edge's source kernel.
  The kernel-model half is `freshPipe_absent`: `KernelData.freshPipe` names no pipe. The other half
  is the named leaf `pipe2Created`: the pipe the monitor reads back is the one the handler
  allocated.
* `OutputPipeLive`: when the status `pipe2` of an attempt completes, the output pipe recorded
  before it is still a pipe of the source kernel. It is stated at the edge, not by session phase:
  after a failed setup the phase is still `.starting` while cleanup has closed the pipe.

`Pipe2Fresh` and `OutputPipeLive` as first stated quantified over an arbitrary `Edge`; an `Edge`
does not carry its step, so both now take `Engine.step` on the edge's own fields. A consumer with
`Invariant installed (pre ++ e :: post) s w` has it from the reached history.

This module imports only the frozen invariant. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- Named leaf (kernel validity on reached states, `KernelData.openFilesValid`'s pipe clause): a
pipe named by an open description is a pipe of the kernel. A pipe goes with the last description
on it (`KernelData.dropUnopenedPipes`) and `pipe2` inserts the pipe it names. -/
theorem openPipeLive {h : List Edge} {s : KernelState} {w : Cursor}
    (inv : Invariant installed h s w) {id : OpenFileId} {file : OpenFile} {p : PipeId}
    (opened : s.external.openFiles.openFiles.get? id = some file) (target : file.target = .pipe p) :
    s.external.pipes.contains p = true := by
  exact Extra.OpenPipe.of_source inv inv.sourceFacts opened target

end ProvableZdr.Gate.Proof
