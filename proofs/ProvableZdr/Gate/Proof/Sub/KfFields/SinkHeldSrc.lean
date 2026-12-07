import ProvableZdr.Gate.Proof.Sub.KfFields.SinkReply

/-! # The sink is still there after a PID-1 turn (below the history induction)

A description on a pipe names a live pipe (`Extra.KernelStop.usableFiles`, the `files` field of the
`KernelStop` part of the target's source facts). So the sink is there after a PID-1 turn as soon as
PID 1 still holds a readable description of it (`Pid1ReadsAfterTurn`): `sinkReaderHeldSrc_of`.
This module does not import `Machine.Invariant`; the form with the target's facts taken from the
induction's projection is `SinkHeld.sinkReaderHeld_of`. -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SinkHeld
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- NEEDED (PID-1 descriptor census, `ParentCloseKeepsSink` with the child's task alive;
the ledger walk of `Sub.ExecIsolation.pid1ReadsSink_of` past setup): after a PID-1 turn while the active
attempt's child is outstanding and still has a task, PID 1 holds a readable description of the
attempt's output pipe. Truth: PID 1 holds the read end of the output `pipe2` from the prepare code on
and closes it only in `Request::cleanup`, after the collecting `wait4` has reaped the child. -/
def Pid1ReadsAfterTurn : Prop := ∀ {h s w d u es v i q tid sink}, Invariant installed h s w →
    SourceFacts h s → Engine.step P s d = .next u es →
    Invariant installed (h ++ [⟨s,d,u,es⟩]) u v → (Edge.mk s d u es).actor = some pid1 →
    (monAt installed h).active = some i → (monAt installed h).attempts[i]? = some q →
    q.child = some tid → q.pipes[1]? = some sink → outstandingChild h = some tid →
    (∃ t, u.external.task? tid = some t) →
    ∃ n file, descriptorFile? u pid1 n = some file ∧ file.target = .pipe sink ∧ file.Readable

/-- A description in the open-file table of a kernel with usable files names a live pipe. -/
theorem pipe_of_file {k : KernelData} (usable : Extra.KernelStop.usableFiles k) {id : OpenFileId} {file : OpenFile}
    {sink : PipeId} (got : k.openFiles.openFiles.get? id = some file) (target : file.target = .pipe sink) :
    (k.pipe? sink).isSome = true := by
  have live := usable id file got
  rw [target] at live
  exact live

/-- A readable description of the sink held by PID 1 in a kernel with usable files: the sink is there. -/
theorem present_of_reads {u : KernelState} {sink : PipeId} (usable : Extra.KernelStop.usableFiles u.external)
    (reads : ∃ n file, descriptorFile? u pid1 n = some file ∧ file.target = .pipe sink ∧ file.Readable) :
    (u.external.pipe? sink).isSome = true := by
  obtain ⟨n, file, desc, target, _⟩ := reads
  unfold descriptorFile? at desc
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at desc
  obtain ⟨task, _, table, _, entry, _, got⟩ := desc
  exact pipe_of_file usable got target

end ProvableZdr.Gate.Proof.Sub.KfFields.SinkHeld
