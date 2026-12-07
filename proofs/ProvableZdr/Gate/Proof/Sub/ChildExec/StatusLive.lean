import ProvableZdr.Gate.Proof.Sub.ChildExec.StatusAtFork

namespace ProvableZdr.Gate.Proof.Sub.ChildExec

open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Sub.ExecIsolation Sub.Pid1OpenSites Extra.ChildTrack

/-- PID 1 keeps the status reader of this fork throughout the lifetime of its
resumable child. The tracked fork rules out a reader from another incarnation. -/
theorem statusReaderWhileLive (frame : Pid1FdsFrame) {h s w pre fork tail tid p}
    (inv : Invariant installed h s w) (split : h = pre ++ fork :: tail) (birth : Birth pre fork tid p)
    (current : ∀ j ≤ tail.length, outstandingChild ((pre ++ [fork]) ++ tail.take j) = some tid)
    (resume : (Extra.taskResume? s tid).isSome = true) : s.external.pipeHasReader p.status = true := by
  obtain ⟨_,cut⟩ := inv.prefix pre.length fork (by rw [split]; simp)
  rw [split,List.take_left] at cut
  have valid := (privconst% ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
    ProvableZdr.Gate.Proof.Launch.monAt_valid_take) inv.endpoint.monitor (pre.length + 1)
  rw [split,show pre ++ fork :: tail = (pre ++ [fork]) ++ tail by simp,List.take_left' (by simp)] at valid
  obtain ⟨starting,window⟩ := prepareReaderWindow
  have held : LedgerReads (pre ++ [fork]) p.status := by
    unfold LedgerReads
    rw [pid1FdLedger_snoc_other (fork_not_fd birth)]
    exact statusAtFork frame starting window cut valid birth
  have apart : p.status ≠ p.input := birth.2.2.2.2.2.2.2.1
  have anchor := protectedReader frame inv split birth apart.symm held
  have lastLive : ∃ task, s.external.task? tid = some task ∧ ∀ work, task.phase ≠ .exiting work := by
    cases hit : s.external.task? tid with
    | none => simp [Extra.taskResume?, hit] at resume
    | some task =>
      refine ⟨task,rfl,?_⟩
      intro work exiting
      simp [Extra.taskResume?,hit,exiting] at resume
  exact SetupFrames.reader_of_reads (readerWhileLive frame inv split current
    (fun _ _ _ part => SetupFrames.setup_resumes_closed inv split part birth current lastLive) anchor)

end ProvableZdr.Gate.Proof.Sub.ChildExec
