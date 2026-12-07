import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SetupFrames
import ProvableZdr.Gate.Proof.Sub.ChildExec.ReplyTaskFrame
import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkEmpty
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-!
# A gone child does not come back (`ChildNoReturn`)

While a child stays outstanding, an edge brings no task row back at its identifier:

* `run`, `schedule` and `resume` edges add no task (`ImageParts.taskFrame_run`, `_schedule`,
  `_resume`), a network event keeps the task table (`network_child_tables`), and `trigger` and
  `reapExternal` are rejected;
* a reply adds no task unless it completes a PID-1 `fork` (`ReplyFrames.replyTaskFrame_closed`; the
  child's own exec needs its task before the edge). A pending PID-1 `fork` has an empty child index
  (`ChildTrack.empty_at_pending_fork`), against the child outstanding before the edge.

The fork may reuse a reaped identifier (`Syscalls.Fork`: only live tasks reserve theirs), so the
argument goes through the child index and not through identifier freshness.
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation.SetupFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

theorem childNoReturn : ChildNoReturn := by
  intro h s w d u es t inv other bound _ step absent
  have mi := inv.machineInv
  -- a completed PID-1 fork needs an empty child index before the edge
  have noFork : ∀ answers c n, d = .reply answers → (Edge.mk s d u es).call = some c →
      c.tid = pid1 → c.nr = 57 → c.result = some n → False := by
    intro answers c n reply seen pid nr _
    subst reply
    obtain ⟨call, _, number, _, _⟩ :=
      Contracts.Attempt.call_reply (e := ⟨s, .reply answers, u, es⟩) rfl seen
    rcases c with ⟨ct, cn, ca, cr⟩
    simp only at pid nr
    subst pid nr
    have empty := Extra.ChildTrack.empty_at_pending_fork inv mi (Pid1Phase.prior_transfers inv)
      (Invariant.prefixMachineInv inv) call (BitVec.eq_of_toNat_eq number.symm)
    rw [bound] at empty
    cases empty
  have back : ∀ task, u.external.task? t = some task → ∃ old, s.external.task? t = some old := by
    intro task found
    cases d with
    | run i =>
      obtain ⟨old, was, _⟩ := Sub.ChildExec.ImageParts.taskFrame_run (tid := t) mi step task found
      exact ⟨old, was⟩
    | schedule p =>
      obtain ⟨old, was, _⟩ :=
        Sub.ChildExec.ImageParts.taskFrame_schedule (tid := t) mi step task found
      exact ⟨old, was⟩
    | resume r answers =>
      obtain ⟨old, was, _⟩ := Sub.ChildExec.ImageParts.taskFrame_resume (tid := t) mi step task found
      exact ⟨old, was⟩
    | reply answers =>
      have notExec : executed ⟨s, .reply answers, u, es⟩ t = false := by
        simp [executed, Id.run, absent]; rfl
      obtain ⟨old, was, _⟩ := Sub.ChildExec.ReplyFrames.replyTaskFrame_closed inv mi other step
        (fun c n seen pid nr res => noFork answers c n rfl seen pid nr res) notExec task found
      exact ⟨old, was⟩
    | network id event =>
      obtain ⟨tasks, _, _⟩ := network_child_tables step
      exact ⟨task, by simpa only [KernelData.task?, tasks] using found⟩
    | trigger id answers => exact (Sub.ChildExec.ImageParts.trigger_rejected mi step).elim
    | externalPipeEnd _ => external_pipe_end
    | reapExternal pid => exact (Sub.ChildExec.ImageParts.reap_rejected mi step).elim
  cases found : u.external.task? t with
  | none => rfl
  | some task =>
    obtain ⟨old, was⟩ := back task found
    rw [absent] at was
    cases was

/-! ## Exported statements -/

/-- `SetupResumes` (`Sub/ChildExec/PipeEvidence.lean`), from `setup_resumable` with
the proved `childNoReturn`; `ChildPhases` (explicit premise) stays as a hypothesis. -/
theorem setup_resumes (phases : ChildPhases) : Sub.ChildExec.Pipes.SetupResumes :=
  fun inv split at_ birth current live =>
    setup_resumable phases childNoReturn inv split at_ birth current live

/-- `SetupFrames` is `SetupFramesLive` word for word. -/
theorem setup_frames (frame : FootprintFrameReached)
    (sealed : ∀ {h s w}, Invariant installed h s w → Quiet.FilePagesSealed s.external)
    (pid1Calls : Pid1SetupCalls) (noClose : Pid1NoBlockedClose) : Sub.ChildExec.Pipes.SetupFrames :=
  setupFrames frame sealed pid1Calls noClose

end ProvableZdr.Gate.Proof.Sub.ExecIsolation.SetupFrames
