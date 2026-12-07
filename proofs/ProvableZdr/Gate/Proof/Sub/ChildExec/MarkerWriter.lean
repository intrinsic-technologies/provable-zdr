import ProvableZdr.Gate.Proof.Sub.ChildExec.MarkerWriteTasks
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalPipeGrowth

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Quiet.Handlers

/-- The scalar reply that adds the marker byte records the handler's return. The write pass
kept the caller quiet, so signal delivery cannot replace its return register. -/
private theorem marker_reply_one {h s w u es answers c id byte}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (child : c.tid ≠ pid1)
    (nr : c.nr = 1) (size : c.args.arg3 = 1) (one : WriteReturnsOne s answers c)
    (absent : byte ∉ pbytes s.external id) (added : byte ∈ pbytes u.external id) :
    c.result = some 1 := by
  obtain ⟨ref, _, cnr, cargs, cres⟩ := Contracts.Attempt.call_reply (e := ⟨s, .reply answers, u, es⟩) rfl seen
  have number : Engine.syscallNumber ref.entry.context = 1 := BitVec.eq_of_toNat_eq (by rw [← cnr, nr]; rfl)
  have allow (q : KernelData.PendingSyscall s.external c.tid) : Engine.seccompVerdict s.external q = .allow := by
    obtain ⟨_, found, _⟩ := pendingSyscall_lookup q
    simp [Engine.seccompVerdict, src.machine.seccomp _ q.task found]
  obtain ⟨r, ran, done_⟩ := Files.reply_dispatch_of_allow (fun q _ => allow q) step seen rfl
  obtain ⟨_, writeRun, out⟩ := one
  cases Except.ok.inj (ran.symm.trans writeRun)
  rw [nr, cargs] at ran
  have tasks := marker_write_tasks ran (cargs ▸ size) absent (complete_pipes done_ id byte added)
  have quiet (t : Task) (found : r.kernel.task? c.tid = some t) : t.signalPending = false := by
    simp only [KernelData.task?, tasks] at found
    cases Option.some.inj ((Option.get_mem ref.present).symm.trans found)
    exact KfSigkill.pending_quiet_src KfSigkill.pid1ResumeOthers inv src ref child
  have bare := KernelFrame.handler_unregistered src.machine ref (by rw [number]; exact ran)
  rw [cres, ClaimsKCopy.callValue_of_quiet_return out quiet (bare c.tid) done_]
  rfl

/-- Classify any newly present byte, including a byte added to a nonempty pipe. A reply
preserves the writer's tasks and a retry uses the tracked one-byte wait. -/
theorem childPipeGrowth (safe : Llama2c.PrefixConfined engineElf) : Sub.PhaseWindows.ChildPipeGrowth := by
  intro h w e inv step id byte absent added
  have src := inv.sourceFacts
  have numbers := WaitCallNumbers.of_stop src.extra.stop src.extra.replay safe
  obtain ⟨c, f, seen, write, opened, target, one⟩ :=
    KfSigkill.FatalPipeGrowth.growth_at e inv src.machine numbers step id byte absent added
  refine ⟨c, f, seen, write, opened, target, ?_⟩
  intro child gate nr size
  have reported := one nr size
  rw [pipeBytes_eq] at absent added
  obtain ⟨s, d, u, es⟩ := e
  cases d with
  | reply answers => exact marker_reply_one inv src step seen child nr size reported absent added
  | resume tid answers =>
    obtain ⟨t, entry, file, buf, found, phase⟩ :=
      (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalPipeGrowth
        ProvableZdr.Gate.Proof.KfSigkill.FatalPipeGrowth.preExec_wait) inv src seen child gate nr
    exact reported t entry file buf found phase
  | _ => exact reported.elim

end ProvableZdr.Gate.Proof.Sub.ChildExec
