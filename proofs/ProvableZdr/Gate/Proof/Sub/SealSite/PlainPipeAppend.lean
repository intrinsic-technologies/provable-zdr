import ProvableZdr.Gate.Proof.Sub.SealSite.PlainPremises
import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkRun
import ProvableZdr.Gate.Proof.Files.ResumeSource
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Sub.Kept

/-- Once the monitor has collected this child, only PID 1 can have a task. -/
private theorem onlyParentAfterWait {h s w i q} (inv : Invariant installed h s w)
    (active : Pid1OpenSites.Launch.Active h i q) (waited : q.waited.isSome = true) :
    ∀ {tid task}, s.external.task? tid = some task → tid = pid1 := by
  have reaped : outstandingChild h = none := by
    rw [Launch.outstandingChild_eq_active installed h inv.endpoint.monitor]
    simp [Launch.activeChild, active.1, active.2, waited]
  intro tid task found
  have member : tid ∈ s.external.tasks :=
    Std.TreeMap.mem_iff_isSome_getElem?.mpr (by change (s.external.task? tid).isSome = true; rw [found]; rfl)
  rcases inv.endpoint.refined.lifetime.domain.task tid member with same | outstanding
  · exact same
  · rw [reaped] at outstanding; contradiction

/-- Between reported calls after the child's wait, every remaining task is PID 1
and the engine preserves the complete pipe table. -/
theorem afterWait_noCall_frame (machine : Receive.ReachedMachineInv) {h s w d u es i q}
    (inv : Invariant installed h s w) (step : Engine.step P s d = .next u es)
    (active : Pid1OpenSites.Launch.Active h i q) (waited : q.waited.isSome = true)
    (noneRead : ∀ c, (Edge.mk s d u es).call = some c → c.tid = pid1 → False) :
    u.external.pipes = s.external.pipes ∧
      (¬Control.selected s → ∀ a, Pid1BssAddress a → Control.gateByte u a = Control.gateByte s a) := by
  have mi := machine inv
  have only := @onlyParentAfterWait _ _ _ _ _ inv active waited
  cases d with
  | run inputs => exact ⟨KfFields.SinkRun.run_pipes mi step,fun hidden _ inBss => KernelFrame.peer_run_gateByte inv mi hidden step inBss⟩
  | schedule tid => exact ⟨KfFields.SinkRun.schedule_pipes mi step,fun _ a _ => KernelFrame.schedule_gateByte mi step a⟩
  | network socket event =>
    exact ⟨congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.pipes) (EngineProjection.network_view step),
      fun _ a _ => KernelFrame.network_gateByte step a⟩
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step; contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨_, facts⟩ := mi.procs
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step; contradiction
  | resume tid answers =>
    obtain ⟨task, entry, wait, found, phase, _⟩ := Files.resumed_blocked_task step
    obtain rfl := only found
    apply False.elim
    exact noneRead ⟨pid1, (Engine.syscallNumber entry.context).toNat, Engine.syscallArguments entry.context,
      (Contracts.Attempt.callValue u pid1).map BitVec.toInt⟩ (by
        unfold Edge.call
        simp only [found, phase, Option.bind_eq_bind, Option.bind_some]
        rfl) rfl
  | reply answers =>
    cases KernelFrame.reply mi step with
    | @syscall tid call result pending ran =>
      obtain rfl := only (TaskAt.lookup call.toTaskAt)
      apply False.elim
      exact noneRead ⟨pid1, (Engine.syscallNumber call.entry.context).toNat,
        Engine.syscallArguments call.entry.context, (Contracts.Attempt.callValue u pid1).map BitVec.toInt⟩ (by
          unfold Edge.call
          simp only [call.selected, pending, Option.bind_eq_bind, Option.bind_some]
          rfl) rfl
    | @exit tid task work result cur found phase =>
      obtain rfl := only found
      have good := (mi.pid1.settled _ found).phase
      rw [phase] at good
      exact good.elim
    | start cur found phase =>
      obtain rfl := only found
      have good := (mi.pid1.settled _ found).phase
      rw [phase] at good
      exact good.elim

theorem pipeTable_between_reads (machine : Receive.ReachedMachineInv) {h s w d u es i q}
    (inv : Invariant installed h s w) (step : Engine.step P s d = .next u es)
    (active : Pid1OpenSites.Launch.Active h i q) (waited : q.waited.isSome = true)
    (noneRead : ∀ c, (Edge.mk s d u es).call = some c → c.tid = pid1 → False) :
    u.external.pipes = s.external.pipes :=
  (afterWait_noCall_frame machine inv step active waited noneRead).1

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
