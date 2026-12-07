import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitWorkReply
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillGroupScalar
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillGroupStage
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillGroupIO
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillGroupReply
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillGroupExec
import ProvableZdr.Gate.Proof.Machine.Carried

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate LinuxUser LinuxUserProofs KfSigkill

/-- Agreement required at a PID-1 kill while the recorded engine task is exiting. -/
def ParentKillGroupAgrees : Prop := ParentKillGroupStatus

private theorem catalog : ∀ n ∈ childReplyNumbers,
    n ∈ [2,3,8,9,10,11,12,33,34,42,61,117,119,218,230,293,302,318] ∨
    n ∈ [16,41,158,228] ∨ n ∈ [0,1,19,20] ∨ n = 57 ∨ n = 59 ∨ n = 62 ∨ n = 231 := by decide

private theorem reply {h s w answers u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : ChildExitCommitments s.external) (step : Engine.step P s (.reply answers) = .next u es) :
    ChildExitCommitments u.external := by
  have mi := src.machine
  cases KernelFrame.reply mi step with
  | exit _ cur row phase ran done_ => exact ExitCommit.exitReply mi old cur row phase ran done_
  | start _ row phase => exact (src.extra.prefixRest.noStarting _ _ _ _ row phase).elim
  | @syscall tid call r pending ran done_ allowed _ ready noRestore _ _ fork =>
    by_cases kill : (Engine.syscallNumber call.entry.context).toNat = 62
    · have parent : tid = pid1 := by
        apply Classical.byContradiction
        intro child
        have member := mi.childCalls.pending_number child call
        rw [kill] at member
        exact absurd member (by decide)
      subst tid
      exact ExitCommit.kill inv src old call pending kill step
    refine ExitCommit.complete ?_ (Fields.Pid1.replyHandler inv mi call pending ran).leaders ready noRestore done_
    obtain ⟨_,facts⟩ := mi.procs
    rcases catalog _ allowed with scalar | special | io | clone | exec | dead | group
    · exact old.simple mi.sockets facts scalar ran
    · exact ChildExitCommitments.other mi old call special ran
    · exact ExitCommit.io mi old call io ran
    · exact ExitCommit.fork old (fork (BitVec.eq_of_toNat_eq clone))
    · exact ExitCommit.exec mi call (BitVec.eq_of_toNat_eq exec) ran done_
    · exact (kill dead).elim
    · exact ExitCommit.exitGroup mi old call (BitVec.eq_of_toNat_eq group) ran

/-- A late kill by PID 1 observes the status committed to the recorded engine's exit work. -/
theorem parentKillGroupAgrees : ParentKillGroupAgrees := by
  intro h s w i q run joint t work inv src ref number rec cur row exiting
  have carried := SourceFacts.carried (X := fun _ k => ChildExitCommitments k.external)
    (fun _ loaded => ChildExitCommitments.boot loaded) (by
      intro past k cursor d u es prior facts old edge
      cases d with
      | reply => exact reply prior facts old edge
      | resume => exact ExitCommit.resume prior facts.machine old edge
      | schedule => exact old.schedule facts.machine edge
      | run => exact old.run facts.machine edge
      | trigger | externalPipeEnd | reapExternal => exact False.elim (KernelFrame.accepted facts.machine edge)
      | network =>
        have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view edge)
        change EngineProjection.withoutNetworkObjects u = EngineProjection.withoutNetworkObjects k at view
        apply old.setter
        apply SetterFrame.of_tables
        · simpa only [EngineProjection.withoutNetworkObjects] using congrArg (fun v : KernelState => v.external.tasks) view
        · simpa only [EngineProjection.withoutNetworkObjects] using congrArg (fun v : KernelState => v.external.processes) view) inv src
  have lo := ((inv.endpoint.refined.attempts.processes i q rec.attempt).child run.tid rec.channels.1).1
  have other : run.tid ≠ pid1 := fun eq => by rw [eq] at lo; exact Nat.lt_irrefl 1 lo
  obtain ⟨_,facts⟩ := src.machine.procs
  rw [facts.leaders _ _ row]
  have commit := carried other (work := work) (by rw [row]; simp [Task.exitWork,exiting])
  change (groupExitOf s.external run.tid).getD work.status = _
  rw [commit]
  rfl

end ProvableZdr.Gate.Proof.Extra.EngineReplay
