import ProvableZdr.Gate.TraceProofs.DecisionReplay
import ProvableZdr.Gate.TraceProofs.EntryEnvironment
import ProvableZdr.Gate.TraceProofs.Environment
import ProvableZdr.Gate.TraceProofs.PublishedExit

/-! Decision-level interfaces for the finite projection from a particular successful exec. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate
open LinuxUser LinuxUserProofs.EngineProjection ProvableZdr.Gate.Proof

/-- The solo machine may pay the last exit before Linux publishes the joint wait status.
Until then the joint prefix contains no exit of this child. -/
inductive ExitLedger (tid : Tid) (joint solo : List Edge) : Prop where
  | equal (log : joint.flatMap Edge.events = solo.flatMap Edge.events) : ExitLedger tid joint solo
  | ahead {last status} (ran : RanEngine tid joint) (edge : joint.getLast? = some last)
      (extra : solo.flatMap Edge.events = joint.flatMap Edge.events ++ [.exit tid.toProcessId status])
      (unseen : ∀ code, .exit tid.toProcessId code ∉ joint.flatMap Edge.events)
      (committed : ((last.after.external.task? tid).bind (fun t => t.exitWork.map (·.status))) = some status ∨
        ∃ proc, last.after.external.process? tid.toProcessId = some proc ∧
          (proc.groupExit = some status ∨ proc.exitStatus = some status ∨ proc.leaderExitStatus = some status)) :
      ExitLedger tid joint solo

theorem ExitLedger.finish {tid joint solo} (h : ExitLedger tid joint solo) (unfinished : Bool)
    (published : unfinished = false → RanEngine tid joint → ∃ code, .exit tid.toProcessId code ∈ joint.flatMap Edge.events) :
    EndEvents tid unfinished joint solo := by
  cases h with
  | equal log => exact .same log
  | ahead ran edge extra unseen committed =>
    cases unfinished with
    | false => obtain ⟨code,seen⟩ := published rfl ran; exact (unseen code seen).elim
    | true => exact .pending rfl edge extra (unseen _) committed

/-- A live solo prefix has no outstanding exit, so its events already equal the joint log. -/
theorem ExitLedger.live {tid joint solo} (ledger : ExitLedger tid joint solo)
    (running : ∀ edge ∈ solo, Ladder.exitStatus? edge.events = none) :
    joint.flatMap Edge.events = solo.flatMap Edge.events := by
  cases ledger with
  | equal same => exact same
  | @ahead last status _ _ extra _ _ =>
    have seen : Event.exit tid.toProcessId status ∈ solo.flatMap Edge.events := by simp [extra]
    obtain ⟨edge,member,reported⟩ := List.mem_flatMap.mp seen
    have absent := List.findSome?_eq_none_iff.mp (running edge member) (.exit tid.toProcessId status) reported
    contradiction

/-- The semantic relation sees the selected child's complete machine and the engine's
open descriptions, with gate socket data erased. The two histories retain their real edges. -/
abbrev ChildRelation := EngineSocketView → KernelState → Prop

end ProvableZdr.Gate.FrameProofs
