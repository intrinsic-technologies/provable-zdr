import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.InterleavingClose
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.InterleavingCalls
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.InterleavingResume

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser Pid1OpenSites.Launch

/-- Before a collected child's next selected turn, the parent on a normal
output path is in the post-fork main block or one of its four wrappers. -/
def OutputControl : Prop := ∀ {h w e i q c n id bs}, OutputInput h w e i q c n id bs →
  n = 0 → (q.kill = some 0 ∨ q.kill = some (-3)) → ∀ {run}, childProjection (history h) q = some run →
  ∀ z, beforeChild (history h) q run.tid z → z.actor = some pid1 →
    ∃ pc, parentPC z.before = some pc ∧
      ((ReleasePC.parentStart ≤ pc ∧ pc ≤ ReleasePC.parentWait) ∨ pc ∈ ReleasePC.parentWrappers)

theorem outputBeforeWait_of (pipes : ParentCloseSite) (control : OutputControl) : OutputBeforeWait := by
  intro h w e i q c n id bs input zero killed run proj
  obtain ⟨reader,old⟩ := input.invariant.endpoint.refined.attempts.drain i q input.cs.active.2 run proj
  obtain ⟨fd,held⟩ := interleavingReader input proj old
  refine ⟨reader,old.origin,?_⟩
  intro z turn actor
  obtain ⟨desc,file,atF,tgt,access⟩ := held z turn
  exact ⟨control input zero killed proj z turn actor,⟨fd,file,desc,atF,tgt,access⟩,
    fun _ => interleavingCalls input.invariant input.cs.active (projectionTid proj) turn,
    fun _ => interleavingResume input.invariant input.cs.active (projectionTid proj) turn,
    fun _ _ => interleavingClose_of pipes input proj old turn⟩

theorem sinkReadAttempts_of_control_suffix (pipes : ParentCloseSite) (control : OutputControl)
    (suffix : OutputUnreadSuffix) : SinkReadAttempts :=
  sinkReadAttempts_of_history suffix (outputBeforeWait_of pipes control)

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
