import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.OutputHistory
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.NormalReadWindow
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ParentPosition

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUser.Machine Sub.Kept CallSetup Pid1OpenSites.Launch

private abbrev allowed (pc : Nat) : Prop :=
  (ReleasePC.parentStart ≤ pc ∧ pc ≤ ReleasePC.parentWait) ∨ pc ∈ ReleasePC.parentWrappers

private instance (pc : Nat) : Decidable (allowed pc) := by unfold allowed; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parentPCs : ∀ a ∈ ChildReadEnds.forkWaitSpans, ∀ j ∈ List.range (a.hi + 1 - a.lo),
    let ip := a.lo + j
    (normalReadRow.live ++ normalReadRow.anchors).any (fun p => p.has ip) = true →
    ReleasePC.reached ip = true →
    allowed ip ∧ (ip ∈ syscallPCs.map BitVec.toNat → allowed (ip+2)) := by
  let test (a : Span) (j : Nat) : Bool := decide (
    ((normalReadRow.live ++ normalReadRow.anchors).any fun p => p.has (a.lo+j)) = true →
    ReleasePC.reached (a.lo+j) = true →
    allowed (a.lo+j) ∧ ((a.lo+j) ∈ syscallPCs.map BitVec.toNat → allowed (a.lo+j+2)))
  have rows : ChildReadEnds.forkWaitSpans.all (fun a => (List.range (a.hi+1-a.lo)).all (test a)) = true := by decide +kernel
  intro a member j bound
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp rows a member) j bound)

/-- At each historical turn before the last selected child edge, the parent is
in the normal fork-to-wait region. The actual later read excludes cleanup. -/
theorem outputControl : OutputControl := by
  intro h w e i q c n id bs input _ _ run proj z turn _
  have inv := input.invariant
  obtain ⟨_,old⟩ := inv.endpoint.refined.attempts.drain i q input.cs.active.2 run proj
  obtain ⟨_,held⟩ := interleavingReaderSlot input proj old
  obtain ⟨task,_,_,_,found,_⟩ := (held z turn).1.held
  obtain ⟨_,_,_,_,before,out,t,has⟩ := interleavingLive inv input.cs.active (projectionTid proj) turn
  obtain ⟨ctx,here,reach,pos⟩ := liveParentPosition before out has found
  obtain ⟨a,listed,lo,hi,_⟩ := ChildReadEnds.ForkSlot.region before before.sourceFacts out has _ here
  obtain ⟨p,contains,low,high⟩ := normalWindowAt input proj turn here reach
  have good : (normalReadRow.live ++ normalReadRow.anchors).any (fun s => s.has ctx.RIP.toNat) = true :=
    List.any_eq_true.mpr ⟨p,contains,Span.has_iff.mpr ⟨low,high⟩⟩
  have bounds : ctx.RIP.toNat - a.lo ∈ List.range (a.hi + 1 - a.lo) := List.mem_range.mpr (by omega)
  have same : a.lo + (ctx.RIP.toNat - a.lo) = ctx.RIP.toNat := by omega
  have both := parentPCs a listed _ bounds
  dsimp only at both
  rw [same] at both
  rcases pos with current | ⟨op,current⟩
  · exact ⟨_,current,(both good reach).1⟩
  · exact ⟨_,current,(both good reach).2 (List.mem_map.mpr ⟨_,op,rfl⟩)⟩

theorem sinkReadAttempts_of_suffix (pipes : ParentCloseSite) (suffix : OutputUnreadSuffix) : SinkReadAttempts :=
  sinkReadAttempts_of_control_suffix pipes outputControl suffix

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
