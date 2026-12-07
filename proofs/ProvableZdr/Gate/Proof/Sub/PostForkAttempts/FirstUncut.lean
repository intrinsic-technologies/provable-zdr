import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ProjectionQueue

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser Pid1OpenSites.Launch

theorem uncutStarted {tr q run} (proj : childProjection tr q = some run)
    (uncut : deadlinePrefix run.tid (attemptEdges tr q) = none) : run.jointStart.isSome = true := by
  have child := projectionTid proj
  have sink := projectionSink proj
  cases src : q.pipes[0]? with
  | none => simp [childProjection,child,src] at proj
  | some _ =>
    unfold childProjection at proj
    simp only [child,src,sink,uncut,Option.bind_eq_bind,Option.bind_some,Option.getD_none] at proj
    split at proj
    · simp [guard,failure,Alternative.failure] at proj
    · have eq := congrArg ChildRun.jointStart (Option.some.inj proj)
      rw [←eq]; rfl

/-- When the projection has no deadline cut, the queue after its last
selected turn is preserved through collection up to the first output read. -/
theorem firstUncut {h w e i q c n id bs run r}
    (input : OutputInput h w e i q c n id bs) (proj : childProjection (history h) q = some run)
    (old : AttemptDrain (history h) q run r) (empty : drainReads (history h) q r id = [])
    (uncut : deadlinePrefix run.tid (attemptEdges (history h) q) = none) :
    Llama2c.pipeBytes e.before id = cutQueue run := by
  have inv := input.invariant
  have active := input.cs.active
  have child := projectionTid proj
  have sink := Option.some.inj ((projectionSink proj).symm.trans input.sink)
  obtain ⟨_,_,fork,member,f,seen,pid,nr,res⟩ := (inv.endpoint.refined.attempts.processes i q active.2).child _ child
  obtain ⟨prior,suffix,split⟩ := List.append_of_mem member
  obtain ⟨fd,window⟩ := readForkWindow input proj old split seen pid nr res
  obtain ⟨hidden,_⟩ := forkPrefixSearch inv active child split seen pid nr res
  have full : (deadlinePrefix run.tid (attemptEdges (history h) q)).getD (attemptEdges (history h) q) =
      (prior ++ [fork]) ++ suffix := by simpa [uncut] using split
  obtain ⟨l,z,t,ss,queue,skipped⟩ := projectedQueueAnchor proj (uncutStarted proj uncut) full hidden
  rw [sink] at queue
  let stem := ((h.take (q.beginAt+1) ++ prior) ++ [fork])
  let pre := stem ++ l
  obtain ⟨cut,_⟩ := window l z t ss
  have hist : h = (pre ++ [z]) ++ t := by simpa [pre,stem] using cut
  rw [queue]
  refine Cleanup.reached_observation_across (fun s => Llama2c.pipeBytes s id) (hist ▸ inv.reached) ?_
  intro y hy
  obtain ⟨past,tail,part⟩ := List.append_of_mem hy
  let front := l ++ z :: past
  have sy : suffix = front ++ y :: tail := by simpa [front,part,List.append_assoc] using ss
  obtain ⟨cutY,qy,actY,childY,slotY,present⟩ := window front y tail sy
  obtain ⟨_,_,invY,invY'⟩ := cutInv inv cutY
  have step := (CallSetup.last_segment (e := y) (cutY ▸ inv.reached)).1
  have inAttempt : y ∈ attemptEdges (history h) q := by rw [split,sy]; simp
  exact skippedAfterFork invY invY' step actY childY slotY present (.inr (skipped y hy)) (noReadAt empty y inAttempt)

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
