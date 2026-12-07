import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.FirstPreExec
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.KilledQueue

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser Pid1OpenSites.Launch

/-- For a deadline after exec, carry the queue from the last selected child
turn, through the parent's kill and the frozen child's teardown, to the read. -/
theorem firstPostExec {h w e i q c n id bs run r joint}
    (input : OutputInput h w e i q c n id bs) (proj : childProjection (history h) q = some run)
    (old : AttemptDrain (history h) q run r) (start : run.jointStart = some joint)
    (empty : drainReads (history h) q r id = []) : Llama2c.pipeBytes e.before id = cutQueue run := by
  have inv := input.invariant
  have active := input.cs.active
  have child := projectionTid proj
  have sink := Option.some.inj ((projectionSink proj).symm.trans input.sink)
  obtain ⟨_,_,fork,member,f,seen,pid,nr,res⟩ := (inv.endpoint.refined.attempts.processes i q active.2).child _ child
  obtain ⟨prior,suffix,split⟩ := List.append_of_mem member
  obtain ⟨fd,window⟩ := readForkWindow input proj old split seen pid nr res
  obtain ⟨hidden,frozen⟩ := forkPrefixSearch inv active child split seen pid nr res
  cases bounded : deadlinePrefix run.tid suffix with
  | none =>
    rw [bounded,Option.map_none] at frozen
    exact firstUncut input proj old empty frozen
  | some cut =>
    let front := prior ++ [fork]
    have obs : deadlinePrefix run.tid (attemptEdges (history h) q) = some (front ++ cut) := by
      simpa [bounded,front] using frozen
    obtain ⟨send,rest,part,sender,later⟩ := deadlineSend input proj old split seen pid nr res bounded
    obtain ⟨l,z,t,ss,queue,skipped⟩ := projectedQueueAnchor proj (Option.isSome_of_eq_some start)
      (xs := cut) (front := front) (by simp [obs]) hidden
    rw [sink] at queue
    let ending := t ++ send :: rest
    have sufZ : suffix = l ++ z :: ending := by simpa [ss,ending,List.append_assoc] using part
    obtain ⟨cutZ,_⟩ := window l z ending sufZ
    let stem := ((h.take (q.beginAt+1) ++ prior) ++ [fork])
    have hist : h = ((stem ++ l) ++ [z]) ++ ending := by simpa [stem] using cutZ
    rw [queue]
    refine Cleanup.reached_observation_across (fun s => Llama2c.pipeBytes s id) (hist ▸ inv.reached) ?_
    intro y hy
    obtain ⟨ys,tail,splitY⟩ := List.append_of_mem hy
    let lY := l ++ z :: ys
    have sy : suffix = lY ++ y :: tail := by simpa [splitY,lY,List.append_assoc] using sufZ
    obtain ⟨cutY,qy,ay,cy,slot,present⟩ := window lY y tail sy
    obtain ⟨_,_,src,dst⟩ := cutInv inv cutY
    have step := (CallSetup.last_segment (e := y) (cutY ▸ inv.reached)).1
    have no := noReadAt empty y (by rw [split,sy]; simp)
    have atY : ending[ys.length]? = some y := by rw [splitY]; simp
    change (t ++ send :: rest)[ys.length]? = some y at atY
    rcases Nat.lt_trichotomy ys.length t.length with small | eq | big
    · rw [List.getElem?_append_left small] at atY
      exact skippedAfterFork src dst step ay cy slot present (.inr (skipped y (List.mem_of_getElem? atY))) no
    · have same : send = y := Option.some.inj (by simpa [eq] using atY)
      exact parentNoSinkRead src dst step ay cy slot present (same ▸ sender) no
    · obtain ⟨more,yEq,_⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReaderKey
        ProvableZdr.Gate.Proof.Sub.PostForkAttempts.orderedCuts) splitY big
      have lEq : lY = cut ++ send :: more := by simp [lY,ss,yEq,List.append_assoc]
      have win := windowAtFork inv active split sy cutY ay
      have boundY : deadlinePrefix run.tid (attemptEdges (history (stem ++ lY)) qy) = some (front ++ cut) := by
        rw [win,lEq]; exact later more
      have pipes := forkChannelsAt inv active child split seen pid nr res sy ay
      have equal := Extra.EngineReplay.projection_after_delivery cy child
        (by rw [pipes]) (by rw [pipes]) (activeWindowAt inv cutY active ay).2 boundY
      have fixed : deadlinePrefix run.tid (attemptEdges (history (stem ++ lY)) qy) ≠ none := by
        rw [boundY]
        exact Option.some_ne_none _
      exact afterEngineKill src dst step ay cy (equal.symm.trans proj) start fixed slot present no

/-- The first output read sees exactly the queue recorded by the observer,
including both positions of the deadline with respect to the child's exec. -/
theorem queueBeforeFirstRead : QueueBeforeFirstRead := by
  intro h w e i q c n id bs input run r proj old empty
  cases start : run.jointStart with
  | none => exact firstPreExec input proj old start
  | some joint => exact firstPostExec input proj old start empty

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
