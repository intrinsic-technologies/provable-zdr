import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReadIndices
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.Skipped
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.AliveCleanup

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser Pid1OpenSites.Launch

/-- Between the last archived output read and the next one the child has
already been collected and no further fork or counted read intervenes. -/
theorem queueAfterLastRead : QueueAfterLastRead := by
  intro h w e i q c n id bs input run r proj old j chunk z last atZ
  have inv := input.invariant
  have active := input.cs.active
  have child := projectionTid proj
  have sink := Option.some.inj ((projectionSink proj).symm.trans input.sink)
  obtain ⟨lo,_,fork,member,f,seen,pid,nr,res⟩ := (inv.endpoint.refined.attempts.processes i q active.2).child _ child
  obtain ⟨prior,suffix,split⟩ := List.append_of_mem member
  obtain ⟨fd,window⟩ := readForkWindow input proj old split seen pid nr res
  have quiet k (lt : k < h.length) := Proof.Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt lt)
  obtain ⟨_,_,noWait,noFork,_⟩ := Proof.Launch.attempt_fork_window installed (history h)
    inv.endpoint.monitor quiet active.2 split seen pid nr res (by omega)
  obtain ⟨l,atRead,t,where_,length,read,skipped⟩ := lastReadPosition last
  have same : atRead = z := Option.some.inj (by simpa [where_,← length] using atZ)
  subst atRead
  obtain ⟨k,lt,wait,call,atWait,waited,who,num,_,result⟩ := old.readsAfterWait j chunk
    (sink ▸ List.mem_of_getLast? last)
  have bound : prior.length < k := by
    by_cases small : k < prior.length
    · rw [split,List.getElem?_append_left small] at atWait
      exact (noWait wait (List.mem_of_getElem? atWait) call _ waited who num result).elim
    · by_cases eq : prior.length = k
      · have same : fork = wait := Option.some.inj (by simpa [split,← eq] using atWait)
        subst wait
        cases Option.some.inj (seen.symm.trans waited)
        omega
      · omega
  obtain ⟨between,_,ss⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReaderKey
    ProvableZdr.Gate.Proof.Sub.PostForkAttempts.orderedCuts) (split.symm.trans where_) (by omega)
  let stem := ((h.take (q.beginAt+1) ++ prior) ++ [fork])
  let pre := stem ++ between
  obtain ⟨cut,qz,activeZ,_,_⟩ := window between z t ss
  change h = pre ++ z :: t at cut
  obtain ⟨_,_,source,after⟩ := cutInv inv cut
  have gone := countedGone source after activeZ read
  change outstandingChild (pre ++ [z]) = none at gone
  have hist : h = (pre ++ [z]) ++ t := by simpa using cut
  refine Cleanup.reached_observation_across (fun s => Llama2c.pipeBytes s id) (hist ▸ inv.reached) ?_
  intro y hy
  obtain ⟨past,tail,part⟩ := List.append_of_mem hy
  let front := between ++ z :: past
  have sy : suffix = front ++ y :: tail := by simpa [front,part,List.append_assoc] using ss
  obtain ⟨cutY,qy,actY,childY,slotY,present⟩ := window front y tail sy
  obtain ⟨_,_,invY,invY'⟩ := cutInv inv cutY
  have step := (CallSetup.last_segment (e := y) (cutY ▸ inv.reached)).1
  have noneY := ChildAssembly.AliveCleanupProof.none_stays past (pre ++ [z]) (fun x hx =>
    noFork x (by rw [ss,part]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))) gone
  have end_ : stem ++ front = (pre ++ [z]) ++ past := by simp [pre,front,List.append_assoc]
  exact skippedAfterFork invY invY' step actY childY slotY present (.inl (end_ ▸ noneY)) (skipped y hy)

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
