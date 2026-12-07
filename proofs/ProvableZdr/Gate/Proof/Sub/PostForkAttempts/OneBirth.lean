import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.PipeLog
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReadPipes

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser Pid1OpenSites

/-- Snapshots on both sides of the selected edge of a reached history. -/
theorem cutInv {h s w pre e tail} (inv : Invariant installed h s w) (cut : h = pre ++ e :: tail) :
    ∃ a b, Invariant installed pre e.before a ∧ Invariant installed (pre ++ [e]) e.after b := by
  subst h
  have atE : (pre ++ e :: tail)[pre.length]? = some e := by simp
  obtain ⟨a,before⟩ := inv.prefix pre.length e atE
  obtain ⟨b,after⟩ := ChildReadEnds.invariant_after inv atE
  exact ⟨a,b,by simpa using before,by simpa [List.take_append,List.take_of_length_le (Nat.le_succ _)] using after⟩

/-- The new pipe occupies the next slot of this attempt when the allocation lies in its window. -/
theorem allocationInAttempt {h s w pre e tail i q c pipe} (inv : Invariant installed h s w)
    (active : Launch.Active h i q) (cut : h = pre ++ e :: tail) (inside : q.beginAt < pre.length)
    (seen : e.call = some c) (pid : c.tid = pid1) (created : createdPipe e c = some pipe) :
    ∃ before after, (monAt installed pre).attempts[i]? = some before ∧
      (monAt installed (pre ++ [e])).attempts[i]? = some after ∧ after.pipes = before.pipes.push pipe := by
  obtain ⟨_,_,before,after⟩ := cutInv inv cut
  have step := (CallSetup.last_segment (e := e) (cut ▸ inv.reached)).1
  obtain ⟨j,x,y,on,row,push⟩ := pipeLogPush before after step seen pid created
  have finish := ((ReadParts.strictWindow_of_invariant inv).win.open_iff i q active.2).2 active.1
  have quiet k (lt : k < h.length) := Proof.Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt lt)
  have bound : pre.length ≤ h.length := by simp [cut]
  have atI := ((Proof.Launch.attempt_birth_and_active installed h inv.endpoint.monitor quiet active.2).2.2.2
    pre.length inside bound (by rw [finish]; simp)).1
  rw [cut,List.take_left] at atI
  cases Option.some.inj (on.1.symm.trans atI)
  exact ⟨x,y,on.2,row,push⟩

/-- While an attempt that successfully forked remains active, two different allocations in
its window cannot have created the same pipe. Each push survives in the three distinct slots. -/
theorem noSecondBirth {h s w pre e mid z tail i q tid c c' pipe} (inv : Invariant installed h s w)
    (active : Launch.Active h i q) (child : q.child = some tid) (inside : q.beginAt < pre.length)
    (cut : h = pre ++ e :: (mid ++ z :: tail)) (seen : e.call = some c) (pid : c.tid = pid1)
    (created : createdPipe e c = some pipe) (seen' : z.call = some c') (pid' : c'.tid = pid1)
    (created' : createdPipe z c' = some pipe) : False := by
  let p := (pre ++ [e]) ++ mid
  have later : h = p ++ z :: tail := by simp [p,cut]
  have longer : q.beginAt < p.length := by simp [p]; omega
  obtain ⟨first,next,_,nextAt,inserted⟩ := allocationInAttempt inv active cut inside seen pid created
  obtain ⟨second,last,secondAt,lastAt,inserted'⟩ := allocationInAttempt inv active later longer seen' pid' created'
  obtain ⟨_,_,atZ,_⟩ := cutInv inv later
  obtain ⟨second',row,was⟩ := pipeLogPrefix (pre := pre ++ [e]) (tail := mid) atZ nextAt
  cases Option.some.inj (secondAt.symm.trans row)
  have final : Invariant installed ((p ++ [z]) ++ tail) s w := by simpa [later] using inv
  obtain ⟨q',qAt,«ends»⟩ := pipeLogPrefix final lastAt
  have qAt' : (monAt installed h).attempts[i]? = some q' := by simpa [later] using qAt
  cases Option.some.inj (active.2.symm.trans qAt')
  obtain ⟨i0,o,m,shape,io,mi,mo⟩ := readPipeSnapshot inv active child
  have distinct : q.pipes.toList.Nodup := by rw [shape]; simp [io,Ne.symm mi,Ne.symm mo]
  have distinct' : last.pipes.toList.Nodup := List.Pairwise.sublist ends.sublist distinct
  rw [inserted',Array.toList_push] at distinct'
  have prev : pipe ∈ second.pipes.toList := was.subset (by simp [inserted])
  exact (List.Pairwise.rel_of_mem_append distinct' prev (by simp)) rfl

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
