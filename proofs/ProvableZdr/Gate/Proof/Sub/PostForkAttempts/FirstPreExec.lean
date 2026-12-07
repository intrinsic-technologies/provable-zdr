import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ColdQueue
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.DeadlineSend

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser Pid1OpenSites.Launch

private theorem noExecInCut {tr q run} (proj : childProjection tr q = some run) (preExec : run.jointStart = none) :
    ∀ x ∈ (deadlinePrefix run.tid (attemptEdges tr q)).getD (attemptEdges tr q), executed x run.tid = false := by
  have child := projectionTid proj
  have sink := projectionSink proj
  cases src : q.pipes[0]? with
  | none => simp [childProjection,child,src] at proj
  | some _ =>
    unfold childProjection at proj
    simp only [child,src,sink,Option.bind_eq_bind,Option.bind_some] at proj
    split at proj
    · rename_i eq
      have full := List.takeWhile_append_dropWhile (p := fun x => !executed x run.tid)
        (l := (deadlinePrefix run.tid (attemptEdges tr q)).getD (attemptEdges tr q))
      rw [eq,List.append_nil] at full
      intro x hx
      have ok := (List.all_eq_true.mp (List.all_takeWhile (p := fun x => !executed x run.tid))) x (full ▸ hx)
      simpa using ok
    · have joint := congrArg ChildRun.jointStart (Option.some.inj proj)
      rw [preExec] at joint; contradiction

theorem windowAtFork {h s w q qz i prior f suffix l z t}
    (inv : Invariant installed h s w) (active : Active h i q)
    (split : attemptEdges (history h) q = prior ++ f :: suffix) (part : suffix = l ++ z :: t)
    {pre} (cut : h = pre ++ z :: t) (here : Active pre i qz) :
    attemptEdges (history pre) qz = (prior ++ [f]) ++ l := by
  have win := (activeWindowAt inv cut active here).2
  have eq : (((prior ++ [f]) ++ l) ++ z :: t) = attemptEdges (history pre) qz ++ z :: t := by
    simpa [split,part,List.append_assoc] using win
  exact (List.append_cancel_right eq).symm

private theorem emptyAlong {start final id xs} (path : CallSetup.DispatcherPath start xs final)
    (first : Llama2c.pipeBytes start id = []) (keep : ∀ y ∈ xs, Llama2c.pipeBytes y.before id = [] →
      Llama2c.pipeBytes y.after id = []) : Llama2c.pipeBytes final id = [] := by
  induction path with
  | nil => exact first
  | cons _ _ _ ih => exact ih (keep _ List.mem_cons_self first) (fun y hy => keep y (List.mem_cons_of_mem _ hy))

/-- If the deadline arrived before exec, no engine can fill the attempt's
output pipe before the send or after the observer has frozen. -/
theorem firstPreExec {h w e i q c n id bs run r}
    (input : OutputInput h w e i q c n id bs) (proj : childProjection (history h) q = some run)
    (old : AttemptDrain (history h) q run r) (preExec : run.jointStart = none) :
    Llama2c.pipeBytes e.before id = cutQueue run := by
  have inv := input.invariant
  have active := input.cs.active
  have child := projectionTid proj
  obtain ⟨lo,_,fork,member,f,seen,pid,nr,res⟩ := (inv.endpoint.refined.attempts.processes i q active.2).child _ child
  obtain ⟨prior,suffix,split⟩ := List.append_of_mem member
  obtain ⟨fd,window⟩ := readForkWindow input proj old split seen pid nr res
  obtain ⟨hidden,frozen⟩ := forkPrefixSearch inv active child split seen pid nr res
  cases bounded : deadlinePrefix run.tid suffix with
  | none =>
    rw [bounded,Option.map_none] at frozen
    have yes := uncutStarted proj frozen
    simp [preExec] at yes
  | some cut =>
    obtain ⟨send,rest,part,_,later⟩ := deadlineSend input proj old split seen pid nr res bounded
    let front := prior ++ [fork]
    have obs : deadlinePrefix run.tid (attemptEdges (history h) q) = some (front ++ cut) := by simpa [front,bounded] using frozen
    have quiet := noExecInCut proj preExec
    rw [obs,Option.getD_some] at quiet
    obtain ⟨base,extra,hist,baseAt,rfl,none_⟩ := KfSigkill.site inv active.2 split seen pid nr res (by omega)
    have mq k (lt : k < h.length) := Proof.Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt lt)
    have fresh := KfSigkill.output_birth (tr := history h)
      ((privconst% ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReadPipes ProvableZdr.Gate.Proof.Sub.PostForkAttempts.trackAfter) inv hist)
      none_ inv.endpoint.monitor mq active.2 split rfl baseAt hist seen pid nr res (by omega) input.sink
      (by rw [part]; simp; omega)
    have finish := ((ReadParts.strictWindow_of_invariant inv).win.open_iff i q active.2).2 active.1
    have whole : h = (base ++ prior) ++ fork :: suffix := by simpa [finish,List.append_assoc] using (show h = base ++ prior ++ fork :: (suffix ++ []) from by
      simpa only [finish,Option.getD_none,List.drop_eq_nil_of_le (Nat.le_succ h.length)] using hist)
    rw [cutQueue,preExec]
    refine emptyAlong (CallSetup.last_segment (e := fork) (whole ▸ inv.reached)).2 fresh ?_
    intro y mem before
    obtain ⟨l,t,where_⟩ := List.append_of_mem mem
    obtain ⟨hy,qy,ay,cy,_⟩ := window l y t where_
    obtain ⟨_,_,src,dst⟩ := cutInv inv hy
    have step := (CallSetup.last_segment (e := y) (hy ▸ inv.reached)).1
    have pipes := forkChannelsAt inv active child split seen pid nr res where_ ay
    have atY := windowAtFork inv active split where_ hy ay
    apply coldQueueEmpty src dst ay cy (pipes ▸ input.sink) step _ before
    apply noAwakeAt src ay cy
    rw [atY]
    by_cases short : l.length ≤ cut.length
    · have take : l = cut.take l.length := by
        have eq := congrArg (List.take l.length) (where_.symm.trans part)
        simpa [List.take_append_of_le_length short] using eq
      exact .inr (fun x hx => quiet x (List.mem_append.mp hx |>.elim (List.mem_append_left cut)
        (fun m => List.mem_append_right _ (List.mem_of_mem_take (take ▸ m)))))
    · obtain ⟨more,lEq,_⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReaderKey
        ProvableZdr.Gate.Proof.Sub.PostForkAttempts.orderedCuts) (part.symm.trans where_) (by omega)
      exact .inl (by rw [lEq,later]; simp)

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
