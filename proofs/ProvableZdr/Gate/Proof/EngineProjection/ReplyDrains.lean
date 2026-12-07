import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Observer
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.KernelEffects
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.EmitAttempts
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotWrap
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitingSinkProof

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Extra.EngineReplay Sub.ChildAssembly.EmitAttemptsProof

/-- A collecting wait in the current attempt clears its child index. The same attempt
cannot have another successful fork to restore that index. -/
private theorem noCollectingWait {h s w i q tid x c} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (active : (monAt installed h).active = some i)
    (row : (monAt installed h).attempts[i]? = some q) (child : q.child = some tid)
    (live : outstandingChild h = some tid) (mem : x ∈ attemptEdges (history h) q)
    (call : x.call = some c) (parent : c.tid = pid1) (nr : c.nr = 61)
    (arg : c.args.arg1 = BitVec.ofNat 64 tid.val) (result : c.result = some (Int.ofNat tid.val)) : False := by
  have quiet := fun k (hk : k < h.length) => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  have open_ := ((Launch.strictWindowInv_monAt installed h quiet).win.open_iff i q row).mpr active
  obtain ⟨pos,_,fork,fmem,fc,fcall,fparent,fnr,fresult⟩ := (inv.endpoint.refined.attempts.processes i q row).child tid child
  obtain ⟨prior,suffix,window⟩ := List.append_of_mem fmem
  obtain ⟨_,_,noWait,noFork,_⟩ := Launch.attempt_fork_window installed (history h)
    inv.endpoint.monitor quiet row window fcall fparent fnr fresult (by omega)
  rw [window] at mem
  rcases List.mem_append.mp mem with early | late
  · exact noWait x early c _ call parent nr result
  rcases List.mem_cons.mp late with rfl | inside
  · cases Option.some.inj (fcall.symm.trans call)
    omega
  obtain ⟨left,right,cut⟩ := List.append_of_mem inside
  let front := (h.take (q.beginAt + 1) ++ prior) ++ fork :: left
  have whole : h.take (q.beginAt+1) ++ attemptEdges (history h) q = h := by
    simp only [attemptEdges,open_,Option.getD_none]
    rw [List.take_of_length_le (l := h) (i := h.length+1) (by omega)]
    exact List.take_append_drop _ _
  have split : h = front ++ x :: right := by
    apply whole.symm.trans
    rw [window,cut]
    simp [front,List.append_assoc]
  have later : ∀ y ∈ x :: right, ∀ c' n, y.call = some c' → c'.tid = pid1 →
      c'.nr = 57 → c'.result = some n → False :=
    fun y hit => noFork y (by rw [cut]; exact List.mem_append_right _ hit)
  have before := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitingSinkProof
    ProvableZdr.Gate.Proof.Extra.EngineReplay.outstanding_back) (x :: right) front (split ▸ live) later
  have afterward := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitingSinkProof
    ProvableZdr.Gate.Proof.Extra.EngineReplay.outstanding_back) right (front ++ [x])
    (by simpa [List.append_assoc] using (show outstandingChild (front ++ x :: right) = some tid from split ▸ live))
    (fun y hit => later y (List.mem_cons_of_mem _ hit))
  obtain ⟨task,entry,found,carry,number,args,_⟩ := Sub.MTruncate.pid1_record_entry call parent
  obtain ⟨_,_,_,_,regs⟩ := Sub.MTruncate.entry_row (src.past split).1.1 found carry
  have options : c.args.arg3 = 0 := args ▸ (regs.wait (number.symm.trans nr)).1
  simp [outstandingChild_snoc,before,childAfter,call,parent,nr,result,arg,options] at afterward

/-- A reply from a task already in its exit work cannot start a new deadline cut.
The delivery test in the observer requires a live source task. -/
private theorem cutExiting {s u : KernelState} {answers es tid task} (edges : List Edge)
    (other : tid ≠ pid1) (current : s.external.current = some tid)
    (found : s.external.task? tid = some task) (dead : task.exitWork ≠ none) :
    deadlinePrefix tid (edges ++ [⟨s,.reply answers,u,es⟩]) = deadlinePrefix tid edges := by
  let e := Edge.mk s (.reply answers) u es
  unfold deadlinePrefix
  apply (privconst% ProvableZdr.Gate.Proof.Successor ProvableZdr.Gate.Proof.Successor.cut_append)
  · change (!e.call.any _) = true
    cases seen : e.call with
    | none => rfl
    | some c =>
      have owner : c.tid = tid := Option.some.inj ((call_actor seen).symm.trans current)
      simp [owner,other]
  · change (!(((s.external.task? tid).any (fun t => t.exitWork.isNone) && _) && _)) = true
    cases work : task.exitWork with
    | none => exact (dead work).elim
    | some w => simp [found,work]

private theorem noExecExiting {s u : KernelState} {answers es tid task}
    (current : s.external.current = some tid)
    (found : s.external.task? tid = some task) (dead : task.exitWork ≠ none) :
    executed ⟨s,.reply answers,u,es⟩ tid = false := by
  have notExec : task.phase ≠ .exec := by
    rintro phase
    exact dead (by simp [Task.exitWork,phase])
  have pending : s.external.pendingSyscall? tid = none := by
    cases hit : s.external.pendingSyscall? tid with
    | none => rfl
    | some call =>
      obtain ⟨row,phase,_⟩ := Contracts.Attempt.ref_task call
      cases Option.some.inj (row.symm.trans found)
      exact (dead (by simp [Task.exitWork,phase])).elim
  simp [executed,current,found,notExec,pending,Id.run,pure]

/-- The live child has not been collected, so its attempt has no earlier output
reads. An already exiting task cannot create a new projection on this reply. -/
theorem replyDrains {h s w answers u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (turn : engineTurn s (.reply answers) = true)
    (step : Engine.step P s (.reply answers) = .next u es)
    (same : (monitor installed (history (h ++ [⟨s,.reply answers,u,es⟩]))).attempts =
      (monitor installed (history h)).attempts) :
    Sub.PhaseWindows.ChildDrains installed (history (h ++ [⟨s,.reply answers,u,es⟩])) := by
  obtain ⟨tid,a,qa,act,other,active,rowA,childA⟩ := activeOfTurn inv turn
  obtain ⟨task,found⟩ := Sub.ExecIsolation.actor_task src.machine act step
  change s.external.current = some tid at act
  have engine : childExecutable s tid = some 4 := by
    simpa [engineTurn,actor,act,other,childExecutable] using turn
  have outstanding : outstandingChild h = some tid :=
    ((inv.endpoint.refined.lifetime.domain.task tid
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))).resolve_left other).symm
  have notPid1 := fun c (hit : (Edge.mk s (.reply answers) u es).call = some c) => childCaller turn hit
  have quiet : ∀ k < (history h).edges.length,
      Launch.Send82Quiet (monAt installed ((history h).edges.take k)) :=
    fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  have windows := Launch.strictWindowInv_monAt installed h quiet
  have old := inv.endpoint.refined.attempts
  have rows : ∀ (i : Nat) q, (monitor installed (history h)).attempts[i]? = some q → ∀ run,
      childProjection (history (h ++ [⟨s, .reply answers, u, es⟩])) q = some run →
      (∃ reader, AttemptDrain (history (h ++ [⟨s, .reply answers, u, es⟩])) q run reader) ∧
      (q.drained = true → ∃ reader,
        OutputReader (history (h ++ [⟨s, .reply answers, u, es⟩])) q run.sink reader ∧
        ∀ x, beforeChild (history (h ++ [⟨s, .reply answers, u, es⟩])) q run.tid x → x.actor = some pid1 →
          BeforeWait x run.sink reader) := by
    intro i q row run proj
    by_cases isActive : i = a
    · subst isActive
      obtain rfl : q = qa := Option.some.inj (row.symm.trans rowA)
      have open_ : q.finishAt = none := (windows.win.open_iff _ _ row).mpr active
      have begun : q.beginAt < h.length := (windows.lt _ _ row).1
      have window : attemptEdges (history (h ++ [⟨s, .reply answers, u, es⟩])) q =
          attemptEdges (history h) q ++ [⟨s, .reply answers, u, es⟩] :=
        Extra.EngineReplay.window_snoc open_ open_ rfl begun
      obtain ⟨childR, p0, p1⟩ := proj_fields proj
      cases prior : childProjection (history h) q with
      | some run0 =>
        obtain ⟨reader, drain0⟩ := old.drain i q row run0 prior
        obtain ⟨child0, _, sink0⟩ := proj_fields prior
        have tid0 : run0.tid = tid := Option.some.inj (child0.symm.trans childA)
        have sinkEq : run.sink = run0.sink := Option.some.inj (p1.symm.trans sink0)
        have empty : drainReads (history h) q reader run0.sink = [] := by
          cases reads : drainReads (history h) q reader run0.sink with
          | nil => rfl
          | cons r rest =>
            exfalso
            obtain ⟨k, _, x, c, pos, call, who, nr, arg, res⟩ :=
              drain0.readsAfterWait r.1 r.2 (by rw [reads]; exact List.mem_cons_self ..)
            rw [tid0] at arg res
            exact noCollectingWait inv src active row childA outstanding (List.mem_of_getElem? pos) call who nr arg res
        refine ⟨⟨reader, carry_unread drain0 window (noRead_of notPid1 _ _) sinkEq empty⟩, ?_⟩
        intro drained
        obtain ⟨j, last⟩ := drain0.eof drained
        rw [empty] at last
        cases last
      | none =>
        have uncutOld : deadlinePrefix tid (attemptEdges (history h) q) = none := by
          cases cut : deadlinePrefix tid (attemptEdges (history h) q) with
          | none => rfl
          | some _ =>
            obtain ⟨_,again,_⟩ := Contracts.Attempt.childProjection_some childA p0 p1
              (.inl (by rw [cut]; rfl))
            rw [prior] at again
            cases again
        have dead : task.exitWork ≠ none := by
          intro live
          obtain ⟨j,q0,oldRun,joint,rec,active0,_,_⟩ :=
            activeAttempt src.extra.replay other found live engine
          cases Option.some.inj (active0.symm.trans active)
          cases Option.some.inj (rec.attempt.symm.trans row)
          have projected := rec.projection
          rw [prior] at projected
          cases projected
        have newCut : deadlinePrefix tid (attemptEdges (history (h ++ [⟨s,.reply answers,u,es⟩])) q) = none := by
          rw [window,cutExiting _ other act found dead,uncutOld]
        obtain ⟨x,member,ran⟩ := exec_of_uncut proj childA newCut
        rw [window] at member
        rcases List.mem_append.mp member with early | last
        · obtain ⟨_,again,_⟩ := Contracts.Attempt.childProjection_some childA p0 p1 (.inr ⟨x,early,ran⟩)
          rw [prior] at again
          cases again
        · obtain rfl := List.mem_singleton.mp last
          rw [noExecExiting act found dead] at ran
          cases ran
    · have closed : q.finishAt ≠ none := fun none_ =>
        isActive (Option.some.inj (((windows.win.open_iff _ _ row).mp none_).symm.trans active))
      obtain ⟨f, fin⟩ := Option.ne_none_iff_exists'.mp closed
      have lt : f < h.length := (windows.lt _ _ row).2 f fin
      have edges : attemptEdges (history (h ++ [⟨s, .reply answers, u, es⟩])) q = attemptEdges (history h) q := by
        simp only [attemptEdges, fin, Option.getD_some, List.take_append_of_le_length lt]
      have prior : childProjection (history h) q = some run :=
        (Extra.EngineReplay.projection_closed fin lt).symm.trans proj
      refine ⟨?_, fun drained => ?_⟩
      · obtain ⟨reader, drain0⟩ := old.drain i q row run prior
        exact ⟨reader, Sub.ParkedPid1.attemptDrain_of_edges edges drain0⟩
      · obtain ⟨reader, origin, waits⟩ := old.beforeWaitDrained i q row drained run prior
        refine ⟨reader, Sub.ParkedPid1.outputReader_of_edges edges origin, fun x before pid => ?_⟩
        have same : beforeChild (history (h ++ [⟨s, .reply answers, u, es⟩])) q run.tid x ↔
            beforeChild (history h) q run.tid x := by
          unfold beforeChild
          rw [edges]
        exact waits x (same.mp before) pid
  refine ⟨fun i q pos run proj => ?_, fun i q pos drained run proj => ?_⟩
  · rw [same] at pos
    exact (rows i q pos run proj).1
  · rw [same] at pos
    exact (rows i q pos run proj).2 drained


end ProvableZdr.Gate.Proof.EngineProjectionCases
