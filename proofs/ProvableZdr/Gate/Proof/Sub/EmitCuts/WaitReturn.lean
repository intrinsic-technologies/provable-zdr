import ProvableZdr.Gate.Proof.Sub.EmitCuts.WaitStorage
import ProvableZdr.Gate.Proof.Sub.EmitCuts.HandlerCases
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotSource

namespace ProvableZdr.Gate.Proof.Cleanup.C1
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.EmitCuts

/-- A wait without a result can only retain the monitor when there is an active
attempt. The wait's provenance supplies the active row. -/
private theorem waitResult {h s w d u es c i q}
    (inv : Invariant installed h s w) (step : Engine.step P s d = .next u es)
    (emit : Emitting h s d) (issued : IssuedCall h ⟨s,d,u,es⟩ c) (nr : c.nr = 61)
    (active : (monAt installed h).active = some i) (row : (monAt installed h).attempts[i]? = some q)
    (log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests) : ∃ n, c.result = some n := by
  let e : Edge := ⟨s,d,u,es⟩
  have empty : es = [] := by
    rcases issued.packet with ⟨_, rfl, _⟩ | ⟨_,_,entry,_,rfl,found,ph,_,_,_,num,_⟩
    · obtain ⟨r,ran,done_⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step issued.observed issued.parent
      rw [nr] at ran
      exact Contracts.Reply.wait_reply_events inv ran done_
    · obtain ⟨_,_,_,rfl⟩ := inv.sourceFacts.extra.stop.child_of_blocked_wait4 found ph
        (BitVec.eq_of_toNat_eq (num.symm.trans nr))
      exact (Sub.HandlerWalks.child_retry_quiet inv found ph step).1
  cases res : c.result with
  | some n => exact ⟨_,rfl⟩
  | none =>
    exfalso
    rw [Emitting,step] at emit
    apply emit
    have ns := nsm_silent (e := e) log
    have actor : e.actor = some pid1 := (Files.actor_of_call issued.observed).trans (congrArg some issued.parent)
    have call : e.call = some c := issued.observed
    have events : e.events = [] := empty
    have rx : rxAt installed (h ++ [e]) = rxAt installed h := by
      simp [rxAt,received,List.filterMap_append,call,issued.parent,nr,ns,actor,events,
        bind,Option.bind,guard,failure,Alternative.failure]
    have hist : socketHistory installed (history (h ++ [e])) = socketHistory installed (history h) := by
      simp [socketHistory,List.foldl_append,call,nr,events,Id.run]
      rfl
    have stream : e.events.filterMap installed.vsock.output = [] := by rw [events]; rfl
    have observed : observe installed (monAt installed h) e = monAt installed h := by
      simp [observe,stream,ns,call,issued.parent,nr,active,row,res,Id.run,bind,pure,forIn]
    have snoc : monAt installed (h ++ [e]) =
        {observe installed (monAt installed h) e with pos := (monAt installed h).pos + 1} := by
      simp [monAt,monitor,List.foldl_append]
    rw [observed] at snoc
    exact ⟨by simp [empty],ns,rx,hist,snoc⟩

theorem waitChildReturn : WaitChildReturn := by
  intro h s w d u es c inv mi target site step emit issued nr
  let e : Edge := ⟨s,d,u,es⟩
  obtain ⟨stream, log⟩ := childReturnSilence inv mi target site step emit issued (by simp [nr])
  have saved : ∃ task entry, s.external.task? pid1 = some task ∧
      Sub.Pid1OpenSites.Launch.Saved task.phase entry ∧ (Engine.syscallNumber entry.context).toNat = 61 ∧
      c.args = Engine.syscallArguments entry.context := by
    rcases issued.packet with ⟨a,rfl,_⟩ | ⟨_,t,en,wt,_,found,ph,_,_,_,num,args⟩
    · obtain ⟨p,_,num,args,_⟩ := Contracts.Attempt.call_reply (e := ⟨s,.reply a,u,es⟩) rfl issued.observed
      obtain ⟨found,phase,_⟩ := Contracts.Attempt.ref_task p
      exact ⟨_,_,issued.parent ▸ found,.inl phase,num.symm.trans nr,args⟩
    · exact ⟨_,_,found,.inr ⟨wt,ph⟩,num.symm.trans nr,args⟩
  obtain ⟨t,en,found,ph,num,args⟩ := saved
  obtain ⟨i,q,tid,active,child,arg1,arg3⟩ := waitOperands inv mi found ph num
  obtain ⟨n,result⟩ := waitResult inv step emit issued nr active.1 active.2 log
  have recorded : e.call = some ⟨pid1,61,c.args,some n⟩ := by
    rw [show e.call = some c from issued.observed]
    have who := issued.parent
    cases c
    simp_all only
  by_cases negative : n < 0
  · exact .waitError recorded negative active.1 active.2 child stream log
  · have limits := (inv.endpoint.refined.attempts.processes i q active.2).child tid child
    have value := Sub.MTruncate.wait_exact_result_at (e := e) inv mi inv.sourceFacts.extra.stop
      (Sub.MTruncate.noStaleWait_of_source inv inv.sourceFacts) step issued.observed issued.parent nr
      (args ▸ arg1) (args ▸ arg3) limits.1 limits.2.1 result (by omega)
    obtain ⟨parent, present,_⟩ := target.pid1.pid1Process.task
    obtain ⟨bs,copy⟩ := Sub.HandlerWalks.wait_status_memory
      (waitStorage inv mi step issued.observed issued.parent nr).1 present (waitStatusBound inv mi found ph num)
    exact .collected (value ▸ recorded) active.1 active.2 child (args ▸ arg1) (args ▸ arg3)
      (args ▸ copy) stream log

end ProvableZdr.Gate.Proof.Cleanup.C1
