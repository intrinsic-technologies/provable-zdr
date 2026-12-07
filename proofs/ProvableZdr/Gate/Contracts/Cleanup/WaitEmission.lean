import ProvableZdr.Gate.Contracts.Cleanup.Calls
import ProvableZdr.Gate.Contracts.Attempt.Private

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser
expose_eqn ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep as requestStepEq
expose_eqn ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt as modifyAttemptEq
expose_eqn ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed as feedEq

set_option quotPrecheck false
local notation "UpdateAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "FeedInput" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "ObserveRequest" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep

/-- A negative PID-1 wait records failure for the active attempt and applies
the reference wait-error transition, including when no bytes were emitted. -/
theorem observe_cleanup_wait_error {m : Model} {a : Monitor} {e : Edge} {args n i q}
    (live : a.active = some i) (row : a.attempts[i]? = some q)
    (stream : e.events.filterMap m.vsock.output = []) (nsm : m.nsm.observe e = ([],[]))
    (seen : e.call = some ⟨pid1,61,args,some n⟩) (failure : n < 0) :
    observe m a e =
      {a with
        session := step a.session .waitError
        attempts := a.attempts.modify i (fun x => {x with waitFailed := true})} := by
  have dispatch : ObserveRequest a q e ⟨pid1,61,args,some n⟩ n =
      FeedInput (UpdateAttempt a (fun x => {x with waitFailed := true})) .waitError := by
    simp [requestStepEq,failure]
  have active : (UpdateAttempt a (fun x => {x with waitFailed := true})).active = some i := by
    simp [modifyAttemptEq,live]
  have applied : FeedInput (UpdateAttempt a (fun x => {x with waitFailed := true})) .waitError =
      {a with
        session := step a.session .waitError
        attempts := a.attempts.modify i (fun x => {x with waitFailed := true})} := by
    simp only [feedEq,Id.run,pure]
    repeat' split
    all_goals first | rfl | simp_all [modifyAttemptEq]
  have routed : observe m a e = ObserveRequest a q e ⟨pid1,61,args,some n⟩ n := by
    simp [observe,seen,stream,nsm,live,row,Id.run,bind,pure,forIn] <;>
      first | rfl | (split <;> rfl)
  exact routed.trans (dispatch.trans applied)

/-- A successful exact-child wait also changes the active row. The monitor
reads the status from the successor's copyout buffer. -/
theorem observe_cleanup_wait_success {m : Model} {a : Monitor} {e : Edge}
    {args : Syscalls.RawArguments} {i : Nat} {q : Attempt} {tid : Tid} {status : ByteArray}
    (live : a.active = some i) (row : a.attempts[i]? = some q) (child : q.child = some tid)
    (stream : e.events.filterMap m.vsock.output = []) (nsm : m.nsm.observe e = ([],[]))
    (seen : e.call = some ⟨pid1,61,args,some (Int.ofNat tid.val)⟩)
    (target : args.arg1 = BitVec.ofNat 64 tid.val) (flags : args.arg3 = 0)
    (copied : memory e.after pid1 args.arg2.toNat 4 = some status) :
    observe m a e = {a with attempts := a.attempts.modify i fun x =>
      {x with waited := some (UInt32.ofNat (little status))}} := by
  have dispatch : ObserveRequest a q e ⟨pid1,61,args,some (Int.ofNat tid.val)⟩ (Int.ofNat tid.val) =
      {a with attempts := a.attempts.modify i fun x => {x with waited := some (UInt32.ofNat (little status))}} := by
    simp [requestStepEq,child,target,flags,copied,modifyAttemptEq,live,Id.run,pure]
    intro negative
    omega
  have routed : observe m a e = ObserveRequest a q e ⟨pid1,61,args,some (Int.ofNat tid.val)⟩ (Int.ofNat tid.val) := by
    simp [observe,seen,stream,nsm,live,row,Id.run,bind,pure,forIn] <;> first | rfl | (split <;> rfl)
  exact routed.trans dispatch

/-- The source kill cut identifies the active row and the child's actual parent.
A terminal kill records the returned value and feeds the fatal input. -/
theorem observe_cleanup_kill_return {h s w d u es args n}
    (inv : Invariant installed h s w) (seen : (Edge.mk s d u es).call = some ⟨pid1,62,args,some n⟩)
    (stream : es.filterMap installed.vsock.output = []) (nsm : installed.nsm.observe ⟨s,d,u,es⟩ = ([],[])) :
    let a := monAt installed h
    ∃ i q, a.active = some i ∧ a.attempts[i]? = some q ∧
      observe installed a ⟨s,d,u,es⟩ =
        if q.cleanupNeeded then
          {a with
            session := step a.session .fatal
            terminalKill := true
            attempts := a.attempts.modify i (fun x => {x with kill := some n, cleanupKilled := true})}
        else {a with attempts := a.attempts.modify i (fun x => {x with kill := some n})} := by
  let a := monAt installed h
  let e := Edge.mk s d u es
  obtain ⟨⟨i,q,tid,live,row,eligible,child,_,_,arg,_,p,group,parent⟩,sig⟩ :=
    observed_cleanup_kill inv seen rfl rfl
  change a.active = some i at live
  change a.attempts[i]? = some q at row
  obtain ⟨noKill,noWait,noFail,go⟩ := eligible
  change args.arg1 = _ at arg
  change args.arg2 = 9 at sig
  have armed : (q.killSleep || q.cleanupNeeded) = true := by
    rcases go with needed | ⟨sleep,_⟩ <;> simp [*]
  have lt := (Array.getElem?_eq_some_iff.mp row).1
  refine ⟨i,q,live,row,?_⟩
  change e.events.filterMap installed.vsock.output = [] at stream
  change e.call = _ at seen
  change installed.nsm.observe e = _ at nsm
  change e.before.external.process? tid.toProcessId = some p at group
  have dispatch : observe installed a e = ObserveRequest a q e ⟨pid1,62,args,some n⟩ n := by
    simp [observe,stream,nsm,seen,live,row,child,group,parent,arg,sig,noKill,noWait,noFail,armed,
      Nat.not_le.mpr lt] <;> first | rfl | (split <;> rfl)
  change observe installed a e =
    (if q.cleanupNeeded then {a with
      session := step a.session .fatal
      terminalKill := true
      attempts := a.attempts.modify i (fun x => {x with kill := some n, cleanupKilled := true})}
     else {a with attempts := a.attempts.modify i (fun x => {x with kill := some n})})
  rw [dispatch]
  by_cases needed : q.cleanupNeeded = true
  · simp [requestStepEq,child,arg,sig,noKill,noWait,noFail,needed,modifyAttemptEq,live]
    simp only [feedEq,Id.run,pure]
    repeat' split
    all_goals first | rfl | simp_all
  · obtain impossible | ⟨sleep,keys,idx,deadline,collect⟩ := go
    · contradiction
    · change a.session.phase = _ at collect
      simp [requestStepEq,child,arg,sig,noKill,noWait,noFail,needed,collect,sleep,modifyAttemptEq,live]

end ProvableZdr.Gate.Proof.Cleanup
