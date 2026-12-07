import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillWakeMonitor
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillSleepFrame

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Contracts.Attempt Sub.SealSite

set_option quotPrecheck false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "Modify" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt

open Lean in
local macro "obsFn%" n:ident : term =>
  pure (mkIdent (mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation (`ProvableZdr.Spec.Gate ++ n.getId)))

/-- Copy of `Sub.Pid1OpenSites.Launch.modifyAttempt_active` (`Launch.Observe` reaches
`HistoryInduction` through `Launch.Effect`). -/
private theorem modifyAttempt_active {a : Monitor} {i : Nat} (f : Attempt → Attempt)
    (active : a.active = some i) :
    (obsFn% modifyAttempt) a f = {a with attempts := a.attempts.modify i f} := by
  rw [obsFn% modifyAttempt.eq_def, active]

/-- Copy of `Sub.Pid1OpenSites.Launch.feed_active`. -/
private theorem feed_active {a : Monitor} {i : Nat} {input : Input} (active : a.active = some i)
    (other : ∀ complete, input ≠ .sent complete) :
    (obsFn% feed) a input = {a with session := step a.session input} := by
  rw [obsFn% feed.eq_def]
  simp only [Id.run, pure, active, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
  split <;> split <;> rfl

def NeedsCleanup (a : Monitor) : Prop := ∃ i q, a.active = some i ∧ a.attempts[i]? = some q ∧ q.cleanupNeeded = true

private theorem marked {a : Monitor} {i q} (act : a.active = some i) (get : a.attempts[i]? = some q) :
    NeedsCleanup (Feed (Modify a fun x => {x with cleanupNeeded := true}) .fatal) := by
  rw [modifyAttempt_active _ act,
    feed_active (i := i) (by exact act) (fun _ eq => by cases eq)]
  refine ⟨i,{q with cleanupNeeded := true},act,?_,rfl⟩
  change (a.attempts.modify i _)[i]? = _
  simp [Array.getElem?_modify,get]

private theorem request_failed {a : Monitor} {i q n} {e : Edge} {c : Call}
    (act : a.active = some i) (get : a.attempts[i]? = some q)
    (nr : c.nr = 230) (neg : n < 0) (intr : n ≠ -4)
    (noReply : ∀ k j due f, a.session.phase ≠ .waitingToReply k j due f)
    (valid : (RequestStep a q e c n).valid = true) : NeedsCleanup (RequestStep a q e c n) := by
  revert valid
  rw [requestStep_def]
  generalize rd : requestDeadlines = deadlines
  have nz : (n != 0) = true := bne_iff_ne.mpr (Int.ne_of_lt neg)
  simp only [nr,Id.run,pure,nz,beq_eq_false_iff_ne.mpr intr,Bool.false_eq_true,ite_false,ite_true]
  repeat' split
  all_goals intro good
  all_goals first | contradiction | exact (noReply _ _ _ _ ‹_›).elim | exact marked act get

/-- At the failed absolute sleep the accepted monitor marks the active child for cleanup. -/
theorem cleanup_after_sleep {h w n} {e : Edge} {c : Call} {tid}
    (inv : Invariant installed h e.before w) (src : SourceFacts h e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (call : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 230)
    (abs : c.args.arg2 = 1) (res : c.result = some n) (neg : n < 0) (intr : n ≠ -4)
    (child : outstandingChild h = some tid) (good : (monAt installed (h ++ [e])).valid = true) :
    NeedsCleanup (monAt installed (h ++ [e])) := by
  let a := monAt installed h
  obtain ⟨i,q,act,get,tracked,waited⟩ := Sub.ChildAssembly.AliveCleanupProof.active_of_outstanding inv.endpoint.monitor child
  change a.active = some i at act
  change a.attempts[i]? = some q at get
  obtain ⟨q',atq,phaseOk⟩ := (Launch.minv_monAt installed h).active i act
  cases Option.some.inj (atq.symm.trans get)
  have noReply : ∀ k j due f, a.session.phase ≠ .waitingToReply k j due f := by
    intro k j due f ph
    change PhaseOk a.session.phase q at phaseOk
    rw [ph] at phaseOk
    have full := phaseOk.2.2.1 (by rw [tracked]; rfl)
    have done_ := full.2.2.2.1
    rw [waited] at done_
    contradiction
  have silent : e.events.filterMap installed.vsock.output = [] ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := by
    obtain ⟨s,d,u,es⟩ := e
    dsimp only at *
    cases d with
    | reply answers =>
      exact sleep_reply_silent inv src.machine step call who nr
    | resume tid0 answers =>
      have zero := resume_sleep_result src.machine src.extra.stop step call who nr res
      omega
    | _ => simp [Edge.call] at call
  rw [QuietRest.monAt_snoc] at good ⊢
  change (observe installed a e).valid = true at good
  suffices NeedsCleanup (observe installed a e) from this
  suffices obs : observe installed a e = RequestStep a q e c n ∨ (observe installed a e).valid = false by
    rcases obs with eq | bad
    · rw [eq] at good ⊢
      exact request_failed act get nr neg intr noReply good
    · rw [bad] at good; contradiction
  unfold observe
  have ns : installed.nsm.observe e = ([],[]) := by
    simp [installed,nsmAPI,silent.2,guard,bind,Option.bind,failure,Alternative.failure]
  rw [silent.1,ns]
  dsimp only [Id.run,pure,bind]
  rw [List.forIn_nil,List.forIn_nil,call]
  have pureA : @pure Id _ _ a = a := rfl
  have absolute : ((1 : BitVec 64) != 0) = true := by decide
  simp (config := {decide := true}) only [absolute,Bool.or_true,Bool.true_or,List.forIn_nil,who,nr,res,abs,
    bne_self_eq_false,Bool.false_eq_true,ite_false,Nat.reduceBEq,Bool.or_false,Bool.false_and,
    beq_self_eq_true,Option.bind_some,pureA,act,get]
  repeat' split
  all_goals first | exact .inl rfl | exact .inr rfl | contradiction

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
