import ProvableZdr.Gate.Proof.Sub.SealSite.Deadline
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleasePhase
import ProvableZdr.Gate.Proof.Sub.SealSite.SleepResult
import ProvableZdr.Gate.Contracts.Reply.QuietKernel
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillTarget

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Contracts.Attempt Sub.SealSite

set_option quotPrecheck false
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep

private theorem expiry_silent {h w} {e : Edge} {c : Call} (inv : Invariant installed h e.before w)
    (src : SourceFacts h e.before) (step : Engine.step P e.before e.decision = .next e.after e.events)
    (call : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 230) (res : c.result = some 0) :
    e.events = [] ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := by
  obtain ⟨s,d,u,es⟩ := e
  dsimp only at *
  cases d with
  | reply a => have := reply_sleep_result src.machine step call who nr res; omega
  | resume tid a =>
    obtain ⟨t,en,wait,found,phase,ct,cnr⟩ := Sub.SealSite.call_resume call
    rw [who] at ct
    subst ct
    have num : (Engine.syscallNumber en.context).toNat = 230 := cnr ▸ nr
    have args := Extra.KernelStop.pid1WaitArgs src.extra.stop found phase
    cases wait with
    | sleep timer =>
      have off := pid1_resume_off_cpu found phase step
      obtain ⟨_,post,quiet⟩ := Contracts.Reply.release_sleep_kernel inv rfl found phase off step
      exact ⟨quiet,by rw [post]; rfl⟩
    | socket sk =>
      exfalso
      cases sk <;> (try (rename_i v; cases v)) <;> (try simp only [Extra.KernelStop.ParentWaitArgs] at args) <;>
        first
        | exact absurd ((src.machine.pid1Ctx.blocked_send_number found phase).symm.trans num) (by decide)
        | exact number_ne num args (by decide)
        | exact number_ne num args.1 (by decide)
    | _ =>
      exfalso
      (try simp only [Extra.KernelStop.ParentWaitArgs] at args) <;>
        first | exact number_ne num args (by decide) | exact number_ne num args.1 (by decide)
  | _ => simp [Edge.call] at call

private abbrev Collects (a : Monitor) := ∃ k j due, a.session.phase = .collecting k j due

private theorem wake_collects {S : Session} {k j ka r} (phase : S.phase = .waitingToKill k j ka r) :
    (Spec.Gate.step S (.wake ka)).phase = .collecting k j r := by
  obtain ⟨life,p,bytes,actions⟩ := S
  cases phase
  simp! only [Spec.Gate.step, Nat.lt_irrefl, ite_false]
  rfl

private theorem request_collects {a : Monitor} {q : Attempt} {e : Edge} {c : Call}
    (nr : c.nr = 230) (dl : DlS q.t a.session)
    (noReply : ∀ k j due f, a.session.phase ≠ .waitingToReply k j due f)
    (valid : (RequestStep a q e c 0).valid = true) : Collects (RequestStep a q e c 0) := by
  revert valid
  rw [requestStep_def]
  generalize hrd : requestDeadlines = rd
  simp only [nr, Id.run, pure]
  repeat' split
  all_goals intro valid
  all_goals first
    | contradiction
    | exact (noReply _ _ _ _ ‹_›).elim
    | skip
  rename_i _ t ht _ ka due hd _ actual hw _ _ k j kill release phase different _ _
  obtain ⟨t0,time,deadlines⟩ := dl_of_wtk phase dl
  rw [ht] at time
  cases time
  rw [hrd,hd] at deadlines
  cases deadlines
  have eq : actual = ka := by simpa using ‹¬ (actual != ka) = true›
  subst actual
  exact ⟨k,j,due,by rw [feed_session,modifyAttempt_session]; exact wake_collects phase⟩

/-- A zero-returning absolute sleep with an outstanding child is the collection wake.
The monitor rejects any wrong clock or deadline, and a request waiting to reply has
already collected its child. -/
theorem collecting_after_expiry {h w} {e : Edge} {c : Call} {tid}
    (inv : Invariant installed h e.before w) (src : SourceFacts h e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (call : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 230)
    (abs : c.args.arg2 = 1) (res : c.result = some 0)
    (child : outstandingChild h = some tid) (good : (monAt installed (h ++ [e])).valid = true) :
    Collects (monAt installed (h ++ [e])) := by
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
  have dl := (monitor_dlOk installed (history h)).dl inv.endpoint.monitor i q act get
  obtain ⟨events,log⟩ := expiry_silent inv src step call who nr res
  rw [QuietRest.monAt_snoc] at good ⊢
  change (observe installed a e).valid = true at good
  change ∃ k j due, (observe installed a e).session.phase = .collecting k j due
  suffices eq : observe installed a e = RequestStep a q e c 0 ∨ (observe installed a e).valid = false by
    rcases eq with eq | bad
    · rw [eq] at good ⊢
      exact request_collects nr dl noReply good
    · rw [bad] at good; contradiction
  unfold observe
  have ns : installed.nsm.observe e = ([],[]) := by
    simp [installed,nsmAPI,log,guard,bind,Option.bind,failure,Alternative.failure]
  rw [events,ns]
  dsimp only [Id.run,pure,bind,List.filterMap_nil]
  rw [List.forIn_nil,List.forIn_nil,call]
  have pureA : @pure Id _ _ a = a := rfl
  have absolute : ((1 : BitVec 64) != 0) = true := by decide
  simp (config := {decide := true}) only [absolute,Bool.or_true,Bool.true_or,List.forIn_nil,who,nr,res,abs,bne_self_eq_false,
    Bool.false_eq_true,ite_false,Nat.reduceBEq,Bool.or_false,Bool.false_and,
    beq_self_eq_true,Option.bind_some,pureA,act,get]
  repeat' split
  all_goals first | exact .inl rfl | exact .inr rfl | contradiction

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
