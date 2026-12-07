import ProvableZdr.Gate.Proof.Sub.EmitCuts.RetryOperands
import ProvableZdr.Gate.Proof.Sub.EmitCuts.RetryRemaining
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill.Woken
import ProvableZdr.Gate.Contracts.Reply.SleepEvents

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
open Spec Spec.Gate LinuxUser LinuxUserProofs Cleanup

/-- The two history facts used by the retry handler: the prior failed truncating open
set the phase, and the last initialization of the request installed one second. -/
def RetrySource (p : List Edge → KernelState → Prop) : Prop := ∀ {h s w task entry},
    Invariant installed h s w → SourceFacts h s → siteAt h s = .cleanup →
    s.external.task? pid1 = some task → Coverage.Carries task.phase entry →
    (Engine.syscallNumber entry.context).toNat = 230 → p h s

abbrev TimerPhase := RetrySource (fun h _ => (monAt installed h).session.phase = .retryTruncate)
abbrev TimerRequest := RetrySource (fun _ s => timespec s 0x44dfb8 = some 1000000000)

private theorem savedSleep {h s d u es c} (issued : IssuedCall h ⟨s,d,u,es⟩ c) (nr : c.nr = 230) :
    ∃ task entry, s.external.task? pid1 = some task ∧ Coverage.Carries task.phase entry ∧
      (Engine.syscallNumber entry.context).toNat = 230 ∧ c.args = Engine.syscallArguments entry.context := by
  rcases issued.packet with ⟨a,rfl,_⟩ | ⟨_,t,en,wt,_,found,ph,_,_,_,num,args⟩
  · obtain ⟨p,_,num,args,_⟩ := Contracts.Attempt.call_reply (e := ⟨s,.reply a,u,es⟩) rfl issued.observed
    obtain ⟨found,phase,_⟩ := Contracts.Attempt.ref_task p
    exact ⟨_,_,issued.parent ▸ found,.inl phase,num.symm.trans nr,args⟩
  · exact ⟨_,_,found,.inr (.inl ⟨wt,ph⟩),num.symm.trans nr,args⟩

theorem retryPhase_of_source (phase : TimerPhase) : C1.RetryPhase := by
  intro h s w d u es c inv _ _ site _ _ issued nr _
  obtain ⟨t,en,found,carry,num,_⟩ := savedSleep issued nr
  exact phase inv inv.sourceFacts (gateSite_parent_of_ne_launch site (by decide)) found carry num

/-- Entry can block or return an ordinary error. In retry phase both observations
leave the session and its interval alone. The emitting case is a due resume. -/
theorem retryWake_of_source (phase : TimerPhase) (request : TimerRequest) : C1.RetryWake := by
  intro h s w d u es c inv mi _ site step emit issued nr
  have source := inv.sourceFacts
  have owner := gateSite_parent_of_ne_launch site (by decide)
  rcases issued.packet with ⟨a,rfl,_⟩ | ⟨a,t,en,wt,rfl,found,ph,off,_,_,num,args⟩
  · let e : Edge := ⟨s,.reply a,u,es⟩
    obtain ⟨t,en,found,carry,num,args⟩ := savedSleep issued nr
    obtain ⟨clock,relative,ptr⟩ := cleanup_sleep_args inv source owner found carry num
    have phaseAt := phase inv source owner found carry num
    have time := request inv source owner found carry num
    have one := RetryRemaining.history_one inv source
    have parent : e.actor = some pid1 := (Files.actor_of_call issued.observed).trans (congrArg some issued.parent)
    obtain ⟨r,ran,done_⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step issued.observed issued.parent
    rw [nr] at ran
    have empty := Contracts.Reply.sleep_reply_events inv ran done_
    obtain ⟨stream,log⟩ := HandlerWalks.quiet_sleep_reply a inv mi step issued.observed issued.parent nr
      (fun bad => ((by decide : 230 ∉ ([0,3] : List Nat)) bad).elim)
    exfalso
    apply not_emitting_of_parent_frame step parent empty (nsm_silent log) (.inr ⟨c,issued.observed,by simp [nr]⟩) _ emit
    have call : e.call = some ⟨pid1,230,c.args,c.result⟩ := by
      rw [show e.call = some c from issued.observed]
      have who := issued.parent
      cases c; simp_all only
    cases res : c.result with
    | none =>
      rw [res] at call
      have obs : observe installed (monAt installed h) e = monAt installed h := by
        simp [observe,show e.events.filterMap installed.vsock.output = [] from stream,
          nsm_silent (e := e) log,call,Id.run,bind,pure,forIn]
      change monAt installed (h ++ [e]) = _
      simp only [monAt,monitor,List.foldl_append,List.foldl_cons,List.foldl_nil] at obs ⊢
      rw [obs]
    | some n =>
      rw [res] at call
      exact retry_error_monitor_frame call stream log phaseAt one (args ▸ clock) (args ▸ relative)
        (by rw [args,ptr]; exact time) (SealSite.reply_sleep_result mi step issued.observed issued.parent nr res)
        (fun eq => sleep_not_interrupted_of_stop inv mi source.extra.stop step issued.observed issued.parent nr (res.trans (congrArg some eq)))
  · have num' := num.symm.trans nr
    obtain ⟨timer,rfl⟩ := Pid1OpenSites.Kill.sleep_wait mi source.extra.stop found ph num'
    have carry : Coverage.Carries t.phase en := .inr (.inl ⟨_,ph⟩)
    obtain ⟨clock,relative,ptr⟩ := cleanup_sleep_args inv source owner found carry num'
    refine ⟨a,rfl, RetryExpiry.of_resume inv found ph off step (BitVec.eq_of_toNat_eq num') clock relative ?_⟩
    rw [ptr]
    exact request inv source owner found carry num'

end ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
