import ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncatePosition

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop
open Spec Spec.Gate LinuxUser LinuxUser.Machine Contracts.Attempt Kept Census Cleanup CleanupReturn

/-- A completed relative sleep can return zero only on expiry. An ordinary
negative reply preserves the retry phase and its one-second interval. -/
theorem timer_result_phase {g w n ctx} {e : Edge} {c : Call}
    (inv : Invariant installed g e.before w) (src : SourceFacts g e.before)
    (here : Here e.before ctx) (pc : ctx.RIP.toNat = 0x400349) (stack : [0x400951] <+: callSites g)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (seen : e.call = some c) (who : c.tid = pid1) (value : c.result = some n)
    (initial : (monAt installed g).session.phase = .retryTruncate) :
    (monAt installed (g ++ [e])).session.phase = if n = 0 then .truncating else .retryTruncate := by
  obtain ⟨t,en,found,carry,num,args,_⟩ := MTruncate.pid1_record_entry seen who
  have atEn : Here e.before (Pid1Prov.savedIssueContext en) := .inr ⟨_,_,found,carry,rfl⟩
  rw [here.unique atEn] at pc
  obtain ⟨clock,relative,ptr⟩ := sleep_args_at inv src found carry pc stack
  have time : timespec e.before (Engine.syscallArguments en.context).arg3 = some 1000000000 := by
    rw [ptr]; exact sleep_request_at inv src found carry pc stack
  have row := PhaseSrc.saved_row src.machine found carry
  rw [pc] at row
  have nr : c.nr = 230 := num.trans (Pid1OpenSites.Kill.sleep_row row)
  have one := RetryRemaining.history_one inv src
  rcases e with ⟨s,d,u,es⟩
  rcases call_cases seen with ⟨a,rfl,_⟩ | ⟨a,dec⟩
  · have neg := SealSite.reply_sleep_result src.machine step seen who nr value
    have ordinary : n ≠ -4 := fun eq => sleep_not_interrupted_of_stop inv src.machine src.extra.stop step seen who nr
      (value.trans (congrArg some eq))
    obtain ⟨silent,log⟩ := HandlerWalks.quiet_sleep_reply a inv src.machine step seen who nr
      (fun bad => ((by decide : 230 ∉ ([0,3] : List Nat)) bad).elim)
    have packet : (Edge.mk s (.reply a) u es).call = some ⟨pid1,230,c.args,some n⟩ := by
      rw [seen]; cases c; simp_all only
    have kept := retry_error_monitor_frame packet silent log initial one (args ▸ clock) (args ▸ relative)
      (args ▸ time) neg ordinary
    rw [kept,ite_eq_right (Int.ne_of_lt neg)]
    exact initial
  · change d = .resume c.tid a at dec
    rw [who] at dec
    subst d
    obtain ⟨_,t',entry,wait,hit,blocked,number,_⟩ := call_resume rfl seen
    have held : Coverage.Carries t'.phase entry := .inr (.inl ⟨_,blocked⟩)
    cases Option.some.inj (found.symm.trans hit)
    cases Pid1OpenSites.Kill.carries_unique carry held
    obtain ⟨sleep,rfl⟩ := Pid1OpenSites.Kill.sleep_wait src.machine src.extra.stop found blocked (num.symm.trans nr)
    obtain ⟨_,procs⟩ := src.machine.procs
    have off := Procs.blocked_off_current procs.tasks found blocked
    obtain ⟨sec,ns,stamp,rfl,fits,sample,due⟩ := pid1_sleep_resume_packet inv.endpoint.noKvm found blocked off
      (inv.endpoint.pid1Quiet.not_pending found) step
    have expired := pid1_retry_expiry inv found blocked off fits sample due step initial
      (BitVec.eq_of_toNat_eq (num.symm.trans nr)) clock relative (one ▸ time)
    have result := congrArg Call.result (Option.some.inj (seen.symm.trans expired.2.1))
    have zero : n = 0 := Option.some.inj (value.symm.trans result)
    rw [expired.2.2.2.2,ite_eq_left zero]

end ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop
