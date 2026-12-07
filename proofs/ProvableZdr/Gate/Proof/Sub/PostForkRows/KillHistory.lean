import ProvableZdr.Gate.Proof.Sub.PostForkRows.SampledSites
import ProvableZdr.Gate.Proof.Sub.PostForkRows.KillResult
import ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineLaunchSource
import ProvableZdr.Gate.Contracts.Launch.KillRetentionObserve
import ProvableZdr.Gate.Contracts.Launch.KillTarget

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs
open Kept CallSetup Census Pid1OpenSites.Launch Pid1FdSources Contracts.Attempt

private def RecordedKill (h : List Edge) : Prop :=
  ∃ i n, (monAt installed h).active = some i ∧ HasKill i n (monAt installed h) ∧ (n = 0 ∨ n = -3)

private theorem carryKill {h} (tail : List Edge) (old : RecordedKill h)
    (quiet : ∀ e ∈ tail, ChildAssembly.ActiveKeep.NoWrite e) : RecordedKill (h ++ tail) := by
  obtain ⟨i,n,active,logged,code⟩ := old
  have keep (pre : List Edge) (rest : List Edge) (act : (monAt installed pre).active = some i)
      (away : ∀ e ∈ rest, ChildAssembly.ActiveKeep.NoWrite e) : (monAt installed (pre ++ rest)).active = some i := by
    induction rest generalizing pre with
    | nil => simpa using act
    | cons e more ih =>
      have one : (monAt installed (pre ++ [e])).active = some i := by
        rw [ChildAssembly.ActiveKeep.monAt_snoc]
        exact Extra.EngineReplay.observe_active' _ e i act (away e List.mem_cons_self)
      simpa using ih (pre ++ [e]) one (fun y hy => away y (List.mem_cons_of_mem _ hy))
  exact ⟨i,n,keep _ _ active quiet,by simpa [monAt,history,monitor,List.foldl_append] using logged.suffix (m := installed) tail,code⟩

private theorem loggedReply {h s w answers u es c n} (inv : Invariant installed h s w)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 62)
    (res : c.result = some n) : RecordedKill (h ++ [⟨s,.reply answers,u,es⟩]) := by
  let e := Edge.mk s (.reply answers) u es
  obtain ⟨⟨i,q,tid,act,row,eligible,child,_,_,arg,_,p,group,parent⟩,sig⟩ := observed_kill_target inv seen who nr
  obtain ⟨wire,ns⟩ := HandlerWalks.quiet_kill_reply answers inv inv.sourceFacts.machine step seen who nr (by simp)
  have stored := kill_record_of_observe (m := installed) (e := e) act row eligible child seen who nr res arg sig group parent
    wire (nsm_silent ns)
  have log : HasKill i n (monAt installed (h ++ [e])) := by
    obtain ⟨r,atR,k⟩ := Option.bind_eq_some_iff.mp stored
    exact ⟨r,by simpa [monAt,history,monitor,List.foldl_append] using atR,k⟩
  refine ⟨i,n,?_,log,killResult inv step seen who nr res⟩
  rw [ChildAssembly.ActiveKeep.monAt_snoc]
  apply Extra.EngineReplay.observe_active' _ e i act
  intro c' obs _; cases Option.some.inj (seen.symm.trans obs); omega

private theorem atKillRet {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (ip : s.RIP.toNat = 0x400297) : RecordedKill h := by
  obtain ⟨pre,e,post,t,en,v,cut,_,found,carries,cap,set,idle⟩ :=
    setter_return inv inv.sourceFacts sel (by rw [ip]; decide +kernel)
  obtain ⟨w',prior⟩ := inv_at inv cut
  have step := step_at inv cut
  obtain ⟨c,seen,who⟩ := SealSite.Plain.callReturns_holds prior step found carries set
  obtain ⟨row,ret⟩ := complete_row prior.sourceFacts.machine found carries v
  have issue : (Pid1Prov.savedIssueContext en).RIP.toNat + 2 = 0x400297 := by
    rw [←ret,←cap]; exact ip
  have nr : c.nr = 62 := by
    have check : ∀ p ∈ Coverage.syscallRows, p.1 + 2 = 0x400297 → p.2 = 62 := by decide +kernel
    exact (SealSite.Plain.call_entry seen who found carries).1.trans (check _ row issue)
  have res := (SealSite.Plain.call_entry seen who found carries).2.2
  rw [SealSite.Plain.callValue_shown set,cap,SealSite.Plain.complete_rax] at res
  have start : RecordedKill (pre ++ [e]) := by
    rcases Contracts.Attempt.call_cases seen with ⟨ans,dec,_⟩ | ⟨ans,dec⟩
    · obtain ⟨b,d,u,ev⟩ := e; dsimp at dec; subst d
      exact loggedReply prior step seen who nr res
    · have choice : e.decision = .resume pid1 ans := dec.trans (congrArg (fun tid => Decision.resume tid ans) who)
      have nums := HandlerWalks.retry_numbers (fun i => i.sourceFacts.machine) childStepHiddenParentFrame prior
        prior.sourceFacts.machine seen who (by simp [nr]) pid1 ans choice
      simp [nr] at nums
  rw [cut,show pre ++ e :: post = (pre ++ [e]) ++ post by simp]
  exact carryKill post start fun y hy c call pid => (SealSite.no_call_of_shown (idle y hy).1 call pid).elim

private def afterRet : Row where
  anchors := [⟨0x400297,0x400297,[0x403860]⟩]
  live := [⟨0x403865,0x40398b,[]⟩,⟨0x400260,0x400272,[0x403895]⟩,
    ⟨0x4000c0,0x4000d0,[0x4038d7]⟩,⟨0x4066d0,0x406714,[0x40390a]⟩,⟨0x4000c0,0x4000d0,[0x403954]⟩,
    ⟨0x405734,0x4057ce,[]⟩,⟨0x4000c0,0x4000d0,[0x405781]⟩]

set_option maxRecDepth 100000 in
private theorem afterRet_closed : afterRet.closed = true := by kept_closed afterRet

/-- Every saved post-fork read follows the recorded return of its attempt's deadline kill. -/
theorem killAtSavedRead {h s w task entry i q} (inv : Invariant installed h s w)
    (saved : SavedCall h s task entry 0) (active : Active h i q) : ∃ k, q.kill = some k ∧ (k = 0 ∨ k = -3) := by
  obtain ⟨pre,e,_,tail,cut,prior,own,sel,anchor,stay⟩ :=
    sinceRead
      (r := afterRet) afterRet_closed ⟨rfl,rfl,rfl⟩ (by decide +kernel) inv saved
  have ip : e.before.RIP.toNat = 0x400297 := by
    rcases anchor with ⟨_,p,hit,lo,hi,_⟩ | ⟨p,never,_⟩
    · cases List.mem_singleton.mp hit; exact Nat.le_antisymm hi lo
    · cases never
  have away := row_no_number
    (r := afterRet) (n := 1) inv cut own stay (by decide +kernel)
  obtain ⟨j,k,live,row,code⟩ := carryKill (e :: tail) (atKillRet prior sel ip) away
  rw [← cut] at live row
  cases Option.some.inj (active.1.symm.trans live)
  obtain ⟨q',found,killed⟩ := row
  cases Option.some.inj (active.2.symm.trans found)
  exact ⟨k,killed,code⟩

end ProvableZdr.Gate.Proof.Sub.PostForkRows
