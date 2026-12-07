import ProvableZdr.Gate.Proof.Sub.PostForkRows.SetupCarry
import ProvableZdr.Gate.Proof.Sub.PostForkRows.ReadSites
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSavedIssue

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows.Setup
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs
open Pid1Prov Kept Census CallSetup Pid1FdSources Contracts.Reply

theorem savedAfter_safe {e : Edge} {en} (after : SavedEntry e.after en) : Safe e := by
  intro c n seen who result
  obtain ⟨_,_,_,_,_,value⟩ := PhaseWindows.call_entry seen who
  obtain ⟨t,found,ph | ⟨_,ph⟩⟩ := after <;> simp [Contracts.Attempt.callValue,found,ph,result] at value

/-- An uninterrupted saved entry preserves the setup flag and its physical caller from issue. -/
theorem savedFrom {h s w en} (inv : Invariant installed h s w) (held : SavedEntry s en)
    (good : ∀ {pre t v}, Invariant installed pre t v → Control.selected t →
      t.RIP = (savedIssueContext en).RIP → callSites pre = callSites h → ActiveSetupPassed pre) : ActiveSetupPassed h := by
  obtain ⟨pre,e,tail,span⟩ := entry_interval inv.reached held
  obtain ⟨v,prior⟩ := inv_at inv span.split
  obtain ⟨pc,seen,back⟩ := span.issuedSaved prior prior.sourceFacts.machine
  obtain ⟨i,run,sel,ip⟩ := parentInstruction_source seen
  have same : e.before.RIP = (savedIssueContext en).RIP := by
    change e.before.RIP = BitVec.sub en.returnPoint.rip 2
    rw [back]; exact ip.trans (BitVec.add_sub_cancel pc 2).symm
  have measured : Coverage.MeasuredEntry en := by
    obtain ⟨t,found,pending | ⟨_,blocked⟩⟩ := held
    · exact inv.sourceFacts.machine.pid1Ctx.pending found pending
    · exact inv.sourceFacts.machine.pid1Ctx.blocked found blocked
  obtain ⟨site,ret,regs,_⟩ := measured
  have atSite : e.before.RIP = site := by
    rw [same]; change BitVec.sub en.returnPoint.rip 2 = site; rw [ret]; exact BitVec.add_sub_cancel site 2
  have stack : callStack h = callStack pre := by
    rw [span.split,show pre ++ e :: tail = (pre ++ [e]) ++ tail by simp]
    rw [(privconst% ProvableZdr.Gate.Census.LiveCryptoDF ProvableZdr.Gate.Proof.Census.LiveCryptoDF.callStack_append_keep)
      _ _ (fun x mem => (privconst% ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeSaved
        ProvableZdr.Gate.Proof.Pid1Prov.saved_keeps_stack) (span.continuous x mem).1)]
    rcases e with ⟨t,d,u,es⟩
    change d = .run i at run
    subst d
    exact (issueMemory prior sel (atSite ▸ regs.site) span.step).1
  have start := good prior sel same (by simp [callSites,stack])
  rw [span.split]; apply carry _ start
  intro x mem
  rcases List.mem_cons.mp mem with rfl | m
  · apply safe_of_other
    simp [Edge.call,run]
  · exact savedAfter_safe (span.continuous x m).2

/-- At a wrapper RET, keep the setup flag when the actual return value is a successful result. -/
theorem returned {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (ok : incomingOnly s.RIP.toNat [] = true)
    (before : ∀ {hist t v en}, Invariant installed hist t v → SavedEntry t en →
      (savedIssueContext en).RIP.toNat + 2 = s.RIP.toNat → callSites hist = callSites h →
      ActiveSetupPassed hist)
    (approved : ∀ z ∈ Coverage.syscallRows, z.1 + 2 = s.RIP.toNat → GoodResult z.2 (s.regValue .rax).toInt) :
    ActiveSetupPassed h := by
  obtain ⟨pre,e,post,t,en,v,cut,notRun,found,carries,cap,set,idle⟩ := setter_return inv inv.sourceFacts sel ok
  obtain ⟨_,prior⟩ := inv_at inv cut
  obtain ⟨c,seen,who⟩ := SealSite.Plain.callReturns_holds prior (step_at inv cut) found carries set
  obtain ⟨row,ret⟩ := complete_row prior.sourceFacts.machine found carries v
  have issue : (savedIssueContext en).RIP.toNat + 2 = s.RIP.toNat := by rw [←ret,←cap]; rfl
  obtain ⟨orig,entry,fnd,sv,nr0,_⟩ := PhaseWindows.call_entry seen who
  cases Option.some.inj (found.symm.trans fnd)
  cases carries_inj carries (sv.imp_right Or.inl)
  have preStack : callSites pre = callSites h := by
    rw [cut]
    exact (callSites_quiet (pre := pre) (post := e :: post) (fun x m => by
      rcases List.mem_cons.mp m with rfl | m
      · exact notRun
      · exact (idle x m).2)).symm
  have start := before prior ⟨_,found,sv⟩ issue preStack
  rw [cut]; apply carry _ start
  intro y mem
  rcases List.mem_cons.mp mem with rfl | later
  · intro c' n seen' pid res
    cases Option.some.inj (seen.symm.trans seen')
    have value := (SealSite.Plain.call_entry seen who found carries).2.2
    rw [SealSite.Plain.callValue_shown set] at value
    change c.result = some (s.regValue .rax).toInt at value
    cases Option.some.inj (res.symm.trans value)
    exact nr0 ▸ approved _ row issue
  · exact safe_of_other (fun c seen pid => (SealSite.no_call_of_shown (idle y later).1 seen pid).elim)

end ProvableZdr.Gate.Proof.Sub.PostForkRows.Setup
