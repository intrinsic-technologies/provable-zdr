import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillFork
import ProvableZdr.Gate.Proof.Pid1Prov.Sleep
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeSaved
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4NativeHandlers

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86Proofs
open CallSetup Census Pid1Prov Sub.Kept Sub.Pid1FdSources Contracts.Reply

/-- The argument comes from the 0x403849 CALL frame, at the original issue of
the entry. This remains true when a peer runs between issue and completion. -/
private theorem absolute_arg {h s w entry} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (held : SavedEntry s entry) (ip : (savedIssueContext entry).RIP.toNat = 0x400349)
    (chain : [0x403849] <+: callSites h) : (Engine.syscallArguments entry.context).arg2 = 1 := by
  obtain ⟨pre,e,post,span⟩ := entry_interval inv.reached held
  obtain ⟨_,prior⟩ := inv_at inv span.split
  have facts := src_at src span.split
  obtain ⟨p,seen,back⟩ := span.issuedSaved prior facts.machine
  obtain ⟨i,run,sel,rip⟩ := parentInstruction_source seen
  have atSite : e.before.RIP = 0x400349 := by
    have addr := BitVec.eq_of_toNat_eq (y := 0x400349) ip
    change entry.returnPoint.rip - 2 = _ at addr
    rw [back, BitVec.add_sub_cancel] at addr
    exact rip.trans addr
  have savedStack : callStack h = callStack pre := by
    rw [span.split, show pre ++ e :: post = (pre ++ [e]) ++ post by simp,
      (privconst% ProvableZdr.Gate.Census.LiveCryptoDF ProvableZdr.Gate.Proof.Census.LiveCryptoDF.callStack_append_keep)
        _ _ (fun x mem => (privconst% ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeSaved
          ProvableZdr.Gate.Proof.Pid1Prov.saved_keeps_stack) (span.continuous x mem).1)]
    rcases e with ⟨s,d,u,es⟩
    change d = .run i at run
    subst d
    exact (issueMemory prior sel (by rw [atSite]; decide) span.step).1
  have stack : [0x403849] <+: callSites pre := by simpa only [callSites,savedStack] using chain
  obtain ⟨f,top,other | absolute⟩ := sleepMode_of_table prior facts.extra.transfers facts.prefixMachine sel atSite
  · obtain ⟨older,frames⟩ := List.head?_eq_some_iff.mp top
    obtain ⟨tail,eq⟩ := stack
    rw [callSites,frames] at eq
    have bad : 0x403849 = f.edge.before.RIP.toNat := (List.cons.inj eq).1
    rw [other.1] at bad
    contradiction
  · obtain ⟨_,_,row,phase,args,_⟩ := stepSpec_of_syscall (pc := 0x400349) (by decide +kernel) prior sel atSite (run ▸ span.step)
    obtain ⟨_,hit,pending | ⟨_,blocked⟩⟩ := span.after
    all_goals cases Option.some.inj (row.symm.trans hit)
    · cases Task.Phase.syscall.inj (phase.symm.trans pending)
      rw [args.arguments]; exact absolute.1
    · rw [phase] at blocked; cases blocked

private theorem completed_call {h w} {e : Edge} (inv : Invariant installed h e.before w) (src : SourceFacts h e.before)
    {t en ctx} (found : e.before.external.task? pid1 = some t) (carry : Coverage.Carries t.phase en)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (shown : Control.scrubContext e.after = some ctx) : ∃ c, e.call = some c ∧ c.tid = pid1 := by
  rcases e with ⟨s,d,u,es⟩
  dsimp only at *
  rcases carry with pending | ⟨wait,blocked⟩ | ⟨code,intr⟩
  · have cur := Sub.KfFields.PendingCurrent.of_prefix inv src.prefixMachine found pending
    rcases (privconst% ProvableZdr.Gate.Proof.Sub.MTruncate.SlotWait
        ProvableZdr.Gate.Proof.Sub.MTruncate.pending_record) inv src.machine cur found pending step with hit | dark
    · exact hit
    · rw [dark] at shown; cases shown
  · by_cases resume : ∃ a, d = .resume pid1 a
    · obtain ⟨a,rfl⟩ := resume
      unfold Edge.call
      simp [found,blocked]
    · obtain ⟨_,now,saved⟩ := Extra.KernelStop.wait4_blocked_kept_of_handlers
        Extra.KernelStop.Wait4Handler.native_handlers inv src step found blocked (fun a eq => resume ⟨a,eq⟩)
      exact (Sub.MTruncate.scrub_not_carries shown now saved).elim
  · exact (src.machine.pid1Ctx.not_interrupted found intr).elim

theorem sleep_at_ret {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x40034b) (chain : [0x403849] <+: callSites h) :
    ∃ pre x post c, h = pre ++ x :: post ∧ x.call = some c ∧ c.tid = pid1 ∧ c.nr = 230 ∧
      c.args.arg2 = 1 ∧ c.result = some (s.regValue .rax).toInt ∧
      ∀ y ∈ post, ∀ c', y.call = some c' → c'.tid ≠ pid1 := by
  obtain ⟨pre,x,post,t,en,v,split,idle,found,carry,cap,shown,unmoved⟩ :=
    setter_return inv src sel (by rw [pc]; decide +kernel)
  obtain ⟨_,prior⟩ := inv_at inv split
  have facts := src_at src split
  have stack : callSites h = callSites pre := by
    rw [split, show pre ++ x :: post = (pre ++ [x]) ++ post by simp,
      callSites_quiet (fun y mem => (unmoved y mem).2),
      callSites_quiet (post := [x]) (fun y mem => List.mem_singleton.mp mem ▸ idle)]
  obtain ⟨c,called,who⟩ := completed_call prior facts found carry (step_at inv split) shown
  obtain ⟨old,entry,lookup,carried,num,args,result⟩ := Sub.MTruncate.pid1_record_entry called who
  obtain rfl := Option.some.inj (lookup.symm.trans found)
  obtain rfl := Sub.MTruncate.carries_unique carried carry
  have row := complete_row facts.machine found carry v
  have ret : (entry.complete v).RIP.toNat = 0x40034b := cap ▸ pc
  have issue : (savedIssueContext entry).RIP.toNat = 0x400349 := by have := row.2; omega
  have measured := row.1
  rw [issue] at measured
  have held : SavedEntry x.before entry := by
    refine ⟨_,found,?_⟩
    rcases carry with p | ⟨wt,p⟩ | ⟨_,p⟩
    · exact .inl p
    · exact .inr ⟨wt,p⟩
    · exact (facts.machine.pid1Ctx.not_interrupted found p).elim
  rw [Sub.MTruncate.scrub_callValue shown] at result
  exact ⟨pre,x,post,c,split,called,who,num.trans (row_number measured (by decide)),
    args ▸ absolute_arg prior facts held issue (stack ▸ chain), result,
    fun y mem => Cut.visible_peer (e := y) (unmoved y mem).1⟩

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
