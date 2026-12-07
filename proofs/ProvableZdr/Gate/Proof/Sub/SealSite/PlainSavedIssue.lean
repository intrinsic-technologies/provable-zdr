import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeSaved
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Sub.Kept Contracts.Reply Pid1Prov

/-- The saved issue context still names the original syscall instruction, operands,
and CALL stack, even when PID 1 has blocked and a peer has executed. -/
theorem savedIssueForRow {h s w entry} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (held : SavedEntry s entry) :
    ∃ pre t v, Invariant installed pre t v ∧ Control.selected t ∧ t.RIP = (savedIssueContext entry).RIP ∧
      callSites pre = callSites h ∧ Engine.syscallArguments entry.context = Engine.syscallArguments (ThreadContext.capture t) := by
  obtain ⟨pre,e,tail,span⟩ := entry_interval inv.reached held
  obtain ⟨v,prior⟩ := inv.prefix pre.length e (by simp [span.split])
  have ia : Invariant installed pre e.before v := by simpa [span.split] using prior
  have mi := (src.past span.split).1.1
  obtain ⟨pc,seen,back⟩ := span.issuedSaved ia mi
  obtain ⟨i,choice,sel,ip⟩ := parentInstruction_source seen
  have same : e.before.RIP = (savedIssueContext entry).RIP := by
    change e.before.RIP = BitVec.sub entry.returnPoint.rip 2
    rw [back]; exact ip.trans (BitVec.add_sub_cancel pc 2).symm
  have measured : Coverage.MeasuredEntry entry := by
    obtain ⟨t,found,pending | ⟨_,blocked⟩⟩ := held
    · exact src.machine.pid1Ctx.pending found pending
    · exact src.machine.pid1Ctx.blocked found blocked
  obtain ⟨site,ret,regs,_⟩ := measured
  have atSite : e.before.RIP = site := by rw [same]; change entry.returnPoint.rip - 2 = site; rw [ret]; exact BitVec.add_sub_cancel site 2
  have atSys : e.before.RIP ∈ syscallPCs := atSite ▸ regs.site
  have stack : callStack h = callStack pre := by
    rw [span.split,show pre ++ e :: tail = (pre ++ [e]) ++ tail by simp]
    rw [(privconst% ProvableZdr.Gate.Census.LiveCryptoDF ProvableZdr.Gate.Proof.Census.LiveCryptoDF.callStack_append_keep)
      _ _ (fun x member => (privconst% ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeSaved
        ProvableZdr.Gate.Proof.Pid1Prov.saved_keeps_stack) (span.continuous x member).1)]
    rcases e with ⟨s,d,u,es⟩
    change d = .run i at choice
    subst d
    exact (issueMemory ia sel atSys span.step).1
  refine ⟨pre,e.before,v,ia,sel,same,by simp only [callSites,stack],?_⟩
  obtain ⟨_,_,row,phase,args,_⟩ := stepSpec_of_syscall atSys ia sel rfl (choice ▸ span.step)
  obtain ⟨_,hit,pending | ⟨_,blocked⟩⟩ := span.after
  all_goals cases Option.some.inj (row.symm.trans hit)
  · cases Task.Phase.syscall.inj (phase.symm.trans pending); exact args.arguments
  · rw [phase] at blocked; cases blocked

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
