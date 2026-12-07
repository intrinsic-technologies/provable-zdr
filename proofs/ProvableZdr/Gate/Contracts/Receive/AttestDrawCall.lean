import ProvableZdr.Gate.Contracts.Receive.AttestDrawOperands

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup Contracts.Wire

/-- At a reached pending getrandom, recover the real gate_phase call from
the saved entry, including its buffer parameter and the wrapper's constant
count and flags. The evidence precedes this same selected pending task. -/
theorem attest_pending_draw_call (coverage : GateTransferCoverage) (machine : ReachedMachineInv)
    (issued : SavedEntryIssue) {h s w} (inv : Invariant installed h s w)
    (p : KernelData.PendingSyscall s.external pid1) (pending : s.external.pendingSyscall? pid1 = some p)
    (nr : Engine.syscallNumber p.entry.context = 318) :
    ∃ pre call tail, h = pre ++ call :: tail ∧ parentInstruction call = some 0x401453 ∧
      let args := Engine.syscallArguments p.entry.context
      args.arg1 = call.before.regValue .rdi ∧ args.arg2 = 32 ∧ args.arg3 = 0 := by
  obtain ⟨lookup,phase,_⟩ := Contracts.Attempt.ref_task p
  have saved : Contracts.Reply.SavedEntry s p.entry := ⟨p.task,lookup,.inl phase⟩
  obtain ⟨before,issue,delay,_,cut,atRow,first,_⟩ := attest_saved_interval false issued
    (fun src q hit number ran => (attest_draw_resume src q hit number ran).1) inv (machine inv) saved nr
  have record : parentInstruction issue = some getrandomPrelude.issue := atRow
  obtain ⟨v,archive⟩ := inv.prefix before.length issue (by simp [cut])
  have snap : Invariant installed before issue.before v := by simpa [cut] using archive
  have origin := measured_wrapper_issue_prefix getrandomPrelude (by simp [measuredPreludes]) coverage
    (measured_wrapper_entry_push coverage machine (by decide)) snap record
  obtain ⟨pre,call,body,split,mark,addr,count,flags⟩ := attest_draw_issued_operands snap origin
  obtain ⟨j,choice,active,pc⟩ := parentInstruction_source record
  obtain ⟨step,path⟩ := last_segment (e := issue) (cut ▸ inv.reached)
  obtain ⟨z,t,entry,actual,current,found,installedEntry,_,regs⟩ :=
    SyscallSites.pending_entry .getrandom snap.endpoint.refined.machine active pc j
  have result := (Step.Result.next.inj ((choice ▸ step).symm.trans actual)).1
  subst z
  obtain ⟨selected,seen,_⟩ := pending_before_reply path current found installedEntry first
  obtain ⟨q,hit,_,eq⟩ := pendingSyscall?_of selected seen installedEntry
  cases Option.some.inj (pending.symm.trans hit)
  rw [eq,regs]
  exact ⟨pre,call,body ++ issue :: delay,by simp [cut,split,List.append_assoc],mark,addr,count,flags⟩

end ProvableZdr.Gate.Proof.Receive
