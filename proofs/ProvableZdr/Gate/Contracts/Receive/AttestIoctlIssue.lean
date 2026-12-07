import ProvableZdr.Gate.Proof.MeasuredWrapperEntry
import ProvableZdr.Gate.Proof.AttestIoctlCompletion
import ProvableZdr.Gate.Contracts.Wire.AttestIoctlPending
import ProvableZdr.Gate.Contracts.CallSetup.WrapperIssueRoutes
import ProvableZdr.Gate.Contracts.CallSetup.WrapperTransfers

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge CallSetup CryptoBridge
open ProvableZdr.Gate.Contracts.Wire

/-- The actual ioctl issue has a unique dispatcher CALL. Reconstruct both
the eight register and header instructions before it and the six wrapper
instructions after it. -/
theorem attest_ioctl_issue_prefix {h issue w} (inv : Invariant installed h issue.before w)
    (record : parentInstruction issue = some ioctlPrelude.issue) (coverage : GateTransferCoverage)
    (push : WrapperEntryPush ioctlPrelude.entry) :
    ∃ pre cs ci cu body callerStart setup,
      h = pre ++ (⟨cs,.run ci,cu,[]⟩ : Edge) :: body ∧ Control.selected cs ∧
      cs.RIP = 0x402efc ∧ Ordinary pid1 cs ci cu ∧ (∀ e ∈ body, parentInstruction e ≠ some 0x4000f6) ∧
      body.filterMap parentInstruction = ioctlPrelude.sites ∧ pre = callerStart ++ setup ∧
      setup.filterMap parentInstruction = [0x402eb8,0x402ec0,0x402ec8,0x402ed0,0x402ed8,0x402ee0,0x402eec,0x402ef4] ∧
      (∀ e ∈ setup, ∃ pc, parentAt e.before pc) ∧ (∀ e ∈ body, ∃ pc, parentAt e.before pc) := by
  obtain ⟨_,_,sel,ip⟩ := parentInstruction_source record
  let ioctlPath := wrapperPath ⟨Img.Fn.f_4000e0.fn,Img.place_f_4000e0⟩ 0 6
  have safe : NoExceptionalIncoming ioctlPath := ioctl_wrapper_of_transfers coverage
  obtain ⟨past,rows,split,trace,seen⟩ := safe.visible_history inv
    (fun j hj => (by decide +kernel : ∀ j : Fin ioctlPath.steps, ioctlPath.pc (j.val+1) ≠ 0x400000) ⟨j,hj⟩)
    (Nat.le_refl _) ⟨_,Control.activeContext sel.1 sel.2,ip⟩
  have path : WrapperIssuePrefix ioctlPrelude h issue := wrapper_issue_prefix ioctlPrelude inv record
    (tail := [0x4000e3,0x4000e8,0x4000eb,0x4000ee,0x4000f1]) rfl (by decide) (by decide)
    ⟨past,rows,split,trace,seen⟩ push
  cases path with
  | @push pre s i u body c j split src live call direct target seq visible first _ _ _ _ =>
    obtain ⟨row,_,atRow,_⟩ := gateCallSite_of_length direct
    have callers := relative_source_listed (atRow ▸ row.control.1) (atRow ▸ row.control.2.1)
      (by decide) (by decide) target
    have only : gateDirectSources ioctlPrelude.entry.toNat = [0x402efc] := by decide +kernel
    have pc : s.RIP = 0x402efc := BitVec.toNat_inj.mp (List.mem_singleton.mp (only ▸ callers))
    have safeCaller : NoExceptionalIncoming ioctlCallBlock.path := ioctl_caller_of_transfers coverage
    obtain ⟨a,setup,begin,pcs,shown⟩ := safeCaller.visible_history src
      (fun j hj => (by decide +kernel : ∀ j : Fin ioctlCallBlock.steps, ioctlCallBlock.pc (j.val+1) ≠ 0x400000) ⟨j,hj⟩)
      (Nat.le_refl _) ⟨_,Control.activeContext live.1 live.2,pc⟩
    exact ⟨pre,s,i,u,body,a,setup,split,live,pc,call,first,seq,begin,pcs,shown,visible⟩

/-- The pending Linux descriptor and operands now need only the recorded
issue and the fact that the first reply has not yet occurred. -/
theorem attest_ioctl_pending_from_issue {h issue delay r w} (inv : Invariant installed (h ++ issue :: delay) r w)
    (record : parentInstruction issue = some ioctlPrelude.issue) (coverage : GateTransferCoverage)
    (push : WrapperEntryPush ioctlPrelude.entry) (wait : ∀ e ∈ delay, ∀ a, e.decision ≠ .reply a) :
    ∃ c : KernelData.PendingSyscall r.external pid1,
      r.external.pendingSyscall? pid1 = some c ∧ Engine.syscallNumber c.entry.context = 16 ∧
      c.entry.returnPoint.rip = 0x4000f8 ∧ c.entry.context.get .rsp = 0x4479c8 ∧
      (Engine.syscallArguments c.entry.context).arg1 = issue.before.regValue .rdi ∧
      (Engine.syscallArguments c.entry.context).arg2 = issue.before.regValue .rsi ∧
      (Engine.syscallArguments c.entry.context).arg3 = issue.before.regValue .rdx := by
  obtain ⟨v,snap⟩ := inv.prefix h.length issue (by simp)
  have src : Invariant installed h issue.before v := by simpa using snap
  obtain ⟨pre,s,i,u,body,_,_,split,live,caller,call,first,_,_,_,_,_⟩ := attest_ioctl_issue_prefix src record coverage push
  obtain ⟨j,run,_,ip⟩ := parentInstruction_source record
  cases issue with
  | mk t d z es =>
    change d = .run j at run
    subst d
    rw [split] at inv
    obtain ⟨c,pending,nr,ret,sp,fd,cmd,arg,_⟩ := ioctl_pending_at_reply inv live caller call first ip wait
    exact ⟨c,pending,nr,ret,sp,fd,cmd,arg⟩

/-- At the actual pending ioctl, recover its issuing edge and saved registers
through the scheduler delay. The source can be any reached pending ioctl. -/
theorem attest_ioctl_saved_operands (coverage : GateTransferCoverage) (machine : ReachedMachineInv)
    (issued : SavedEntryIssue) {h s w} (inv : Invariant installed h s w)
    (p : KernelData.PendingSyscall s.external pid1) (pending : s.external.pendingSyscall? pid1 = some p)
    (number : Engine.syscallNumber p.entry.context = 16) :
    ∃ pre issue delay, h = pre ++ issue :: delay ∧ parentInstruction issue = some ioctlPrelude.issue ∧
      (∀ e ∈ delay, ∀ a, e.decision ≠ .reply a) ∧ p.entry.returnPoint.rip = 0x4000f8 ∧
      p.entry.context.get .rsp = 0x4479c8 ∧ (Engine.syscallArguments p.entry.context).arg1 = issue.before.regValue .rdi ∧
      (Engine.syscallArguments p.entry.context).arg2 = issue.before.regValue .rsi ∧
      (Engine.syscallArguments p.entry.context).arg3 = issue.before.regValue .rdx := by
  obtain ⟨lookup,phase,_⟩ := Contracts.Attempt.ref_task p
  have saved : Contracts.Reply.SavedEntry s p.entry := ⟨p.task,lookup,.inl phase⟩
  obtain ⟨pre,e,delay,_,cut,loc,quiet,_⟩ := attest_saved_interval true issued
    (fun src q hit n ran => (attest_ioctl_reply_selected src (machine src) q hit n ran).1)
    inv (machine inv) saved number
  have record : parentInstruction e = some ioctlPrelude.issue := loc
  have push : WrapperEntryPush ioctlPrelude.entry := measured_wrapper_entry_push coverage machine (by decide)
  obtain ⟨q,found,_,rest⟩ := attest_ioctl_pending_from_issue (cut ▸ inv) record coverage push quiet
  cases Option.some.inj (pending.symm.trans found)
  exact ⟨pre,e,delay,cut,record,quiet,rest⟩

end ProvableZdr.Gate.Proof.Receive
