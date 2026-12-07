import ProvableZdr.Gate.Contracts.CallSetup.WrapperSolo
import ProvableZdr.Gate.Contracts.CallSetup.PendingFrame
import ProvableZdr.Gate.Contracts.Wire.AttestIoctlPrelude
import ProvableZdr.Gate.Contracts.Wire.AttestEntry

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs CryptoBridge

/-- Follow the dispatcher's measured CALL, SYSCALL and first pending interval.
The descriptor and two ioctl operands are captured from the issuing registers. -/
theorem ioctl_pending_at_reply {h s i u body t j v issued delay r w}
    (inv : Invariant installed ((h ++ ⟨s,.run i,u,[]⟩ :: body) ++ ⟨t,.run j,v,issued⟩ :: delay) r w)
    (active : Control.selected s) (pc : s.RIP = 0x402efc) (call : Ordinary pid1 s i u)
    (firstIssue : ∀ e ∈ body, parentInstruction e ≠ some 0x4000f6)
    (ip : t.RIP = 0x4000f6) (firstReply : ∀ e ∈ delay, ∀ a, e.decision ≠ .reply a) :
    ∃ c : KernelData.PendingSyscall r.external pid1,
      r.external.pendingSyscall? pid1 = some c ∧ Engine.syscallNumber c.entry.context = 16 ∧
      c.entry.returnPoint.rip = 0x4000f8 ∧ c.entry.context.get .rsp = 0x4479c8 ∧
      (Engine.syscallArguments c.entry.context).arg1 = t.regValue .rdi ∧
      (Engine.syscallArguments c.entry.context).arg2 = t.regValue .rsi ∧
      (Engine.syscallArguments c.entry.context).arg3 = t.regValue .rdx ∧
      ∃ task, t.external.task? pid1 = some task ∧ c.task.rseqNotify = task.rseqNotify := by
  let push : Edge := ⟨s,.run i,u,[]⟩
  let issue : Edge := ⟨t,.run j,v,issued⟩
  let before := h ++ push :: body
  obtain ⟨wt,earlier⟩ := inv.prefix before.length issue (by change (before ++ issue :: delay)[before.length]? = some issue; simp)
  change Invariant installed ((before ++ issue :: delay).take before.length) issue.before wt at earlier
  have src : Invariant installed before t wt := by simpa [issue] using earlier
  obtain ⟨wk,beginning⟩ := src.prefix h.length push (by simp [before])
  have ep : Endpoint installed h s wk := by simpa [before,push] using beginning.endpoint
  have stack := ep.refined.machine.dispatcher.stack _ (Control.activeContext active.1 active.2)
    (.inl (by change 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4; rw [pc]; decide))
  have sp : s.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp stack
  have slot : pushAddr s = 0x4479c8 := by change s.regValue .rsp - 8 = _; rw [sp]; rfl
  have direct : gateCallLength s.RIP.toNat = some 5 := by rw [pc]; decide +kernel
  have target : relativeBranchAt s.RIP.toNat = some ioctlPrelude.entry := by rw [pc]; decide +kernel
  have solo := dispatcher_solo ep active (by rw [pc]; decide +kernel)
  obtain ⟨user,peers⟩ := call_wrapper_peers_of_solo ioctlPrelude src solo call direct target firstIssue
  obtain ⟨issueStep,path⟩ := last_segment (e := issue) inv.reached
  obtain ⟨task,entry,cur,found,phase,saved,nr,ret,_⟩ := call_to_syscall_context ioctlPrelude src
    active call direct target (by rw [slot]; decide) (by rw [slot]; decide) firstIssue
    (fun e mem => peers e mem _) user ip issueStep
  obtain ⟨selected,lookup,_⟩ := pending_before_reply path cur found phase firstReply
  obtain ⟨c,pending,taskEq,entryEq⟩ := pendingSyscall?_of selected lookup phase
  refine ⟨c,pending,entryEq ▸ nr,entryEq ▸ ret,entryEq ▸ saved.trans slot,?_⟩
  obtain ⟨old,atOld,model⟩ := attestation_syscall_entry src user ip j
  have actual : v = Syscall.pending t pid1 old j.bits := (Step.Result.next.inj (issueStep.symm.trans model)).1
  have sameTask : task = {old with phase := .syscall (Syscall.entryOf (attemptState t j.bits))} := by
    change v.external.task? pid1 = some task at found
    rw [actual] at found
    simpa [Syscall.pending,Syscall.entryOf,task?_setTask] using found.symm
  have sameEntry : entry = Syscall.entryOf (attemptState t j.bits) :=
    by rw [sameTask] at phase; exact (Task.Phase.syscall.inj phase).symm
  rw [entryEq,sameEntry]
  refine ⟨?_,?_,?_,old,atOld,by rw [taskEq,sameTask]⟩
  all_goals
    change (Syscall.afterSyscall (attemptState t j.bits)).GPR[_] = t.GPR[_]
    rw [Syscall.afterSyscall_gpr,Vector.getElem_set_ne _ _ (by decide),Vector.getElem_set_ne _ _ (by decide)] <;> rfl

end ProvableZdr.Gate.Contracts.Wire
