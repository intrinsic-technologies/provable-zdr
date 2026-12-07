import ProvableZdr.Gate.Contracts.CallSetup.WrapperPrelude
import ProvableZdr.Gate.Contracts.CallSetup.PendingFrame
import ProvableZdr.Gate.Contracts.CallSetup.SavedReadable
import ProvableZdr.Gate.Contracts.CallSetup.SyscallResume
import ProvableZdr.Gate.Contracts.CallSetup.RetStep

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess

/-- The handler obligation concerns one pending syscall and one saved word.
A returning read or getrandom can discharge it with its actual output range. -/
def WrapperReplyFrame (p : SyscallPrelude) (f : CallFrame) (r z : KernelState) : Prop :=
  ∀ caller : KernelData.PendingSyscall r.external pid1,
    r.external.pendingSyscall? pid1 = some caller → Engine.syscallNumber caller.entry.context = p.number →
    SlotSaved r f → Control.selected z ∧ z.RIP = caller.entry.returnPoint.rip ∧
      stackPtr z = caller.entry.context.get .rsp ∧ SlotSaved z f

/-- The syscall-specific premise is about the handler result itself. Its
caller entry and saved bytes are compared across the handler kernel update. -/
def ReturningWrapperHandler (p : SyscallPrelude) (f : CallFrame) (s : KernelState)
    (answers : List Syscalls.Answer) : Prop :=
  ∀ old : KernelData.PendingSyscall s.external pid1,
    s.external.pendingSyscall? pid1 = some old → Engine.syscallNumber old.entry.context = p.number →
    ∀ out, Syscalls.execute s.external p.number (Engine.syscallArguments old.entry.context) answers
      (Engine.cpuInfo P) = .ok out →
      ∃ value, out.outcome = .returns value ∧
        ∃ c : KernelData.PendingSyscall out.kernel pid1, out.kernel.pendingSyscall? pid1 = some c ∧
          c.entry = old.entry ∧ c.task.signalPending = false ∧ c.task.rseqNotify = false ∧
          (SlotSaved s f → SlotSaved {s with external := out.kernel} f)

/-- Invert the actual accepted reply, identify its raw syscall result and
restore the pending parent's saved registers and return word. -/
theorem wrapper_reply_frames {p f h s w z es answers} (inv : Invariant installed h s w)
    (handler : ReturningWrapperHandler p f s answers)
    (reply : Engine.step P s (.reply answers) = .next z es) : WrapperReplyFrame p f s z := by
  intro old pending nr saved
  have allow := inv.endpoint.pid1Process.seccomp old
  simp only [Engine.step,old.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,
    ite_false,pending,Engine.replySyscall,allow,nr] at reply
  split at reply
  · rename_i stop _
    cases stop <;> contradiction
  · rename_i out dispatch
    obtain ⟨v,returned,c,found,same,quiet,notify,bytes⟩ := handler old pending nr out dispatch
    obtain ⟨sel,ip,sp,kept⟩ := syscall_resume_slot found returned quiet notify (bytes saved) reply
    exact ⟨sel,same ▸ ip,same ▸ sp,kept⟩

/-- Observe the direct CALL, the first wrapper SYSCALL, its pending interval
and the first reply. A returning handler which frames the pushed slot leaves
the selected parent at its RET with the caller's word readable at RSP. -/
theorem call_to_reply_ret (p : SyscallPrelude) {h s i u body t j v issueEvents delay r answers z replyEvents w}
    (inv : Invariant installed ((h ++ ⟨s,.run i,u,[]⟩ :: body) ++ ⟨t,.run j,v,issueEvents⟩ :: delay) r w)
    (active : Control.selected s) (call : Ordinary pid1 s i u)
    (direct : gateCallLength s.RIP.toNat = some 5) (target : relativeBranchAt s.RIP.toNat = some p.entry)
    (lo : 0x408000 ≤ (pushAddr s).toNat) (hi : (pushAddr s).toNat + 8 ≤ 0x554728)
    (firstIssue : ∀ e ∈ body, parentInstruction e ≠ some p.issue)
    (peer : ∀ e ∈ body, WrapperPeer ⟨⟨s,.run i,u,[]⟩,5⟩ e)
    (atIssue : Control.selected t) (ip : t.RIP = p.issue)
    (firstReply : ∀ e ∈ delay, ∀ a, e.decision ≠ .reply a)
    (reply : Engine.step P r (.reply answers) = .next z replyEvents)
    (handler : ReturningWrapperHandler p ⟨⟨s,.run i,u,[]⟩,5⟩ r answers) :
    let f : CallFrame := ⟨⟨s,.run i,u,[]⟩,5⟩
    Control.selected z ∧ z.RIP = p.issue + (2 : BitVec 64) ∧ SlotSaved z f ∧ stackPtr z = f.slot ∧
      Readable z.external (stackPtr z) 8 ∧ stackTop z = f.continuation := by
  let push : Edge := ⟨s,.run i,u,[]⟩
  let f : CallFrame := ⟨push,5⟩
  let issue : Edge := ⟨t,.run j,v,issueEvents⟩
  let before := h ++ push :: body
  let after := before ++ issue :: delay
  change Invariant installed after r w at inv
  obtain ⟨wt,earlier⟩ := inv.prefix before.length issue (by simp [after])
  have src : Invariant installed before t wt := by simpa [after,issue] using earlier
  obtain ⟨issueStep,path⟩ := last_segment (e := issue) inv.reached
  obtain ⟨task,entry,selected,found,phase,sp,nr,rip,bytes⟩ :=
    call_to_syscall_context p src active call direct target lo hi firstIssue peer atIssue ip issueStep
  obtain ⟨cur,lookup,preserved⟩ := pending_before_reply path selected found phase firstReply
  obtain ⟨caller,pending,_,entryEq⟩ := pendingSyscall?_of cur lookup phase
  obtain ⟨user,returned,rsp,kept⟩ := wrapper_reply_frames inv handler reply caller pending (entryEq ▸ nr) (preserved f bytes)
  have dest := returned.trans ((congrArg (fun (e : SyscallEntry) => e.returnPoint.rip) entryEq).trans rip)
  have top := rsp.trans ((congrArg (fun (e : SyscallEntry) => e.context.get .rsp) entryEq).trans sp)
  exact ⟨user,dest,kept,top,top.symm ▸ kept.readable user.1,kept.stackTop_eq user top⟩

/-- Execute the wrapper's measured RET after the returning reply. -/
theorem wrapper_ret_to_continuation (p : SyscallPrelude) {h z u i es} {f : CallFrame} (m : Control.MachineControl h z)
    (active : Control.selected z) (sp : stackPtr z = f.slot) (word : stackTop z = f.continuation)
    (ret : z.RIP = p.issue + (2 : BitVec 64))
    (run : Engine.step P z (.run i) = .next u es) :
    u.RIP = f.continuation ∧ stackPtr u = stackPtr f.edge.before ∧ u.external = z.external := by
  have site : WrapperRetSite z.RIP := ret ▸ p.retSite
  obtain ⟨ip,stack,back⟩ := gate_ret_step m active site.1 site.2.1 site.2.2 run
  refine ⟨ip.trans word,stack.trans ?_,back⟩
  rw [sp]
  change (stackPtr f.edge.before : BitVec 64) - (8 : BitVec 64) + (8 : BitVec 64) = stackPtr f.edge.before
  exact BitVec.sub_add_cancel _ _

end ProvableZdr.Gate.Proof.CallSetup
