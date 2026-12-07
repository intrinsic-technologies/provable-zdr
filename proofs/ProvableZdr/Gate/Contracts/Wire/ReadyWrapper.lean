import ProvableZdr.Gate.Contracts.Wire.ReadyReply
import ProvableZdr.Gate.Contracts.CallSetup.WrapperReturn
import ProvableZdr.Gate.Contracts.CallSetup.WrapperRows

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess

/-- A returning write changes only the socket table. The pending entry and
every byte of the wrapper's pushed return address survive the handler. -/
theorem socket_wrapper_handler {p : SyscallPrelude} {f : CallFrame} {h s w} (inv : Invariant installed h s w)
    {caller : KernelData.PendingSyscall s.external pid1} {answers value events} {final : KernelData}
    (pending : s.external.pendingSyscall? pid1 = some caller)
    (run : Syscalls.execute s.external (Engine.syscallNumber caller.entry.context)
      (Engine.syscallArguments caller.entry.context) answers (Engine.cpuInfo P) = .ok ⟨.returns value,final,events⟩)
    (sockets : final = {s.external with sockets := final.sockets}) (refresh : caller.task.rseqNotify = false) :
    ReturningWrapperHandler p f s answers := by
  intro old lookup nr out dispatch
  obtain rfl := Option.some.inj (lookup.symm.trans pending)
  rw [← nr,run] at dispatch
  cases dispatch
  have task : s.external.task? pid1 = some old.task := Option.get_mem old.present
  have present : final.task? pid1 = some old.task := by rw [sockets]; exact task
  have selected : final.current = some pid1 := by rw [sockets]; exact old.selected
  obtain ⟨c,newLookup,same,ent⟩ := pendingSyscall?_of selected present (Cleanup.phase_of_pending old)
  refine ⟨value,rfl,c,newLookup,ent,same ▸ inv.endpoint.pid1Quiet.not_pending task,same ▸ refresh,?_⟩
  intro saved j bound
  change Control.gateByte {s with external := final} _ = _
  rw [sockets]
  exact saved j bound

/-- On a measured CALL to the write wrapper, the computed socket result
determines the caller's return slot at RET and the destination of the next run. -/
theorem ready_wrapper_return {h s i u body t j v issueEvents delay r answers z replyEvents w}
    (inv : Invariant installed ((h ++ ⟨s,.run i,u,[]⟩ :: body) ++ ⟨t,.run j,v,issueEvents⟩ :: delay) r w)
    (active : Control.selected s) (call : Ordinary pid1 s i u)
    (direct : gateCallLength s.RIP.toNat = some 5) (target : relativeBranchAt s.RIP.toNat = some writePrelude.entry)
    (lo : 0x408000 ≤ (pushAddr s).toNat) (hi : (pushAddr s).toNat + 8 ≤ 0x554728)
    (firstIssue : ∀ e ∈ body, parentInstruction e ≠ some writePrelude.issue)
    (peer : ∀ e ∈ body, WrapperPeer ⟨⟨s,.run i,u,[]⟩,5⟩ e)
    (atIssue : Control.selected t) (ip : t.RIP = writePrelude.issue)
    (firstReply : ∀ e ∈ delay, ∀ a, e.decision ≠ .reply a)
    {caller : KernelData.PendingSyscall r.external pid1} {value events final}
    (pending : r.external.pendingSyscall? pid1 = some caller)
    (run : Syscalls.execute r.external (Engine.syscallNumber caller.entry.context)
      (Engine.syscallArguments caller.entry.context) answers (Engine.cpuInfo P) = .ok ⟨.returns value,final,events⟩)
    (sockets : final = {r.external with sockets := final.sockets}) (refresh : caller.task.rseqNotify = false)
    (reply : Engine.step P r (.reply answers) = .next z replyEvents) :
    let f : CallFrame := ⟨⟨s,.run i,u,[]⟩,5⟩
    Control.selected z ∧ z.RIP = 0x400170 ∧ SlotSaved z f ∧ stackPtr z = f.slot ∧
      Readable z.external (stackPtr z) 8 ∧ stackTop z = f.continuation ∧
      ∀ {hist u' i' es'}, Control.MachineControl hist z → Engine.step P z (.run i') = .next u' es' →
        u'.RIP = f.continuation ∧ stackPtr u' = stackPtr s ∧ u'.external = z.external := by
  let f : CallFrame := ⟨⟨s,.run i,u,[]⟩,5⟩
  have handler := socket_wrapper_handler (p := writePrelude) (f := f) inv pending run sockets refresh
  obtain ⟨sel,ret,saved,sp,read,word⟩ := call_to_reply_ret writePrelude inv active call direct target lo hi
    firstIssue peer atIssue ip firstReply reply handler
  exact ⟨sel,ret,saved,sp,read,word,fun machine step => wrapper_ret_to_continuation writePrelude machine sel sp word ret step⟩

end ProvableZdr.Gate.Contracts.Wire
