import ProvableZdr.Gate.Proof.Machine.ForkHistory
import ProvableZdr.Gate.Proof.Pid1Prov.ForkCaller
import ProvableZdr.Gate.Contracts.CallSetup.CallOrigins
import ProvableZdr.Gate.Contracts.CallSetup.SyscallTransfers

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup

/-- The actual CALL to the fork wrapper pushes below the measured dispatcher
stack. Its continuation identifies the CALL in the release's instruction table. -/
private theorem stack_at_fork {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (active : Control.selected s) (pc : s.RIP = 0x400214) :
    (s.regValue .rsp).toNat = 0x4479c8 := by
  obtain ⟨_,f,mem,sp,ret,_⟩ := Pid1Prov.forkFrame_of_table inv past machines active pc
  obtain ⟨before,_,_,on,_,size⟩ := callStack_origin mem
  obtain ⟨row,member,site,len⟩ := gateCallSite_of_length size
  have exactCaller : ∀ x ∈ gateCallSites, BitVec.add x.pc (BitVec.ofNat 64 x.form.length) = 0x4037aa →
      x.pc = 0x4037a5 := by decide +kernel
  have loc := site.trans (exactCaller row member (by simpa only [CallFrame.continuation,site,len] using ret))
  obtain ⟨pre,tail,cut⟩ := List.append_of_mem before
  obtain ⟨v,prior⟩ := inv.prefix pre.length f.edge (by simp [cut])
  have saved := prior.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext on.1 on.2)
    (.inl (by change 0x4011b1 ≤ f.edge.before.RIP.toNat ∧ f.edge.before.RIP.toNat ≤ 0x4057e4
              rw [loc]; decide))
  have parent : f.edge.before.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp saved
  rw [sp]
  change (f.edge.before.regValue .rsp - 8).toNat = _
  rw [parent]; decide

/-- The selected pending fork's saved stack word is exactly the word in the
kernel copy range, including after network events or same-task scheduling. -/
theorem pending_fork_stack {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (past : PriorTransfers h) (machines : ∀ e ∈ h, MachineInv e.before)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 57) :
    (call.entry.context.get .rsp).toNat = 0x4479c8 := by
  apply ForkHistory.forkPending_of_issue (R := fun _ entry => (entry.context.get .rsp).toNat = 0x4479c8)
    (A := PriorTransfers) ?_ ?_ (fun _ old => old) inv mi machines past call nr
  · intro hist edge archive pre e post split
    exact archive (pre := pre) (post := post ++ [edge]) (by simp [split])
  · intro pre s w i u es prior archive earlier _ on pc _ step call
    have parent := stack_at_fork prior archive earlier on pc
    obtain ⟨t,en,_,found,pending,sp,_⟩ := syscall_issues_context prior.endpoint.refined.machine on
      (pc ▸ (by decide +kernel)) step
    obtain ⟨_,found',pending'⟩ := pendingSyscall_lookup call
    cases Option.some.inj (found.symm.trans found')
    cases Task.Phase.syscall.inj (pending.symm.trans pending')
    exact (congrArg BitVec.toNat sp).trans parent

end ProvableZdr.Gate.Proof.Extra.ChildTrack
