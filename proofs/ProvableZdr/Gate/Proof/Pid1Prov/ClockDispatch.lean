import ProvableZdr.Gate.Proof.Pid1Prov.Clock
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Contracts.Launch.DeadlinesSite

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs Contracts.Reply CallSetup Census.Prov CryptoBridge

/-- Recover all six syscall arguments from the source which issued this saved entry,
including its own archived facts for caller-dependent values. -/
theorem savedIssueSource {h s w entry} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (saved : SavedEntry s entry) :
    ∃ pre e tail v, h = pre ++ e :: tail ∧ Invariant installed pre e.before v ∧
      SourceFacts pre e.before ∧ Control.selected e.before ∧ Pid1Phase.Issued e.before entry := by
  obtain ⟨pre,e,tail,span⟩ := entry_interval inv.reached saved
  obtain ⟨v,arch⟩ := inv.prefix pre.length e (by simp [span.split])
  have prior : Invariant installed pre e.before v := by simpa [span.split] using arch
  obtain ⟨⟨mi,extra⟩,_⟩ := src.past span.split
  have earlier : History.EarlierAt Held pre := fun {front x rest} split =>
    src.past (pre := front) (tail := rest ++ e :: tail) (by simp [span.split,split])
  obtain ⟨_,seen,_⟩ := span.issuedSaved prior mi
  obtain ⟨i,run,on,_⟩ := parentInstruction_source seen
  rcases Census.pid1_run_row_or_syscall prior on (run ▸ span.step) with row | ⟨task,actual,found,ph,issued⟩
  · obtain ⟨t,hit,phase⟩ := span.after
    exact (span.before ⟨t,row.task ▸ hit,phase⟩).elim
  · obtain ⟨t,hit,pending | ⟨_,blocked⟩⟩ := span.after
    all_goals obtain rfl := Option.some.inj (hit.symm.trans found)
    · cases Task.Phase.syscall.inj (pending.symm.trans ph)
      exact ⟨pre,e,tail,v,span.split,prior,⟨mi,extra,earlier⟩,on,issued⟩
    · rw [ph] at blocked; contradiction

/-- The saved CLOCK_MONOTONIC entry refers to the concrete output buffer in the phase frame. -/
theorem savedClockArguments {h s w entry} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (saved : SavedEntry s entry) (back : entry.returnPoint.rip = 0x40032a) :
    (Engine.syscallArguments entry.context).arg1 = 1 ∧ (Engine.syscallArguments entry.context).arg2 = 0x447bb0 := by
  obtain ⟨pre,e,_,_,_,prior,archive,on,issued⟩ := savedIssueSource inv src saved
  have pc : e.before.RIP = 0x400328 := by
    let addr : BitVec 64 := e.before.RIP
    have eq : addr + 2 = 0x40032a := issued.ret.symm.trans back
    exact (BitVec.add_sub_cancel addr (2 : BitVec 64)).symm.trans (congrArg (fun x : BitVec 64 => x - 2) eq)
  obtain ⟨_,_,regs⟩ := callerAtIssue (b := (0x400328,Wrappers.pre400328)) (by decide +kernel) (by decide)
    prior archive.extra.transfers archive.prefixMachine on (by rw [pc]; rfl)
  rw [issued.arguments]
  exact ⟨regs .rdi,BitVec.toNat_inj.mp (clockBuffer_of_table prior archive.extra.transfers archive.prefixMachine on pc).1⟩

/-- Both possible returns expose their value in RAX and in the history observation.
The completed clock call resumes at the release wrapper's RET. -/
theorem clockDispatch_of_source {h s w answers u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 228)
    (back : call.entry.returnPoint.rip = 0x40032a) (step : Engine.step P s (.reply answers) = .next u es) :
    ∃ v : BitVec 64, (v = 0 ∨ v = Syscalls.Errno.EFAULT.result) ∧ u.regValue .rax = v ∧ u.RIP = 0x40032a ∧
      es = [] ∧ (Edge.mk s (.reply answers) u es).call =
        some ⟨pid1,228,Engine.syscallArguments call.entry.context,some v.toInt⟩ ∧
      u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨a1,a2⟩ := savedClockArguments inv src ⟨_,found,Or.inl phase⟩ back
  have noNotify := src.extra.prefixRest.noNotify pid1 call.task (Option.get_mem call.present)
  obtain ⟨_,v,_,_,_,_,result,_,_,state,events,record⟩ :=
    Launch.clock_reply_dispatch inv pending nr a1 a2 noNotify step
  refine ⟨v,result,?_,?_,events,record,?_⟩
  · rw [state]; change (call.entry.complete v).get .rax = v
    simp [SyscallEntry.complete,ThreadContext.get,ThreadContext.set]
  · rw [state]; exact back
  · rw [state]; rfl

end ProvableZdr.Gate.Proof.Pid1Prov
