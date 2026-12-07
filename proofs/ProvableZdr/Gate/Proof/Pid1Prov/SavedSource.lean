import ProvableZdr.Gate.Proof.Pid1Prov.IssueSource
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census.Prov CallSetup Contracts.Reply

/-- Locate the instruction that saved a pending or blocked entry and recover its actual table row. -/
theorem savedTable_of_parent {h s w entry} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (saved : SavedEntry s entry)
    (parent : (savedIssueContext entry).RIP.toNat ∉ childIssues) :
    HoldsAt gateTable h s (savedIssueContext entry) := by
  obtain ⟨pre,e,tail,span⟩ := entry_interval inv.reached saved
  obtain ⟨v,prior⟩ := inv.prefix pre.length e (by simp [span.split])
  have source : Invariant installed pre e.before v := by simpa [span.split] using prior
  have mi := machines e (by simp [span.split])
  obtain ⟨_,record,_⟩ := span.issuedSaved source mi
  obtain ⟨i,decision,on,_⟩ := parentInstruction_source record
  rcases Census.pid1_run_row_or_syscall source on (decision ▸ span.step) with row | ⟨t,en,found,phase,issue⟩
  · obtain ⟨t,held,was⟩ := span.after
    exact (span.before ⟨t,row.task ▸ held,was⟩).elim
  · obtain ⟨old,held,tag | ⟨wait,tag⟩⟩ := span.after
    all_goals obtain rfl := Option.some.inj (held.symm.trans found)
    · obtain rfl := Task.Phase.syscall.inj (tag.symm.trans phase)
      have ip : (savedIssueContext entry).RIP = e.before.RIP := by
        change entry.returnPoint.rip - 2 = _
        rw [issue.ret]; exact BitVec.add_sub_cancel _ _
      apply savedIssue_of_table (h := pre) issue _ h s
      apply issueTable_of_parent source _ _ on issue.site (ip ▸ parent)
      · intro front a rest split
        exact past (pre := front) (post := rest ++ e :: tail) (by simp [span.split,split])
      · intro a member
        exact machines a (span.split ▸ List.mem_append_left _ member)
    · rw [phase] at tag; contradiction

/-- At every pending open the four measured wrappers put the pathname inside a single page
and select a non-path-only open. The proof uses only the source archive. -/
theorem pendingOpenFlagsAndPage_of_table {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (past : PriorTransfers h) (machines : ∀ e ∈ h, MachineInv e.before)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 2) :
    (Engine.syscallArguments call.entry.context).arg1.toNat % 4096 + 16 ≤ 4096 ∧
      (LinuxUser.Syscalls.Files.Open.Arguments.decode (Engine.syscallArguments call.entry.context)).toRequest.pathOnly = false := by
  obtain ⟨_,held,tag⟩ := pendingSyscall_lookup call
  obtain ⟨pc,_,ret,row,_⟩ := Coverage.pid1SiteNumbers_of_ctx mi.pid1Ctx _ _ held tag 2 (by rw [nr]; rfl)
  have rows : ∀ p ∈ Coverage.syscallRows, p.2 = 2 → p.1 ∉ childIssues := by decide +kernel
  have parent : (savedIssueContext call.entry).RIP.toNat ∉ childIssues := by
    change (call.entry.returnPoint.rip-2).toNat ∉ childIssues
    rw [ret]; change (pc+2-2).toNat ∉ childIssues
    rw [BitVec.add_sub_cancel]; exact rows _ row rfl
  have facts := savedTable_of_parent inv past machines ⟨_,held,Or.inl tag⟩ parent
  exact (privconst% ProvableZdr.Gate.Proof.Pid1Prov.Open ProvableZdr.Gate.Proof.Pid1Prov.savedOpen) mi call nr facts

end ProvableZdr.Gate.Proof.Pid1Prov
