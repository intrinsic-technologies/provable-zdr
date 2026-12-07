import ProvableZdr.Gate.Contracts.CallSetup.WrapperIssuePrefix

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86.UserProcess

set_option maxRecDepth 8192

/-- Issue-time reconstruction for every prelude measured in the gate proof.
No post-issue edge is needed, even for a syscall that later blocks. -/
theorem measured_wrapper_issue_prefix (p : SyscallPrelude) (listed : p ∈ measuredPreludes)
    (coverage : GateTransferCoverage) (push : WrapperEntryPush p.entry)
    {h issue w} (inv : Invariant installed h issue.before w) (record : parentInstruction issue = some p.issue) :
    WrapperIssuePrefix p h issue := by
  obtain ⟨_,_,sel,ip⟩ := parentInstruction_source record
  have walk := wrapper_issue_history p listed coverage inv ⟨_,Control.activeContext sel.1 sel.2,ip⟩
  have static : (∃ tail, p.sites = p.entry :: tail) ∧ p.issue ∉ p.sites ∧ p.entry ≠ 0x400000 := by
    simp only [measuredPreludes,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨⟨_,rfl⟩,by decide,by decide⟩
  obtain ⟨⟨tail,sites⟩,apart,away⟩ := static
  exact wrapper_issue_prefix p inv record sites apart away walk push

/-- Measured direct callers of the write, getrandom and mmap wrappers. -/
theorem wrapper_issue_callers :
    gateDirectSources 0x400160 = [0x40057f,0x400d8b,0x400e66,0x400f7d,0x40107b,0x40116a,0x4031e9,0x403379,0x405dcd] ∧
    gateDirectSources 0x400140 = [0x401453] ∧ gateDirectSources 0x4002e0 = [0x400a7a] := by decide +kernel

/-- Identify the same task and entry at the original issue, including for a
consumer whose saved-entry predicate also allows a blocked retry. -/
theorem WrapperIssuePrefix.pending {p h issue w entry} (origin : WrapperIssuePrefix p h issue)
    (inv : Invariant installed h issue.before w)
    (step : Engine.step P issue.before issue.decision = .next issue.after issue.events)
    (saved : ∃ t, issue.after.external.task? pid1 = some t ∧
      (t.phase = .syscall entry ∨ ∃ reason, t.phase = .blocked entry reason)) :
    ∃ t, issue.after.external.current = some pid1 ∧ issue.after.external.task? pid1 = some t ∧
      t.phase = .syscall entry ∧ entry.returnPoint.rip = p.issue + 2 := by
  cases origin with
  | push _ _ _ _ _ _ _ _ _ _ choice active pc =>
    obtain ⟨task,ent,cur,lookup,phase,_,_,ret,_,_⟩ := syscall_issues_context
      inv.endpoint.refined.machine active (pc ▸ p.measured) (choice ▸ step)
    obtain ⟨other,found,previous | ⟨reason,blocked⟩⟩ := saved
    · cases Option.some.inj (lookup.symm.trans found)
      cases Task.Phase.syscall.inj (phase.symm.trans previous)
      exact ⟨task,cur,lookup,phase,by rw [ret,pc]; rfl⟩
    · cases Option.some.inj (lookup.symm.trans found)
      rw [phase] at blocked
      contradiction

end ProvableZdr.Gate.Proof.CallSetup
