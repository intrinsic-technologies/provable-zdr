import ProvableZdr.Gate.Proof.Pid1Prov.Open
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ChildWaits

namespace ProvableZdr.Gate.Proof.Sub.ChildReadEnds
open Spec Spec.Gate LinuxUser

/-- The position needed from the post-fork region for EngineReplay S1.
The PC is the issuing SYSCALL reconstructed from PID 1's saved entry, including
when another task is selected. The fork wrapper starts at `0x400200`. -/
def LiveChildBlockedPC : Prop :=
  ∀ {h s w tid t task entry wait}, Invariant installed h s w → SourceFacts h s → tid ≠ pid1 →
    s.external.task? tid = some t → s.external.task? pid1 = some task →
    task.phase = .blocked entry wait → 0x400200 ≤ (Pid1Prov.savedIssueContext entry).RIP.toNat

/-- All wrappers for the other possible waits precede the fork wrapper. -/
private theorem earlierWrappers :
    ∀ row ∈ Coverage.syscallRows, row.2 ∈ [0, 1, 20, 34, 42] → row.1 < 0x400200 := by decide

/-- S1 from the saved PC alone. The kernel classifies the wait and the measured row
connects its syscall number to that PC. -/
theorem pid1ChildWaits_of_blockedPC (position : LiveChildBlockedPC) : Pid1ChildWaits := by
  intro h s w tid t task entry wait inv src other live found phase
  by_cases sleep : ∃ sl, wait = .sleep sl
  · exact .inl sleep
  by_cases child : ∃ tg a u, wait = .child tg a u
  · exact .inr child
  have kinds := blocked_number src found phase (fun sl eq => sleep ⟨sl, eq⟩)
    (fun tg a u eq => child ⟨tg, a, u, eq⟩)
  obtain ⟨pc, ret, regs, _, _⟩ := src.machine.pid1Ctx.blocked found phase
  have issue : (Pid1Prov.savedIssueContext entry).RIP = pc := by
    change entry.returnPoint.rip - 2 = pc
    rw [ret]
    exact BitVec.add_sub_cancel _ _
  have lower := position inv src other live found phase
  rw [issue] at lower
  exact (Nat.not_lt_of_ge lower (earlierWrappers _ regs.row kinds)).elim

end ProvableZdr.Gate.Proof.Sub.ChildReadEnds
