import ProvableZdr.Gate.Proof.Sub.MTruncate.OpenLifetime
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkSlotLive

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census Census.Prov Kept ChildReadEnds

/-- Every saved PID-1 call while its tracked child exists has an issue PC in
the measured fork-to-wait region, whose syscall rows exclude open. -/
theorem noLiveOpen_of_region : NoLiveOpen := by
  intro h s w tid t inv src child has ref
  obtain ⟨found, phase, _⟩ := Contracts.Attempt.ref_task ref
  have carries : Coverage.Carries ref.task.phase ref.entry := .inl phase
  obtain ⟨pc, ret, regs, _⟩ := Pid1Stack.measured_of_carries src.machine found carries
  have ip : (Pid1Prov.savedIssueContext ref.entry).RIP = pc := by
    change ref.entry.returnPoint.rip - 2 = pc
    rw [ret]
    exact BitVec.add_sub_cancel _ _
  obtain ⟨sp, mem, lo, hi, _⟩ := ForkSlot.region inv src child has _ (.inr ⟨_, _, found, carries, rfl⟩)
  rw [ip] at lo hi
  have rows : ∀ sp ∈ forkWaitSpans, ∀ r ∈ Coverage.syscallRows, sp.lo ≤ r.1 → r.1 ≤ sp.hi → r.2 ≠ 2 := by decide
  exact rows _ mem _ regs.row lo hi

/-- PID 1's truncating open leaves no physical task for the child outstanding at that edge. -/
theorem truncateGone_of_region {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    TruncateGone h s :=
  truncateGone_of_noLiveOpen noLiveOpen_of_region inv src

end ProvableZdr.Gate.Proof.Sub.MTruncate
