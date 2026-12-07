import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.InterleavingLive
import ProvableZdr.Gate.Contracts.Launch.WaitCallRegisters

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUser.Machine Sub.Kept

/-- Checking the measured syscall rows against both live-child control regions
leaves close, wait4, kill and clock_nanosleep. -/
theorem interleavingCalls {h s w i q tid z} (inv : Invariant installed h s w)
    (active : Pid1OpenSites.Launch.Active h i q) (child : q.child = some tid)
    (turn : beforeChild (history h) q tid z) {c} (call : z.call = some c) (pid : c.tid = pid1) :
    c.nr ∈ [3,61,62,230] := by
  obtain ⟨pre,tail,_,cut,before,out,t,has⟩ := interleavingLive inv active child turn
  obtain ⟨task,en,found,saved,num,_⟩ := pid1_call_entry call pid
  have carries : Coverage.Carries task.phase en := saved.imp_right Or.inl
  have info : Coverage.MeasuredEntry en := saved.elim (before.machineInv.pid1Ctx.pending found)
    (fun ⟨wait,ph⟩ => before.machineInv.pid1Ctx.blocked found ph)
  obtain ⟨site,ret,regs,_⟩ := info
  have ip : (Pid1Prov.savedIssueContext en).RIP = site := by
    change en.returnPoint.rip - 2 = site
    rw [ret]; exact BitVec.add_sub_cancel _ _
  obtain ⟨p,mem,lo,hi,_⟩ := ChildReadEnds.ForkSlot.region before before.sourceFacts out has _
    (.inr ⟨_,_,found,carries,rfl⟩)
  have measured : ∀ row ∈ Coverage.syscallRows, ∀ p ∈ ChildReadEnds.forkWaitSpans,
      p.lo ≤ row.1 → row.1 ≤ p.hi → row.2 ∈ [3,61,62,230] := by decide +kernel
  rw [num]
  exact measured _ regs.row _ mem (ip ▸ lo) (ip ▸ hi)

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
