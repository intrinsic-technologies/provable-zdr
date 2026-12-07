import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedInterval
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4NativeHandlers
import ProvableZdr.Gate.Proof.Sub.KfFields.PendingCurrent
import ProvableZdr.Gate.Contracts.Attempt.Wait

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The first edge producing a parked continuation really reports the saved syscall's
number, arguments and returned value. A blocked source can reach this point only on
PID 1's own resume; a pending source would require a reply on its own CPU. -/
theorem parked_return_call {h s w d u es task entry value} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (was : s.external.task? pid1 = some task)
    (carries : Coverage.Carries task.phase entry) (step : Engine.step P s d = .next u es)
    (parked : ParkedWith u (entry.complete value)) :
    (Edge.mk s d u es).call = some ⟨pid1,(Engine.syscallNumber entry.context).toNat,
      Engine.syscallArguments entry.context,some value.toInt⟩ := by
  obtain ⟨next,now,phase⟩ := parked
  have visible := Pid1Stack.scrub_of_parked now phase
  rcases carries with pending | ⟨wait,blocked⟩ | ⟨code,intr⟩
  · have cur := KfFields.PendingCurrent.of_prefix inv src.prefixMachine was pending
    by_cases replying : ∃ a, d = .reply a
    · obtain ⟨a,rfl⟩ := replying
      obtain ⟨call,found,_,same⟩ := pendingSyscall?_of cur was pending
      simp [Edge.call,cur,found,same,now,phase,Contracts.Attempt.complete_rax]
    · obtain ⟨_,keep,_⟩ := CallSetup.pending_nonreply_frame cur was pending
        (fun a eq => replying ⟨a,eq⟩) step
      cases Option.some.inj (keep.symm.trans now)
      cases pending.symm.trans phase
  · have resumed : ∃ a, d = .resume pid1 a := by
      refine Classical.byContradiction fun missing => ?_
      have other : ∀ a, d ≠ .resume pid1 a := fun a eq => missing ⟨a,eq⟩
      obtain ⟨old,atPid,saved⟩ := Extra.KernelStop.wait4_blocked_kept_of_handlers
        Extra.KernelStop.Wait4Handler.native_handlers inv src step was blocked other
      rcases saved with phase | ⟨w,phase⟩ | ⟨code,phase⟩ <;> simp [Control.scrubContext,atPid,phase] at visible
    obtain ⟨a,rfl⟩ := resumed
    simp [Edge.call,was,blocked,now,phase,Contracts.Attempt.complete_rax]
  · exact (src.machine.pid1Ctx.not_interrupted was intr).elim

/-- The two wrapper return PCs determine the number of the measured syscall.
Checking the finite table includes the wraparound arithmetic of the 64-bit RIP. -/
theorem wire_number_of_return {entry : SyscallEntry} (measured : Coverage.MeasuredEntry entry) :
    (entry.returnPoint.rip.toNat = ReleasePC.readRet → (Engine.syscallNumber entry.context).toNat = 0) ∧
    (entry.returnPoint.rip.toNat = ReleasePC.writeRet → (Engine.syscallNumber entry.context).toNat = 1) := by
  obtain ⟨pc,ret,regs,_⟩ := measured
  let check (r : Nat × Nat) := (((BitVec.ofNat 64 r.1) + 2).toNat = ReleasePC.readRet → r.2 = 0) ∧
    (((BitVec.ofNat 64 r.1) + 2).toNat = ReleasePC.writeRet → r.2 = 1)
  have ok := List.all_eq_true.mp
    (show Coverage.syscallRows.all (fun r => decide (check r)) = true by decide +kernel) _ regs.row
  have facts := of_decide_eq_true ok
  simpa [ret,check] using facts

end ProvableZdr.Gate.Proof.Sub.ParkedPid1
