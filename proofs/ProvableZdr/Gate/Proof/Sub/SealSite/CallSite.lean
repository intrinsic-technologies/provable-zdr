import ProvableZdr.Gate.Proof.Sub.Kept.Row
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.SiteCaller
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Parked

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov Sub.Kept

/-- A PID-1 call's saved entry was issued at a measured SYSCALL of its number. -/
theorem call_site_of_machine {y : Edge} {c : Call} (mi : MachineInv y.before) (call : y.call = some c)
    (pid : c.tid = pid1) :
    ∃ task entry pc, y.before.external.task? pid1 = some task ∧ Coverage.Carries task.phase entry ∧
      entry.returnPoint.rip = pc + 2 ∧ (pc.toNat, c.nr) ∈ Coverage.syscallRows ∧
      Here y.before (Pid1Prov.savedIssueContext entry) ∧ (Pid1Prov.savedIssueContext entry).RIP = pc := by
  obtain ⟨task, entry, found, carries, nr⟩ := Pid1Entries.carried_of_call call pid
  obtain ⟨pc, ret, regs, _, _⟩ := Sub.Pid1Stack.measured_of_carries mi found carries
  refine ⟨task, entry, pc, found, carries, ret, nr ▸ regs.row,
    .inr ⟨task, entry, found, carries, rfl⟩, ?_⟩
  show BitVec.sub entry.returnPoint.rip 2 = pc
  rw [ret]
  exact BitVec.add_sub_cancel pc 2

end ProvableZdr.Gate.Proof.Sub.SealSite
