import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeCases

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

theorem pendingConnectPC {s : KernelState} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1)
    (nr : Engine.syscallNumber call.entry.context = 42) :
    (Pid1Prov.savedIssueContext call.entry).RIP.toNat = 0x4001f3 := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨pc,_,ret,row,_⟩ := Coverage.pid1SiteNumbers_of_ctx mi.pid1Ctx _ _ found phase 42 (by rw [nr]; rfl)
  have unique : ∀ p ∈ Coverage.syscallRows, p.2 = 42 → p.1 = 0x4001f3 := by decide +kernel
  change (call.entry.returnPoint.rip - 2).toNat = _
  rw [ret]
  change (pc + 2 - 2).toNat = _
  rw [BitVec.add_sub_cancel]
  exact unique _ row rfl

theorem noConnectWait_of_onlyTask {s : KernelState} (only : VM.OnlyTask s pid1)
    (call : KernelData.PendingSyscall s.external pid1) (file : OpenFileId) :
    (s.external.tasks.toList.any fun row =>
      row.2.heldWait == some (.socket (.vsock (.connect file)))) = false := by
  rw [only.toList (pendingSyscall_lookup call).2.1]
  simp [Task.heldWait, (pendingSyscall_lookup call).2.2]

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
