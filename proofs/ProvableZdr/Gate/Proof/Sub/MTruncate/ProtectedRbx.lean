import ProvableZdr.Gate.Proof.Sub.MTruncate.RbxKernel

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CallSetup Sub.Kept

/-- Kernel write bounds for the saved RBX word, at a live span. -/
theorem rbxSlot_kernel_of_parts {h s p} (parts : Parts h s) (mem : p ∈ phaseRbxSlot.live) :
    (∀ call : KernelData.PendingSyscall s.external pid1, onSpan h (Pid1Prov.savedIssueContext call.entry) p →
      AvoidRel.SyscallWriteDisjoint phaseRbxSlot.Q s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context)) ∧
    (∀ task entry wait, s.external.task? pid1 = some task → task.phase = .blocked entry wait →
      onSpan h (Pid1Prov.savedIssueContext entry) p → PrefixResume.WaitWriteDisjoint phaseRbxSlot.Q pid1 wait) := by
  apply rbxSlot_kernel_of_cover (P := Extra.ProtByte h) _ _ parts.writes.blocked mem
  · intro live a hit
    obtain ⟨p, pm, lo, hi⟩ := hit
    obtain rfl : p = (0x447fc8, 0x447fd0) := List.mem_singleton.mp pm
    change 0x447fc8 ≤ a at lo
    change a < 0x447fd0 at hi
    exact .inr ⟨live, a - 0x447fc8, by omega, by omega⟩
  · intro call
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    exact parts.writes.pending _ _ found phase

end ProvableZdr.Gate.Proof.Sub.MTruncate
