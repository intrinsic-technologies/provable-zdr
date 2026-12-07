import ProvableZdr.Gate.Proof.Files.Reply
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Bytes
import ProvableZdr.Gate.Proof.CrossTask
import ProvableZdr.Gate.Contracts.Attempt.Wait

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs

theorem pause_kernel {k : KernelData} {tid raw answers cpu r} (call : KernelData.PendingSyscall k tid)
    (ran : Syscalls.execute k 34 raw answers cpu = .ok r) :
    r.kernel = k.setTask tid {call.task with phase := .blocked call.entry .pause} ∧ r.outcome = .blocked := by
  obtain ⟨selected, was, phase⟩ := pendingSyscall_lookup call
  have current : k.currentTask? = some call.task := by simp [KernelData.currentTask?, selected, was]
  exact (privconst% ProvableZdr.Gate.Proof.CrossTask ProvableZdr.Gate.Proof.pauseDispatchResult) selected current phase ran

end ProvableZdr.Gate.Proof.KernelFrame
