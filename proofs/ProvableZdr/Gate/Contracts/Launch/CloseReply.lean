import ProvableZdr.Gate.Proof.Files.PrivateReturn
import ProvableZdr.Gate.Contracts.Cleanup.Prefix
import ProvableZdr.Gate.Contracts.Launch.ForkReply
import LinuxUserProofs.VM.Close
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The accepted close reply completes the handler's actual descriptor
transition. The handler emits no events and preserves the child task table,
address spaces and backing store before signal delivery. -/
theorem launch_close_reply {h s w u es answers} (inv : Invariant installed h s w)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = Syscalls.Files.Close.number)
    (ready : VM.CloseReady s.external (Engine.syscallArguments call.entry.context))
    (ran : Engine.step P s (.reply answers) = .next u es) :
    ∃ value k, VM.CloseOutcome s.external (Engine.syscallArguments call.entry.context) value k ∧
      k.tasks = s.external.tasks ∧ k.spaces = s.external.spaces ∧ k.backing = s.external.backing ∧
      Engine.completeSyscall P s pid1 ⟨.returns value, k, []⟩ = .next u es := by
  obtain ⟨r, executed, done⟩ := launch_reply_dispatch inv pending ran
  rw [nr] at executed
  rcases VM.close_every_of_ready (cpu := Engine.cpuInfo P) _ _ answers ready with
    ⟨err, bad⟩ | ⟨value, k, outcome, ok⟩
  · rw [executed] at bad
    contradiction
  · rw [executed] at ok
    injection ok with eq
    rw [eq] at done
    obtain ⟨_, tasks, spaces, backing⟩ := outcome.kept inv.endpoint.noKvm
    exact ⟨value, k, outcome, tasks, spaces, backing, done⟩

end ProvableZdr.Gate.Proof
