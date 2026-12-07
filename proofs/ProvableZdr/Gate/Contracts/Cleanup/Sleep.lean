import ProvableZdr.Gate.Proof.Invariant
import LinuxUser.Syscalls.Time.Nanosleep
import ProvableZdr.Gate.LinuxLemmas.LoadInit

namespace ProvableZdr.Gate.Proof.Cleanup
open LinuxUser LinuxUserPrelude Spec Spec.Gate
open LinuxUser.Syscalls

/-- The loader installs default dispositions and an empty pending-signal queue
for namespace init independently of the release's arguments and limits. -/
theorem loadInit_signal_state {p exe argv envp cfg boot choice s}
    (loaded : (Loader.loadInit p exe argv envp cfg boot choice).toOption = some s) :
    (∃ proc, s.external.process? pid1.toProcessId = some proc ∧ proc.signalActions.isEmpty = true ∧
      proc.unkillableCleared = false) ∧
    (∃ task, s.external.task? pid1 = some task ∧ task.signalPending = false ∧
      task.seccompFilters = []) := by
  obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build loaded
  refine ⟨⟨_, rfl, ?_, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩
  change (Process.afterExec {} 0).signalActions.isEmpty = true
  decide +kernel

end ProvableZdr.Gate.Proof.Cleanup
