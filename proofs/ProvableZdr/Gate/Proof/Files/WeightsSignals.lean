import ProvableZdr.Gate.Contracts.Cleanup.Signals
import ProvableZdr.Gate.Proof.Files.WeightsEffect
import ProvableZdr.Gate.Proof.Files.Caller

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- The fields read when PID 1 raises SIGXFSZ on a file-size refusal. -/
def writeSignalView (k : KernelData) :=
  (k.tasks, k.processes, k.current, k.hostFacts.nestedPidNamespace, k.namespaceReaper)

private theorem fill_view (k : KernelData) (file indices) :
    writeSignalView (k.fillHoles file indices) = writeSignalView k := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun u : KernelData => writeSignalView u = writeSignalView k) _ _ rfl
  intro u ih i _
  repeat' first | exact ih | split

private theorem sync_view (k : KernelData) (file : FileId) :
    writeSignalView (k.syncFile file) = writeSignalView k := by
  unfold KernelData.syncFile
  dsimp only
  split <;> try rfl
  split <;> exact fill_view k file _

private theorem write_view (k : KernelData) (file : FileId) (pos : Nat) (bytes : List UInt8) :
    writeSignalView (k.writeFile file pos bytes) = writeSignalView k := by
  unfold KernelData.writeFile
  split <;> try rfl
  split <;> first | rfl | apply sync_view

/-- None of the regular-file transfer effects changes per-task signals,
rseq registration or address-space identity, including partial transfers. -/
theorem weights_effect_signal_view {k : KernelData} {table : FileTable}
    (ctx : Write.FileTarget.Context k table) (choice : Write.FileTarget.Choice k ctx) :
    writeSignalView (Write.effect k (.file ctx) choice).kernel = writeSignalView k := by
  cases choice with
  | failedBeforeTransfer failure =>
    simp only [Write.effect,file_write_eq]
    split <;> rfl
  | transferred x =>
    simp only [Write.effect,file_write_eq]
    split <;> first | rfl | apply write_view
  | stoppedDuringTransfer x =>
    simp only [Write.effect,file_write_eq]
    split <;> first | rfl | apply write_view

end ProvableZdr.Gate.Proof.Files
