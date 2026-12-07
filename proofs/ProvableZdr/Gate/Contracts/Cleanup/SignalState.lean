import ProvableZdr.Gate.Contracts.Cleanup.Quiet
import ProvableZdr.Gate.Contracts.Cleanup.Sleep
import LinuxUserProofs.Process.SocketProjection
import LinuxUserProofs.Process.KillFrame
import ProvableZdr.Gate.Contracts.Cleanup.TimerFrame

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserPrelude

theorem Pid1SignalsQuiet.setPhase {k : KernelData} (q : Pid1SignalsQuiet k) {tid t}
    (found : k.task? tid = some t) (phase : Task.Phase) :
    Pid1SignalsQuiet (k.setTask tid {t with phase}) := by
  constructor
  · intro after lookup
    by_cases same : tid = pid1
    · subst tid
      simp [KernelData.setTask, KernelData.task?] at lookup
      subst after
      exact q.task t found
    · apply q.task after
      simpa [KernelData.setTask, KernelData.task?, Std.TreeMap.getElem?_insert,
        Std.compare_eq_iff_eq, same] using lookup
  · exact q.group

end ProvableZdr.Gate.Proof.Cleanup
