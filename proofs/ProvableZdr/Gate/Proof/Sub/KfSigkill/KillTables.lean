import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillCut
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigStep
import ProvableZdr.Gate.Proof.Machine.ProcessKill
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Dispatch
import ProvableZdr.Gate.Contracts.Attempt.Wait

/-! # The tables at PID 1's kill of the child

The frame conjuncts of `KillDeadlineAndTables`: an edge that answers PID 1's `kill`
(62) of the child `tid` changes no task but `tid` and PID 1, and no process but `tid`'s group.

* The edge is a reply. A resumed kill is excluded by `noBlocked` (PID 1 never blocks in `kill`,
  `noBlockedKill_of_stop`).
* The kill target is `tid`: every task is PID 1 or the single child (`ProcessDomain`).
* The child leader is live and no task blocks SIGKILL (`NoTaskBlocksSigkill`), so the wake picks
  the leader itself (`wake_leader`). The handler then changes `tid`'s task and its group only.
* PID 1's completion, with no pending signal (`Pid1SignalsQuiet`), changes PID 1's task only. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- A live leader that does not block SIGKILL takes the group's SIGKILL wake itself. -/
theorem wake_leader {k : KernelData} {tid : Tid} {t : Task} {group : ProcessId} {family : Process}
    (found : k.task? tid = some t) (member : t.process = group) (live : t.exitWork = none)
    (unblocked : Signal.member t.blockedSignals Signal.SIGKILL = false)
    (present : k.process? group = some family) :
    (k.wakeForSignal group tid Signal.SIGKILL).1 =
      k.modifyTask tid fun task => {task with sharedSignalWake := true} := by
  unfold KernelData.wakeForSignal
  simp [present, found, member, KernelData.wantsSignal, live, unblocked, Id.run]
  rfl

end ProvableZdr.Gate.Proof.KfSigkill
