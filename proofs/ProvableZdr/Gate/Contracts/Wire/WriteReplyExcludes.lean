import ProvableZdr.Gate.Contracts.Wire.WriteReplySelection
import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps

/-! # The first-write reply callback without `Machine.ChildCases`

A verbatim copy of `write_reply_excludes_pending` (`Contracts/Wire/WriteReplyEffects.lean`). Its three
handler effects are proved in `Machine/ChildCaseSteps.lean`; `WriteReplyEffects` reaches them through
`Machine.ChildCases`, which imports `Machine.HistoryInduction`. Importing this copy instead keeps
`Machine.Quiet.RestWritePath` and `Machine.Quiet.RestResponseWire` clear of `HistoryInduction` and
`PendingFork`. -/

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-- `write_reply_excludes_pending`, from `ChildCaseSteps` directly. -/
theorem write_reply_excludes_pending_steps {h s w answers u es entry}
    (inv : Invariant installed h s w) (mi : MachineInv s) (source : Extra.ChildSource s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ¬SelectedPending u.external pid1 entry := by
  obtain ⟨_,procs⟩ := mi.procs
  exact reply_clears_selected_pending mi.seccomp procs.noNotification
    (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
    (fun c found ran => ChildCases.childReplyHandler inv mi source c found ran)
    (fun sel found phase ran => ChildCases.childReplyExit inv mi sel found phase ran)
    (fun sel found phase ran => ChildCases.childReplyExec inv mi sel found phase ran) step

end ProvableZdr.Gate.Contracts.Wire
