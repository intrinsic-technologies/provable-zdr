import ProvableZdr.Gate.Proof.Sub.KfSigkill.GateLive
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

/-! # G1 from the invariant alone

`GateLive.pending_quiet_src` with the source facts read off the invariant
(`Invariant.sourceFacts`). Kept apart so that `GateLive` does not import `Machine.Invariant`: a
consumer inside the induction calls `gateQuiet`/`pending_quiet_src` with its `SourceFacts`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A child's pending call has no signal pending (premise `Pid1ResumeOthers`). -/
theorem pending_quiet (others : Pid1ResumeOthers) {h s w tid} (inv : Invariant installed h s w)
    (ref : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1) :
    ref.task.signalPending = false :=
  pending_quiet_src others inv inv.sourceFacts ref child

end ProvableZdr.Gate.Proof.KfSigkill
