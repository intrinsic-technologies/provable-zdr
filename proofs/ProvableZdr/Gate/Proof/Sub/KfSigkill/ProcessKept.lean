import ProvableZdr.Gate.Proof.Sub.KfSigkill.ProcessKeptCore
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SignalActions

/-! # `processKept`: the source-facts form of `processKept_of`

The supplier fact for `quietSessionRest` (`KillCut` on idle edges). The
`Extra.KernelStop` record is `src.extra.stop`. Init's empty signal table (PID 1's SIGCHLD at
`SIG_DFL`) is carried like `SigkillDfl` (`SignalActions.carried`). Both come from the source
facts alone, so the fact can be used inside the replay induction. The module stays below
`Machine.Invariant`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- A present process other than PID 1 survives an edge that is not a PID-1 `wait4`. -/
theorem processKept {h s w d u es} {tid : Tid} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (mi : MachineInv s) (step : Engine.step P s d = .next u es)
    (_parent : CallSetup.parentInstruction ⟨s,d,u,es⟩ = none)
    (noWait : ∀ c, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr ≠ 61)
    (other : tid ≠ pid1) (present : (s.external.process? tid.toProcessId).isSome) :
    (u.external.process? tid.toProcessId).isSome :=
  processKept_of inv mi src.extra.stop (SignalActions.carried inv src).initActionsEmpty step noWait
    other present

end ProvableZdr.Gate.Proof.KfSigkill
