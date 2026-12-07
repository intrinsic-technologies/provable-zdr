import ProvableZdr.Gate.Proof.Successor
import ProvableZdr.Gate.TraceProofs.Projection

/-! # The deadline cut at PID 1's SIGKILL

Two facts the transports consume (`Sub/ParkedPid1/Needs.lean`):
- `kill_cut_delivered` (`KillDeadlineAndTables`, first conjunct): a delivered kill cuts the attempt at
  everything before the send.
- `kill_undelivered_deadline` (`KillUndeliveredDeadline`): an edge whose child is not live before it
  leaves the cut unchanged.
The statements use the public `FrameProofs.gateSentKill` / `FrameProofs.childLive`, whose bodies are
`GateSentKill` / `ChildLive`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude

local macro "fromSuccessor% " n:ident : term => pure <| Lean.mkIdent
  (Lean.mkPrivateNameCore `ProvableZdr.Gate.Proof.Successor (`ProvableZdr.Gate.Proof.Successor ++ n.getId))


/-- The cut of a delivered kill is everything before the send. -/
theorem kill_cut_delivered {s d u es} {tid : Tid} {before tail : List Edge} {p : Process}
    (quiet : ∀ x ∈ before, FrameProofs.gateSentKill tid x = false)
    (hit : FrameProofs.gateSentKill tid ⟨s, d, u, es⟩ = true)
    (live : FrameProofs.childLive tid s = true)
    (found : u.external.process? tid.toProcessId = some p)
    (status : p.groupExit = some (.killed Signal.SIGKILL false)) :
    deadlinePrefix tid (before ++ ⟨s, d, u, es⟩ :: tail) = some before :=
  FrameProofs.cut_at_commit tid before ⟨s, d, u, es⟩ tail quiet hit live p found status

end ProvableZdr.Gate.Proof.KfSigkill
