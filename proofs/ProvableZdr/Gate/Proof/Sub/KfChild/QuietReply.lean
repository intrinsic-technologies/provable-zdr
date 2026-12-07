import ProvableZdr.Gate.Proof.Sub.KfChild.QuietReplyStages
import ProvableZdr.Gate.Proof.Sub.KfChild.Delivery
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigIO
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigExec
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigReap
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigExit

/-! # (b) The engine stays quiet across a reply

Pattern and definitions: see `Sub/KfChild/Calm.lean` (`CalmRow`, `EngineAt`, `quiet_of_calm`)
and `Sub/KfChild/QuietRows.lean` (`RowQuiet`, `RowFrame`, `KeepsExcept`). The proof is
`engineQuiet_reply` (`QuietReplyStages.lean`), by `KernelFrame.reply mi step`:

- a call by PID 1 (`QuietReplyCall.lean`): the handler keeps every row other than PID 1's
  (the handler `SigStep`s; `clock_gettime` and `kill` directly), a fork has no other
  row, completion is a `SigStep` for PID 1, and an engine row of the result was an engine row of
  the source (`engine_descriptor_handler`);
- a call by the child (`QuietReplyChild.lean`): only the caller's row is left (`childApart`); a
  returning or executing call ends in delivery to the caller, so (a) gives its calm row; an
  exiting call leaves exit work; a blocking call is an engine transfer, which keeps the caller's
  row calm (`QuietBlocked.lean`);
- an exit stage keeps the lone child's exit work; a clone start delivers to the lone child.

`engineQuiet_reply_step` closes the former leaf `ChildCases.childQuiet_step_reply` for its
consumer `Fields/ChildCalls.lean`. -/

namespace ProvableZdr.Gate.Proof.Sub.KfChild
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- (b), from (a) and the handler lemmas (`SigPending`). -/
theorem engineQuiet_reply_of_delivery (deliveryCalm : DeliveryCalm) (pending : SigPending)
    {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) : EngineQuiet u :=
  engineQuiet_reply deliveryCalm pending inv mi step

/-- The handler lemmas (`Sub/KfSigkill/SigIO.lean`, `SigExec.lean`,
`SigReap.lean`, `SigExit.lean`) discharge `SigPending`. -/
theorem sigPending : SigPending :=
  ⟨@KfSigkill.handler_0_sig, @KfSigkill.handler_1_sig, @KfSigkill.handler_16_sig,
    @KfSigkill.handler_19_sig, @KfSigkill.handler_20_sig, @KfSigkill.handler_59_sig,
    @KfSigkill.handler_61_sig, @KfSigkill.exiting_edge_sig⟩

/-- The reply step's `EngineQuiet`, for `Fields/ChildCalls.lean`. -/
theorem engineQuiet_reply_step {h s w u es answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.reply answers) = .next u es) : EngineQuiet u :=
  engineQuiet_reply_of_delivery delivery_calm sigPending inv mi step

end ProvableZdr.Gate.Proof.Sub.KfChild
