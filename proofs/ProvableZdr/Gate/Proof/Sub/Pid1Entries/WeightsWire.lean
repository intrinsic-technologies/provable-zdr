import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsEntry
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateTable
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.BootByte
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WriterValues
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReqState

/-! # `Receive.WeightsEntry` from the output spill word

Every input of `weightsEntry_of_spill` except `OutputSpill`:
* `StateStep`: `stateStep_of_spill_all` (StateTable.lean);
* `SendArmsState`: `sendArmsState_of`, with `writerValues_of rbxAtWriters` and `bootState_of`
  (BootByte.lean);
* `RequestFailState`: `requestFailState_of`.

The engine's parts, the prefix machines, the prior transfers, the walk and the switch bounds are
the main proof's. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser

/-- **`Receive.WeightsEntry`** from the output spill word (`Sub.Kept.SlotCalls.OutputSpill`). -/
theorem weightsEntry_of_spill_all (spill : Sub.Kept.SlotCalls.OutputSpill) : Receive.WeightsEntry :=
  have step : State.StateStep := State.stateStep_of_spill_all spill
  weightsEntry_of_spill spill
    (State.sendArmsState_of step (State.writerValues_of State.rbxAtWriters) (State.bootState_of step)
      Sub.Kept.parts_of_inv (fun inv => Invariant.prefixMachineInv inv)
      (fun inv => Pid1Phase.prior_transfers inv) walkAt walkPremises.switch)
    (State.requestFailState_of step walkPremises.coverage Sub.Kept.parts_of_inv walkAt)

end ProvableZdr.Gate.Proof.Pid1Entries
