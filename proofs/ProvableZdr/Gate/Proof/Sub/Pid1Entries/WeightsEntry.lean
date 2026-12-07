import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtWeights
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.LoadEntry
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseKeep
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ScrubKeeps
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.TailKeeps
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkFail
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Assembly
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLength
import ProvableZdr.Gate.Proof.Crypto.LateCallProofs
import ProvableZdr.Gate.Proof.WriteMachineHistory
import ProvableZdr.Gate.Proof.Sub.KfFields.SpacesOwned
import ProvableZdr.Gate.Proof.Sub.WeightsArm.Step
import ProvableZdr.Gate.Proof.Sub.Kept.SaveCalls

/-! # `Receive.WeightsEntry` from external premises

The walk's WEIGHTS arrival, the model file at the record point (`FileAt.weightsFileAtRecord`) and
the main stack give the WEIGHTS entry. `weightsArmSite` and `createSpacesAllocated` discharge two
inputs of `weightsFileAtRecord`; `weightsEntry_of_table` takes the remaining three as hypotheses:
* `PhaseSaveApart` (`Sub/Kept/BodyLength.lean`), for both body-length bounds;
* `SendArmsState`, `RequestFailState`. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup

/-- The walk at every reached state. -/
theorem walkAt {h s w} (inv : Invariant installed h s w) : Walk h s :=
  walk_of_run walkPremises idleFrame readEdge_holds (Walk.run walkPremises) inv

theorem weightsEntry_of_facts (apart : Sub.Kept.PhaseSaveApart) (arms : SendArmsState)
    (request : RequestFailState) (armSite : FileAt.WeightsArmSite)
    (spaces : FileAt.CreateSpacesAllocated) : Receive.WeightsEntry :=
  weightsEntry_of_walk walkGoal readEdge_holds
    (FileAt.weightsFileAtRecord mainStackPremises (fun inv => inv.extra) arms
      (Scrub.scrubKeeps_of walkPremises (Sub.Kept.scrubLength apart))
      (Tail.weightsTailKeeps_of walkPremises (Sub.Kept.bodyLength_at_400dca apart)
        (phaseStoresKeep walkPremises))
      armSite (walkGoal idleFrame readEdge_holds).2.1
      (fun inv mi step => machineInv_step inv mi step) Crypto.LateCalls.gcmOpen spaces
      (failArrival_of_walk walkPremises walkAt)
      (failNoChild_of_walk walkPremises walkAt) request pending_write_history)
    mainStackPremises

/-- `spaces_pages_below` at the reply state. -/
theorem createSpacesAllocated : FileAt.CreateSpacesAllocated :=
  fun _ next _ _ _ _ _ _ _ _ => Sub.KfFields.Spaces.spaces_pages_below next

/-- The WEIGHTS arm site. -/
theorem weightsArmSite : FileAt.WeightsArmSite := fun inv sel pc =>
  Sub.WeightsArm.weightsArmSite inv sel pc

/-- `Receive.WeightsEntry` from the three facts. -/
theorem weightsEntry_of_table (apart : Sub.Kept.PhaseSaveApart) (arms : SendArmsState)
    (request : RequestFailState) : Receive.WeightsEntry :=
  weightsEntry_of_facts apart arms request weightsArmSite createSpacesAllocated

/-- `Receive.WeightsEntry` from `OutputSpill` (`phaseSaveApart_of`) and the two
state-byte facts. -/
theorem weightsEntry_of_spill (spill : Sub.Kept.SlotCalls.OutputSpill) (arms : SendArmsState)
    (request : RequestFailState) : Receive.WeightsEntry :=
  weightsEntry_of_table (Sub.Kept.SaveCalls.phaseSaveApart_of spill) arms request

end ProvableZdr.Gate.Proof.Pid1Entries
