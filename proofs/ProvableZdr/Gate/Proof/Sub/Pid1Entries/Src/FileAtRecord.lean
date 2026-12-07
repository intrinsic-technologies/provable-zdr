import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtWeights
import ProvableZdr.Gate.Proof.WriteHistory
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.FileAtArms
import ProvableZdr.Gate.Proof.Sub.WeightsArm.StepCore
import ProvableZdr.Gate.Proof.Sub.Kept.SaveCallsSrc
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthSrc
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.PhaseWipeSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.SendStateSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.StateStepSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.SrcInputs.CreateWrite
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.SrcInputs.WeightsSite
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.RequestFailSrc
import ProvableZdr.Gate.Proof.Crypto.LateCallOfInv

/-! # The model file at the record point from the source facts: the closed inputs

`FileAt.weightsFileAtRecordSrc_of_inputs` (`FileAtWeights.lean`) with every input that is proved at
the source supplied:

* the record scrub's and the WEIGHTS tail's stores keep the bytes they must (`Src/FileAtArms.lean`),
  with the frame length in `r14` from the phase's saved word (`Sub.Kept.scrubLength_src`,
  `Sub.Kept.bodyLength_at_400dca_src`, `SaveCalls.phaseR14Slot_src`, `Pid1Prov.outputSpill`);
* the `gate_phase` stores of the WEIGHTS tail (`Wipe.phaseStoresKeepS`, `Src/PhaseWipeSrc.lean`);
* the state byte at the send arms and at boot (`State.sendArmsStateS_of`, `Src/SendStateSrc.lean`,
  with `State.stateStepS_of_spill`, `Src/StateStepSrc.lean`);
* the WEIGHTS arm's site (`Sub.WeightsArm.weightsArmSite_src`);
* the WEIGHTS and FAIL arrivals and FAIL's absence of a child, from the local walk
  (`Src/FileAtArms.lean`);
* the address spaces at the creating open's reply and the FAIL write's history
  (`createSpacesAllocatedSrc`, `pendingWriteHistorySrc`, `SrcInputs/CreateWrite.lean`);
* the WEIGHTS site facts from the GCM-open setups at the sources (`weightsSiteFactsSrc_of`,
  `SrcInputs/WeightsSite.lean`);
* the state byte at the request arm's failure exits (`State.requestFailStateS`,
  `Src/RequestFailSrc.lean`).

* the GCM-open setups at the sources (`Crypto.LateCalls.gcmOpenAt`, `Crypto/LateCallOfInv.lean`).

`weightsFileAtRecordSrc` has no open input. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.FileAt
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- The record scrub's frame length at the source. -/
theorem scrubLengthSrc_closed : ScrubLengthSrc :=
  Sub.Kept.scrubLength_src (Sub.Kept.SaveCalls.phaseR14Slot_src Pid1Prov.outputSpill)

/-- Main's body-wipe frame length at the source. -/
theorem bodyLengthSrc_closed : BodyLengthSrc :=
  Sub.Kept.bodyLength_at_400dca_src (Sub.Kept.SaveCalls.phaseR14Slot_src Pid1Prov.outputSpill)

/-- `WeightsFileAtRecordSrc` from the inputs not yet proved at the source: the state byte at the
send arms and at the request arm's failure exits, the `gate_phase` stores of the WEIGHTS tail, the
WEIGHTS site facts, the address spaces at the creating open's reply and the FAIL write's history. -/
theorem weightsFileAtRecordSrc_open (arms : SendArmsStateSrc) (request : RequestFailStateSrc)
    (phase : PhaseStoresKeepSrc) (sites : WeightsSiteFactsSrc) (spaces : CreateSpacesAllocatedSrc)
    (history : PendingWriteHistorySrc) : WeightsFileAtRecordSrc :=
  weightsFileAtRecordSrc_of_inputs arms (scrubKeepsSrc_proved scrubLengthSrc_closed)
    (weightsTailKeepsSrc_proved bodyLengthSrc_closed phase)
    (fun inv src sel pc => Sub.WeightsArm.weightsArmSite_src inv src sel pc)
    weightsArrivalSrc_proved sites spaces failArrivalSrc_proved failNoChildSrc_proved request
    history

/-- The `gate_phase` stores of the WEIGHTS tail keep the model descriptor at a state with source
facts. -/
theorem phaseStoresKeepSrc_proved : PhaseStoresKeepSrc :=
  fun inv src sel _ mem step => Wipe.phaseStoresKeepS inv src sel mem step

/-- `WeightsFileAtRecordSrc` from explicit premises: the state byte at the send arms and at
the request arm's failure exits, the WEIGHTS site facts, the address spaces at the creating open's
reply and the FAIL write's history. -/
theorem weightsFileAtRecordSrc_remaining (arms : SendArmsStateSrc) (request : RequestFailStateSrc)
    (sites : WeightsSiteFactsSrc) (spaces : CreateSpacesAllocatedSrc)
    (history : PendingWriteHistorySrc) : WeightsFileAtRecordSrc :=
  weightsFileAtRecordSrc_open arms request phaseStoresKeepSrc_proved sites spaces history

/-- The state byte is not 2 at the send arms' jumps and at boot, at a state with source facts. -/
theorem sendArmsStateSrc_proved : SendArmsStateSrc :=
  fun inv src sel pc =>
    State.sendArmsStateS_of (State.stateStepS_of_spill Pid1Prov.outputSpill) inv src sel pc

/-- `WeightsFileAtRecordSrc` from explicit premises: the state byte at the request arm's
failure exits, the WEIGHTS site facts, the address spaces at the creating open's reply and the
FAIL write's history. -/
theorem weightsFileAtRecordSrc_rest (request : RequestFailStateSrc)
    (sites : WeightsSiteFactsSrc) (spaces : CreateSpacesAllocatedSrc)
    (history : PendingWriteHistorySrc) : WeightsFileAtRecordSrc :=
  weightsFileAtRecordSrc_remaining sendArmsStateSrc_proved request sites spaces history

/-- `WeightsFileAtRecordSrc` from explicit premises: the GCM-open setups at the sources
(`OpenSetupSrc`, closed by `Crypto.LateCalls.gcmOpenAt`) and the state byte at the request arm's
failure exits. -/
theorem weightsFileAtRecordSrc_of_openAt (openAt : OpenSetupSrc) (request : RequestFailStateSrc) :
    WeightsFileAtRecordSrc :=
  weightsFileAtRecordSrc_rest request (weightsSiteFactsSrc_of openAt) createSpacesAllocatedSrc
    pendingWriteHistorySrc

/-- The state byte is 3 at the request arm's failure exits, at a state with source facts. -/
theorem requestFailStateSrc_proved : RequestFailStateSrc :=
  fun inv src sel pc =>
    State.requestFailStateS (State.stateStepS_of_spill Pid1Prov.outputSpill) inv src sel pc

/-- **`WeightsFileAtRecordSrc`** from the GCM-open setups at the sources (`OpenSetupSrc`, closed
by `Crypto.LateCalls.gcmOpenAt`). -/
theorem weightsFileAtRecordSrc_of_openSetup (openAt : OpenSetupSrc) : WeightsFileAtRecordSrc :=
  weightsFileAtRecordSrc_of_openAt openAt requestFailStateSrc_proved

/-- The GCM-open caller setups at every source with source facts. -/
theorem openSetupSrc_proved : OpenSetupSrc := @Crypto.LateCalls.gcmOpenAt

/-- **`WeightsFileAtRecordSrc`**: the model file at the record point, from the source facts. -/
theorem weightsFileAtRecordSrc : WeightsFileAtRecordSrc :=
  weightsFileAtRecordSrc_of_openSetup openSetupSrc_proved

end ProvableZdr.Gate.Proof.Pid1Entries.FileAt
