import ProvableZdr.Gate.Proof.Skeleton.Faithful
import ProvableZdr.Gate.Proof.FaithfulReach

/-! Fills every `FaithfulObligations` field from the current lemmas. The sorry-leaf audit of
`faithful` runs once, outside the build, in `Skeleton/InstanceAudit.lean`. -/

namespace ProvableZdr.Gate.Proof.FaithfulInstance
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open ProvableZdr.Gate.Proof

theorem authenticated_inputs {model b tr i q f bytes} (h : FromBoot model b tr) (e : Emission model tr i q f bytes) :
    ∃ a, Authenticated (received model tr) i a :=
  GateContract.authenticated_inputs h e Crypto.secretKeyFromBytesAtCall Crypto.LateCalls.publicKey
    Crypto.LateCalls.sec1Decode Crypto.LateCalls.ecdh Crypto.LateCalls.labeledExtract Crypto.LateCalls.labeledExpand Crypto.LateCalls.gcmOpen

/-- `FaithfulObligations.machine`: the single history induction (`History.result`), projected
to `MachineInv`. -/
theorem reachedMachine {h s} (reach : Reached installed h s) : MachineInv s :=
  (History.result reach).2.1.1

theorem obligations : FaithfulObligations where
  productive := GateContract.qemuFirstInstruction
  monitor_valid := GateContract.monitor_valid
  reply_prefix := GateContract.reply_prefix
  complete_reply := GateContract.complete_reply
  parent_failure := GateContract.parent_failure
  wait_and_marker := GateContract.wait_and_marker
  pre_exec_failure := GateContract.pre_exec_failure
  engine_collection := GateContract.engine_collection
  natural_wait := GateContract.natural_wait
  deadline_kill := GateContract.deadline_kill
  launch_inputs := GateContract.launch_inputs
  exec_launch := GateContract.exec_launch
  authenticated_inputs := authenticated_inputs
  reply_seal_call := fun h e _ auth => GateContract.reply_seal_call h e auth Crypto.LateCalls.gcmSeal
  output_drain := Contracts.Sink.output_drain
  childProjection_solo := Frame.childProjection_solo
  prefixSafe := Engine.prefixConfined
  machine := reachedMachine

theorem faithful : Spec.Gate.faithful := faithful_of_obligations obligations

end ProvableZdr.Gate.Proof.FaithfulInstance

#print axioms ProvableZdr.Gate.Proof.FaithfulInstance.faithful
