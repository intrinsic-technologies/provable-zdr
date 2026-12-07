import ProvableZdr.Gate.Contracts.CallSetup.BlockSites
import ProvableZdr.Gate.Contracts.CallSetup.FallthroughHistory

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup

/-- The first external crypto call for each incoming record type. REQ and
END use the same block. -/
inductive FirstCall where
  | record | weights | attest | load

private def FirstCall.index : FirstCall → Nat
  | .record => 0 | .weights => 2 | .attest => 3 | .load => 5

noncomputable def FirstCall.block (c : FirstCall) : BlockSpan :=
  callBlocks[c.index]'(by cases c <;> decide +kernel)


end ProvableZdr.Gate.Proof.Receive
