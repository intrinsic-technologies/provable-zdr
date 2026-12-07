import ProvableZdr.Gate.Proof.Machine.CallPolicyWriteOrigin
import ProvableZdr.Gate.Proof.Machine.ProcessExec
import ProvableZdr.Gate.Proof.Machine.ProcessExitGroup
import ProvableZdr.Gate.Proof.Machine.ProcessOpen
import ProvableZdr.Gate.Proof.Machine.ProcessArch
import ProvableZdr.Gate.Proof.Machine.CallPolicyVsock
import ProvableZdr.Gate.Proof.Machine.BlockedSend
import ProvableZdr.Gate.Proof.Machine.StartFields
import ProvableZdr.Gate.Proof.Machine.CallPolicyParentWait
import ProvableZdr.Gate.Contracts.Coverage.Forward
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.CallPolicy
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The gate's four pipe retries retain an open description. -/
def PipeTransferWait : Wait → Prop
  | .pipeRead .. | .pipeWrite .. | .pipeReadv .. | .pipeWritev .. => True
  | _ => False

end ProvableZdr.Gate.Proof.CallPolicy
