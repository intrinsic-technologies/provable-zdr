import ProvableZdr.Gate.CryptoBridge.AesGcm.Body
import ProvableZdr.Gate.CryptoBridge.AesGcm.Prologue
import ProvableZdr.Gate.Proof.Crypto.Deployment
import ProvableZdr.Gate.CryptoBridge.BodyPush

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge Spec.Gate

/-- The invocation's total write function. Every marked PC has a row, including
instructions whose stores write the value already in memory. -/
noncomputable def writes (s : KernelState) (i : StepInputs) : List Write :=
  (AesGcmBody.table.writes? s i).getD []

end ProvableZdr.Gate.CryptoBridge.AesGcm
