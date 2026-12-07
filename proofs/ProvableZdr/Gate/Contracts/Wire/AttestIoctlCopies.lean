import ProvableZdr.Gate.Contracts.Wire.AttestOutputCopy
import ProvableZdr.Gate.Contracts.Wire.AttestRequestMemory

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- Successful copy-out counts in the Linux NSM ABI. The empty answer
skips the response copy and consumes only the count for the raw header. -/
def ioctlSuccessAnswers (response : List UInt8) : List Answer :=
  [.ok,.ok,.bytes response] ++ (if response.isEmpty then [] else [.value response.length]) ++ [.value 32]

end ProvableZdr.Gate.Contracts.Wire
