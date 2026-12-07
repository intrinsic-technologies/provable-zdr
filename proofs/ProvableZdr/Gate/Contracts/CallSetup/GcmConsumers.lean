import ProvableZdr.Gate.Contracts.CallSetup.SetupGcmOpen
import ProvableZdr.Gate.Contracts.CallSetup.CryptoTransfers
import ProvableZdr.Gate.Proof.ReceiveWeightsMoves
import ProvableZdr.Gate.Proof.ReceiveHistory

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser Crypto X86

/-- At the first instruction of the WEIGHTS argument block the caller has
already range-checked the received length and selected the session. -/
def WeightsBlockSource : Prop := ∀ {h s w}, Invariant installed h s w → Control.selected s →
  s.RIP = 0x40136d → s.regValue .rbx = 0x44e040 ∧ reg s .rcx ≤ 0x100010

end ProvableZdr.Gate.Proof.CallSetup
