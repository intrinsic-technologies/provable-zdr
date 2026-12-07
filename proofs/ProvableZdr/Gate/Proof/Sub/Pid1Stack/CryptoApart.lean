import ProvableZdr.Gate.Proof.Sub.Pid1Stack.CryptoApartSrc
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

namespace ProvableZdr.Gate.Proof.Sub.Pid1Stack

/-- The output pointer and length registers at every non-scalar measured crypto CALL.
The history induction uses the source-facts form directly. -/
theorem cryptoOutputRegisters : ClaimsJCopy.CryptoOutputRegisters := by
  intro h s w i u es inv
  exact cryptoOutputRegistersSrc inv inv.sourceFacts

end ProvableZdr.Gate.Proof.Sub.Pid1Stack
