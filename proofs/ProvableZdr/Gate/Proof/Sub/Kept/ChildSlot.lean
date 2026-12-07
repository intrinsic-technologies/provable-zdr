import ProvableZdr.Gate.Proof.Sub.Kept.ChildSlotCore
import ProvableZdr.Gate.Proof.Sub.Kept.ChildSlotCensusCore
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.CryptoApart

/-! # `ChildSlotStep`

The source-state step is in `ChildSlotCore.lean`. This wrapper also exports the invariant-only crypto footprint. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept

/-- (b), from the existing leaf `Sub.Pid1Stack.cryptoOutputRegisters`. -/
theorem slotCryptoApart : SlotCryptoApart :=
  slotCryptoApart_of Sub.Pid1Stack.cryptoOutputRegisters

end ProvableZdr.Gate.Proof.Sub.Kept
