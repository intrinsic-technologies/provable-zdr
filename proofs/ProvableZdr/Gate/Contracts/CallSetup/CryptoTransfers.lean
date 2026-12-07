import ProvableZdr.Gate.Contracts.CallSetup.IncomingTransfers
import ProvableZdr.Gate.Contracts.CallSetup.CryptoInteriors

namespace ProvableZdr.Gate.Proof.CallSetup

/-- Specialize the common reached transfer classification to any of the
twenty placed crypto caller blocks. -/
theorem crypto_caller_of_transfers {b : BlockSpan} (member : b ∈ callBlocks)
    (coverage : GateTransferCoverage) : NoExceptionalIncoming b.path :=
  NoExceptionalIncoming.of_transfers (crypto_caller_protected member) (crypto_caller_single member) coverage

/-- A crypto caller block has no exceptional arrival in a history whose own transfers are classified. -/
theorem crypto_caller_of_prior {b : BlockSpan} (member : b ∈ callBlocks) {h s w}
    (transfers : PriorTransfers h) (inv : Invariant installed h s w) : ¬ ExceptionalIncoming h b.path :=
  transfers.noExceptional inv (crypto_caller_protected member) (crypto_caller_single member)

end ProvableZdr.Gate.Proof.CallSetup
