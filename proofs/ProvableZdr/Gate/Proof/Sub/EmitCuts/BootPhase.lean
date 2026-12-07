import ProvableZdr.Gate.Proof.Sub.EmitCuts.BootLedgerSource
import ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturnWire
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn
open Spec Spec.Gate LinuxUser

theorem ledgerOfSource {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : Boot.BootLedger h s :=
  ledgerFromPrefix inv src.machine fun split =>
    let prior := Kept.src_prefix src split
    ⟨Kept.parts_of_src prior, prior.extra.transfers⟩

/-- PID 1 is still in the attestation phase when it reaches a boot socket call. -/
theorem bootPhase : BootPhase :=
  fun inv site => (ledgerOfSource inv inv.sourceFacts site).phase

end ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn
