import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadBootRbx
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadEntryLoop
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadEntryBoot
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdServingFrames
import ProvableZdr.Gate.Proof.Sub.MTruncate.RbxSlotProof
import ProvableZdr.Gate.Proof.Sub.MTruncate.Transfers
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FrameBoundaryFds
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadEntryLedgerSource

namespace ProvableZdr.Gate.Proof.InvariantExtra
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

variable {h : List Edge} {s : KernelState} {w : Cursor}

open KfSigkill Sub.Pid1OpenSites

/-- Recover the entry facts from the boot ledger at the source and its archived prefixes. -/
theorem readFrameEntry_of_source (inv : Invariant installed h s w) (src : SourceFacts h s) :
    Extra.ReadFrameEntry h s :=
  ConfigFd.readFrameEntry_of_ledger (fun source => source.extra.bootLedger)
    (fun state selected pc => state.ingress selected pc) inv src

end ProvableZdr.Gate.Proof.InvariantExtra
