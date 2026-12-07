import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdBoot
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdRow
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadEntryDefs

namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open X86Proofs CallSetup Census Census.Prov Sub.Kept SessionRbxParts



/-- Every archived, measured context is on a live or anchor span of the CONFIG row. -/
def OnRow (h : List Edge) (s : KernelState) : Prop :=
  ∀ ctx, Here s ctx → ReleasePC.reached ctx.RIP.toNat = true →
    ∃ p ∈ row.live ++ row.anchors, onSpan h ctx p

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
