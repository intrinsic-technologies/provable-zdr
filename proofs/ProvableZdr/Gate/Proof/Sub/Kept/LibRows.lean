import ProvableZdr.Gate.Proof.Sub.Kept.LibRowsSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SessionRbx
import ProvableZdr.Gate.Census.Rows.F4011a0P06
import ProvableZdr.Gate.Census.Rows.F4011a0P07
import ProvableZdr.Gate.Census.Rows.F4066d0
import ProvableZdr.Gate.Census.Rows.F4067f0

namespace ProvableZdr.Gate.Proof.Sub.Kept.LibStores
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.Bridge X86Proofs CallSetup Census Census.Prov WriteCensus Sub.Kept
open Pid1Entries.Phase (ctxOf here_of anchor_step pc_of_at)

theorem cpyRdi_at {h s w} (inv : Invariant installed h s w) {ctx} (here : Here s ctx)
    (on : ∃ p ∈ cpyRdiRow.live, onSpan h ctx p) : ctx.get .rdi = 0x5510e9 :=
  cpyRdi_atS inv inv.sourceFacts here on

end ProvableZdr.Gate.Proof.Sub.Kept.LibStores
