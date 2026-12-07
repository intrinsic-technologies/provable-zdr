import ProvableZdr.Gate.Proof.Sub.Kept.LibStoresSrc
import ProvableZdr.Gate.Proof.Sub.Kept.CopyWalkSrc
import ProvableZdr.Gate.Proof.Sub.Kept.LibRows
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseWipe
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.LoadEntry
import ProvableZdr.Gate.Contracts.Wire.AttestMemcpyControl
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoose
import ProvableZdr.Gate.Proof.Machine.ForkHistoryDefs

namespace ProvableZdr.Gate.Proof.Sub.Kept.LibStores
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.Bridge X86Proofs CallSetup Census Census.Prov Sub.Kept
open Pid1Entries.Phase (ctxOf here_of)

theorem rep_keeps : ∀ pc ∈ repStorePCs, StoreKeepsQ RepClear pc := by
  exact fun pc mem {h s w i u es} inv _ _ => rep_keepsS pc mem inv inv.sourceFacts

theorem keepsQ_mono {Q R : Nat → Prop} (sub : ∀ a, Q a → R a) {pc : Nat}
    (k : StoreKeepsQ R pc) : StoreKeepsQ Q pc :=
  fun inv parts past active at_ step a q => k inv parts past active at_ step a (sub a q)

end ProvableZdr.Gate.Proof.Sub.Kept.LibStores
