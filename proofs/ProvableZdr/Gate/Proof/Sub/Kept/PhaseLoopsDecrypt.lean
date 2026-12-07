import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsDecryptSrc
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsWalk

namespace ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoops
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census WriteCensus Census.Prov
open Sub.SealSite (Kept kept_of_effect writesOnly)
open Pid1Entries (Premises Taken intoOk)
open Pid1Entries.Tail (Ctx ctxOf rv rv_keep toNat_and_seven eq_zero_iff sub_eq_zero_iff taken2
  taken4 taken5)
open Pid1Entries.Phase (here_of anchor_step pc_of_at after_inv)

namespace Decrypt

theorem decrypt_within : ∀ pc ∈ storePCs, StoreWithin pc 0x4510c8 0x5510d1 := by
  exact fun pc mem {h s w i u es} inv => decrypt_withinS pc mem inv inv.sourceFacts

end Decrypt
end ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoops
