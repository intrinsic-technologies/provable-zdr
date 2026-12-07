import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsZeroSrc
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsWalk

namespace ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoops
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census WriteCensus Census.Prov
open Sub.SealSite (Kept kept_of_effect writesOnly)
open Pid1Entries (Premises Taken intoOk)
open Pid1Entries.Tail (Ctx ctxOf rv rv_keep sub_eq_zero_iff taken5)

namespace Zero

/-- Every store of the zero loop lies in `[0x44e040, 0x451040)`. -/
theorem zero_within : ∀ pc ∈ storePCs, StoreWithin pc 0x44e040 0x451040 := by
  exact fun pc mem {h s w i u es} inv => zero_withinS pc mem inv inv.sourceFacts

end Zero
end ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoops
