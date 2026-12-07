import ProvableZdr.Gate.Proof.Sub.EmitCuts.BootPhase
import ProvableZdr.Gate.Proof.Sub.EmitCuts.BootSocketStorage
import ProvableZdr.Gate.Proof.Sub.Port.BootEmission

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn
open Spec Spec.Gate LinuxUser

theorem bootSocketStorage : BootSocketStorage := by
  intro h s w d u es c inv mi site step call who action
  have parent := gateSite_parent_of_ne_launch site (by decide)
  have src := inv.sourceFacts
  exact socketStorage_of_parts inv (Kept.parts_of_src src)
    (fun split => Kept.parts_of_src (Kept.src_prefix src split)) src.extra.transfers
    inv.prefixMachineInv (machineInv_step inv mi step) (ledgerOfSource inv src parent)
    parent step call who action

/-- Machine cuts and refinement at the source cursor after a boot socket transition. -/
theorem bootReturnState : Boot.BootReturnState :=
  bootReturnState_wired bootPhase bootSocketStorage

end ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn
