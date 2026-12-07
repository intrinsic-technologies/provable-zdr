import ProvableZdr.Gate.Proof.Sub.Kept.ChildSlotStepSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SaveCallsSrc
import ProvableZdr.Gate.Proof.Sub.Kept.WipeStoresSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.MainLoopsSrc

/-! # Descriptor and child-slot steps from the phase and library store groups

The session-pointer, exit-wipe and main-loop stores are discharged here. The descriptor
census also uses the reap-error store. Both main-loop proofs read the saved R14
from the same push-to-pop history. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoose
open Spec Spec.Gate

theorem slotLooseStores_src_of_loops (spill : SlotCalls.OutputSpill)
    (phase : ∀ pc ∈ phaseLoopPCs, StoreKeepsS pc) (lib : ∀ pc ∈ libStorePCs, StoreKeepsS pc) :
    SlotLooseStoresS := by
  intro pc mem
  show StoreKeepsS pc
  have group := List.all_eq_true.mp loose_groups pc mem
  simp only [Bool.or_eq_true, List.contains_iff_mem] at group
  rcases group with (((rbx | w) | m) | p) | l
  · exact @rbx_stores_keepS pc rbx
  · exact @wipe_stores_keepS pc w
  · exact @SlotLoops.mainLoops_keepS (SaveCalls.phaseR14Slot_src spill) pc m
  · exact @phase pc p
  · exact @lib pc l

theorem fdLooseStores_src_of_loops (spill : SlotCalls.OutputSpill)
    (phase : ∀ pc ∈ fdPhasePCs, FdStoreKeepsS pc) (lib : ∀ pc ∈ fdLibPCs, FdStoreKeepsS pc) :
    FdLooseStoresS :=
  fdLooseStores_src_of_groups fd_wipe_stores_keepS
    (SlotLoops.mainLoops_keepFdS (SaveCalls.phaseR14Slot_src spill)) phase lib

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoose
