import ProvableZdr.Gate.Proof.Sub.Kept.LooseStoresSrc
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsSrc
import ProvableZdr.Gate.Proof.Sub.Kept.LibStoresSrc

/-! # Source-state preservation at every non-writer edge for child and descriptor bytes. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoose
open Spec Spec.Gate

theorem phase_in : phaseLoopPCs.all (fun pc => PhaseLoops.phaseLoopPCs.contains pc) = true := by
  decide +kernel

theorem lib_in : libStorePCs.all (fun pc => LibStores.libStorePCs.contains pc) = true := by
  decide +kernel

theorem fdPhase_in : fdPhasePCs.all (fun pc => PhaseLoops.phaseLoopPCs.contains pc && pc != 0x403a1a) = true := by
  decide +kernel

theorem fdLib_in : fdLibPCs.all (fun pc => (0x40042e :: LibStores.libStorePCs).contains pc && pc != 0x400487) = true := by
  decide +kernel

theorem phase_stores_keepS : ∀ pc ∈ phaseLoopPCs, StoreKeepsS pc := by
  intro pc mem
  have m := List.all_eq_true.mp phase_in pc mem
  rw [List.contains_iff_mem] at m
  exact @PhaseLoops.phaseLoops_keepS pc m

theorem lib_stores_keepS : ∀ pc ∈ libStorePCs, StoreKeepsS pc := by
  intro pc mem
  have m := List.all_eq_true.mp lib_in pc mem
  rw [List.contains_iff_mem] at m
  exact @LibStores.libStores_keepS pc m

theorem fd_phase_keepS : ∀ pc ∈ fdPhasePCs, FdStoreKeepsS pc := by
  intro pc mem
  have m := List.all_eq_true.mp fdPhase_in pc mem
  rw [Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne] at m
  exact @PhaseLoops.phaseLoops_keepFdS pc m.1 m.2

theorem fd_lib_keepS : ∀ pc ∈ fdLibPCs, FdStoreKeepsS pc := by
  intro pc mem
  have m := List.all_eq_true.mp fdLib_in pc mem
  rw [Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne] at m
  exact @LibStores.libStores_keepFdS' pc m.1 m.2

theorem childSlotStep_of_spill_src (spill : SlotCalls.OutputSpill) : Sub.MTruncate.ChildSlotStep SourceFacts :=
  childSlotStep_src_of (slotLooseStores_src_of_loops spill phase_stores_keepS lib_stores_keepS) spill

theorem bssFdSlotsStep_of_spill_src (spill : SlotCalls.OutputSpill) : BssFdSlotsStepSrc :=
  bssFdSlotsStep_src_of (fdLooseStores_src_of_loops spill fd_phase_keepS fd_lib_keepS) spill

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoose
