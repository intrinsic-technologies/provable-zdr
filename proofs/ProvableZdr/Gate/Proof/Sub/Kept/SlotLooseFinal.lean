import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinalSrc
import ProvableZdr.Gate.Proof.Sub.Kept.FdLooseAll
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoops
import ProvableZdr.Gate.Proof.Sub.Kept.CleanupLoop

/-! # `ChildSlotStep` and `BssFdSlotsStep` from the output spill word

The last two store groups of both censuses: `gate_phase`'s loops (`PhaseLoops`) and `memset`,
`memcpy` and `Request::cleanup` (`LibStores`). With them, `ChildSlotStep Parts` and
`ForkHistoryDefs.BssFdSlotsStep` hold from one premise, `SlotCalls.OutputSpill` (the output read's
record-pointer spill word, supplied by the seal spill rows). -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoose
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov

theorem phase_stores_keep : ∀ pc ∈ phaseLoopPCs, StoreKeeps pc := by
  intro pc mem
  have m := List.all_eq_true.mp phase_in pc mem
  rw [List.contains_iff_mem] at m
  exact @PhaseLoops.phaseLoops_keep pc m

theorem lib_stores_keep : ∀ pc ∈ libStorePCs, StoreKeeps pc := by
  intro pc mem
  have m := List.all_eq_true.mp lib_in pc mem
  rw [List.contains_iff_mem] at m
  exact @LibStores.libStores_keep pc m

theorem fd_phase_keep : ∀ pc ∈ fdPhasePCs, FdStoreKeeps pc := by
  intro pc mem
  have m := List.all_eq_true.mp fdPhase_in pc mem
  rw [Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne] at m
  exact @PhaseLoops.phaseLoops_keepFd pc m.1 m.2

theorem fd_lib_keep : ∀ pc ∈ fdLibPCs, FdStoreKeeps pc := by
  intro pc mem
  have m := List.all_eq_true.mp fdLib_in pc mem
  rw [Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne] at m
  exact @LibStores.libStores_keepFd' pc m.1 m.2

/-- `ChildSlotStep` from the output spill word. -/
theorem childSlotStep_of_spill (spill : SlotCalls.OutputSpill) : Sub.MTruncate.ChildSlotStep Parts :=
  childSlotStep_of_groups (main_stores_keep spill) phase_stores_keep lib_stores_keep spill

/-- `BssFdSlotsStep` from the output spill word. -/
theorem bssFdSlotsStep_of_spill (spill : SlotCalls.OutputSpill) : BssFdSlotsStep :=
  bssFdSlotsStep_of_groups fd_phase_keep fd_lib_keep spill

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoose
