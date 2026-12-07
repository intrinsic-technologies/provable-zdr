import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.FdScrubSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ScrubSitesSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ConstSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.PipeSrc
import ProvableZdr.Gate.Proof.Sub.Kept.FdLooseAllCore

/-! # Source-state footprints of every gate_main loop store. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops

private theorem fdMainStoreCases : ∀ pc ∈ SlotLoose.fdMainPCs,
    pc ∈ scrubPCs 0x400dca ∨ pc ∈ scrubPCs 0x400edf ∨
      pc ∈ scrubPCs 0x40100c ∨ pc ∈ scrubPCs 0x4010ef ∨ pc ∈ constPCs := by decide +kernel

theorem mainLoops_keepFdS (saved : PhaseR14SlotSrc) : ∀ pc ∈ SlotLoose.fdMainPCs, FdStoreKeepsS pc := by
  intro pc mem h s w i u es inv sf sel ip step
  rcases fdMainStoreCases pc mem with m | m | m | m | m
  · exact scrubFd_keepS (scrub_400dcaS saved) pc m inv sf sel ip step
  · exact scrubFd_keepS (scrub_400edfS saved) pc m inv sf sel ip step
  · exact scrubFd_keepS (scrub_40100cS saved) pc m inv sf sel ip step
  · exact scrubFd_keepS (scrub_4010efS saved) pc m inv sf sel ip step
  · exact constFd_keepS saved pc m inv sf sel ip step

private theorem mainStoreCases : ∀ pc ∈ SlotLoose.mainLoopPCs,
    pc ∈ scrubPCs 0x400dca ∨ pc ∈ scrubPCs 0x400edf ∨
      pc ∈ scrubPCs 0x40100c ∨ pc ∈ scrubPCs 0x4010ef ∨ pc ∈ constPCs ∨ pc = 0x400699 := by decide +kernel

theorem mainLoops_keepS (saved : PhaseR14SlotSrc) : ∀ pc ∈ SlotLoose.mainLoopPCs, StoreKeepsS pc := by
  intro pc mem h s w i u es inv sf sel ip step
  rcases mainStoreCases pc mem with m | m | m | m | m | rfl
  · exact scrub_keepS (scrub_400dcaS saved) pc m inv sf sel ip step
  · exact scrub_keepS (scrub_400edfS saved) pc m inv sf sel ip step
  · exact scrub_keepS (scrub_40100cS saved) pc m inv sf sel ip step
  · exact scrub_keepS (scrub_4010efS saved) pc m inv sf sel ip step
  · exact const_keepS saved pc m inv sf sel ip step
  · exact pipe_keepS inv sf sel ip step

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
