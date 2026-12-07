import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ConstCore
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthSrc
import ProvableZdr.Gate.Proof.Sub.Kept.FdStepCore
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ScrubWipeSrc

/-! # The session wipe under the source-state scrub walk. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops

theorem const_keepS (saved : PhaseR14SlotSrc) : ∀ pc ∈ constPCs, StoreKeepsS pc := by
  intro pc mem h s w i u es inv sf sel ip step x addr
  exact const_stores_frame pc mem inv (Pid1Entries.Scrub.inv_ofS (scrubLength_src saved) inv sf)
    sel ip step x (child_below_const addr)

theorem constFd_keepS (saved : PhaseR14SlotSrc) : ∀ pc ∈ constPCs, FdStoreKeepsS pc := by
  intro pc mem h s w i u es inv sf sel ip step x addr
  exact const_stores_frame pc mem inv (Pid1Entries.Scrub.inv_ofS (scrubLength_src saved) inv sf)
    sel ip step x (fd_below_const addr)

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
