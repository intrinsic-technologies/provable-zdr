import ProvableZdr.Gate.Proof.Sub.Kept.WipeStoreCore
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ScrubWipeSrc

/-! # The exit wipe preserves the child slot and descriptor bytes at each source state. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoose

theorem wipe_stores_keepS : ∀ pc ∈ wipeStorePCs, StoreKeepsS pc := by
  intro pc mem h s w i u es inv sf active ip step x addr
  exact wipe_stores_frame pc mem inv (Pid1Entries.Wipe.postInvS inv sf) active ip step x
    (child_outside_wipe addr)

theorem fd_wipe_stores_keepS : ∀ pc ∈ wipeStorePCs, FdStoreKeepsS pc := by
  intro pc mem h s w i u es inv sf active ip step x addr
  exact wipe_stores_frame pc mem inv (Pid1Entries.Wipe.postInvS inv sf) active ip step x
    (fd_outside_wipe addr)

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoose
