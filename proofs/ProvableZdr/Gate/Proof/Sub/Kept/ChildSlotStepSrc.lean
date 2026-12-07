import ProvableZdr.Gate.Proof.Sub.Kept.FdStepCore
import ProvableZdr.Gate.Proof.Sub.Kept.SlotCalls

/-! # The source-state step for ACTIVE and the child slot

The issuing operands supply the reply and blocked-wait footprints. A loose gate store uses
its source-state proof, and a crypto step uses the output-register bounds at its earlier call. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept
open Spec Spec.Gate

def SlotLooseStoresS : Prop := ∀ pc ∈ slotLoosePCs, StoreKeepsS pc

theorem childSlotStep_src_of (loose : SlotLooseStoresS) (spill : SlotCalls.OutputSpill) :
    Sub.MTruncate.ChildSlotStep SourceFacts := by
  intro h s w d u es inv sf _ step excluded
  let ops : SlotCalls.Operands := ⟨SlotCalls.ioctlRbx_src, spill⟩
  exact childSlotStep_at inv (parts_of_src sf) (past_of_src sf) step excluded
    (fun i hd active mem => loose _ mem inv sf active rfl (hd ▸ step))
    (fun split prior _ _ call _ q =>
      crypto_output_apart_at prior (callOutputRegs_of_src prior (src_prefix sf split)) call (protected_child q))
    ⟨SlotCalls.pendingCall_slot ops inv sf, fun _ _ _ found phase => SlotCalls.blocked_slot ops inv sf found phase⟩

end ProvableZdr.Gate.Proof.Sub.Kept
