import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoose
import ProvableZdr.Gate.Proof.Sub.Kept.SlotCallsRbx
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
import ProvableZdr.Gate.Proof.Sub.Kept.SaveCalls

/-! # `SlotLooseStores` from its five store groups

The 185 loose stores of `slotLoosePCs` split into
* `rbxStorePCs` (95): stores through the session pointer `rbx` (`SlotLoose.rbx_stores_keep`);
* `wipeStorePCs` (9): the exit wipe (`SlotLoose.wipe_stores_keep`);
* `mainLoopPCs` (56): `gate_main`'s body scrubs and the pipe-array loop at `0x400699`;
* `phaseLoopPCs` (18): `gate_phase`'s decrypt-failure wipe, its NSM-buffer zero loop and its
  pipe-close loop;
* `libStorePCs` (7): `memset`, `memcpy` and `Request::cleanup`.
`slotLooseStores_of` takes the last three groups; with them, `childSlotStep_of_groups` gives
`ChildSlotStep` from the output spill word. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoose
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov

/-- (a) of `ChildSlot` from the three groups not proved in `SlotLoose.lean`. -/
theorem slotLooseStores_of (main : ∀ pc ∈ mainLoopPCs, StoreKeeps pc)
    (phase : ∀ pc ∈ phaseLoopPCs, StoreKeeps pc) (lib : ∀ pc ∈ libStorePCs, StoreKeeps pc) :
    SlotLooseStores := by
  intro pc mem
  show StoreKeeps pc
  have g := List.all_eq_true.mp loose_groups pc mem
  simp only [Bool.or_eq_true, List.contains_iff_mem] at g
  rcases g with (((r | w) | m) | p) | l
  · exact @rbx_stores_keep pc r
  · exact @wipe_stores_keep pc w
  · exact @main pc m
  · exact @phase pc p
  · exact @lib pc l

/-- `gate_main`'s loop stores (`SlotLoops.mainLoops_keep`), with `PhaseSaveApart` from the output
spill word (`SaveCalls.phaseSaveApart_of`). -/
theorem main_stores_keep (spill : SlotCalls.OutputSpill) : ∀ pc ∈ mainLoopPCs, StoreKeeps pc := by
  intro pc mem
  have same : mainLoopPCs.all (fun pc => SlotLoops.mainLoopPCs.contains pc) = true := by decide +kernel
  have m := List.all_eq_true.mp same pc mem
  rw [List.contains_iff_mem] at m
  exact @SlotLoops.mainLoops_keep (SaveCalls.phaseSaveApart_of spill) pc m

/-- `ChildSlotStep` from the three store groups and the output spill word. -/
theorem childSlotStep_of_groups (main : ∀ pc ∈ mainLoopPCs, StoreKeeps pc)
    (phase : ∀ pc ∈ phaseLoopPCs, StoreKeeps pc) (lib : ∀ pc ∈ libStorePCs, StoreKeeps pc)
    (spill : SlotCalls.OutputSpill) : Sub.MTruncate.ChildSlotStep Parts :=
  childSlotStep_of (slotLooseStores_of main phase lib) slotCryptoApart (SlotCalls.slotCallsApart_of spill)

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoose
