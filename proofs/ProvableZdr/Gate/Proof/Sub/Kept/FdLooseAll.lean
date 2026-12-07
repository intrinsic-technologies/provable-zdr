import ProvableZdr.Gate.Proof.Sub.Kept.FdLoose
import ProvableZdr.Gate.Proof.Sub.Kept.SessionErr
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseAll
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.Fd

/-! # `FdLooseStores` from its six store groups

The 182 loose stores of `fdLoosePCs` split into
* `fdRbxStorePCs` (93) and the exit wipe (9): `FdLoose.lean`;
* `fdMainPCs` (55): `gate_main`'s scrubs (`SlotLoops.mainLoops_keepFd`, with `PhaseSaveApart` from
  the output spill);
* `0x4039a1`: the reap-error path's child-slot clear (`Session.fd_4039a1`);
* `fdPhasePCs` (17): `gate_phase`'s decrypt-failure wipe and NSM-buffer zero loop;
* `fdLibPCs` (7): `memset`, `memcpy` and `Request::cleanup`'s child-slot clear `0x40042e`.
`bssFdSlotsStep_of_groups` takes the last two groups and the output spill word. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoose
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov

theorem fdMain_in : fdMainPCs.all (fun pc => SlotLoops.mainLoopPCs.contains pc && pc != 0x400699) = true := by
  decide +kernel

/-- `gate_main`'s loop stores keep the descriptor bytes. -/
theorem fd_main_keep (spill : SlotCalls.OutputSpill) : ∀ pc ∈ fdMainPCs, FdStoreKeeps pc := by
  intro pc mem
  have m := List.all_eq_true.mp fdMain_in pc mem
  rw [Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne] at m
  exact @SlotLoops.mainLoops_keepFd (SaveCalls.phaseSaveApart_of spill) pc m.1 m.2

/-- `FdLooseStores` from the two groups not proved here and the output spill word. -/
theorem fdLooseStores_of (phase : ∀ pc ∈ fdPhasePCs, FdStoreKeeps pc)
    (lib : ∀ pc ∈ fdLibPCs, FdStoreKeeps pc) (spill : SlotCalls.OutputSpill) : FdLooseStores := by
  intro pc mem
  show FdStoreKeeps pc
  have g := List.all_eq_true.mp fd_groups pc mem
  simp only [Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at g
  rcases g with ((((r | w) | m) | p) | l) | e
  · exact @fd_rbx_stores_keep pc r
  · exact @fd_wipe_stores_keep pc w
  · exact @fd_main_keep spill pc m
  · exact @phase pc p
  · exact @lib pc l
  · subst e; exact @Session.fd_4039a1

/-- `BssFdSlotsStep` from the two store groups and the output spill word. -/
theorem bssFdSlotsStep_of_groups (phase : ∀ pc ∈ fdPhasePCs, FdStoreKeeps pc)
    (lib : ∀ pc ∈ fdLibPCs, FdStoreKeeps pc) (spill : SlotCalls.OutputSpill) : BssFdSlotsStep :=
  bssFdSlotsStep_of (fdLooseStores_of phase lib spill) spill

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoose
