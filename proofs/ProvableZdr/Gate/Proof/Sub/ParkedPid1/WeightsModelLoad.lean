import ProvableZdr.Gate.Proof.Sub.ParkedPid1.DescriptorFrame
import ProvableZdr.Gate.Proof.Sub.Pid1Table.WeightsSlotLive
import ProvableZdr.Gate.Proof.Sub.Pid1Table.WeightsCloseProof
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOwnership
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinalSrc
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.ReceiveWeightsFd

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude X86Proofs CallSetup Census
open Sub.Kept Sub.Pid1FdSources Sub.Pid1FdSources.ModelOpen Sub.Pid1OpenSites

/-- The model open installed file 7 in slot 2. At the WEIGHTS load its slot
is still held and the recorded descriptor word supplies R12. -/
theorem weightsModelLoad : WeightsModelLoad := by
  intro h s w i u es inv on pc step
  have src := inv.sourceFacts
  have bss : BssFdStepSrc := SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill
  have slot := Pid1Table.slot_model_at_weights descriptorFrame bss Pid1Prov.outputSpill
    Pid1Table.library_state_two inv src on pc
  have word := (model_at_word descriptorFrame bss inv src on
    (fun p => by cases p <;> rw [pc] <;> decide) (by rw [pc]; decide +kernel) slot).2
  have base := Session.Src.rbx_at _ (Nat.le_refl _) inv src _ (here_capture on)
    ⟨⟨0x403111,0x4032bb,[]⟩, by decide +kernel,
      by change 0x403111 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x4032bb; rw [pc]; decide, List.nil_prefix⟩
  change s.regValue .rbx = 0x44e040 at base
  have load := Receive.weights_writer_fd_load inv.endpoint.refined.machine on pc step
  rw [base] at load
  change u.regValue .r12 = (memLoad s.external 0x5510dc 32).signExtend 64 at load
  rw [load, word]
  exact slot

end ProvableZdr.Gate.Proof.Sub.ParkedPid1
