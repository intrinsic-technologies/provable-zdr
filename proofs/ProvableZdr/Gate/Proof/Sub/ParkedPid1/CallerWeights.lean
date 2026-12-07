import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunWeightsFd
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunAgreement
import ProvableZdr.Gate.Proof.Sub.Pid1Table.WeightsCloseProof
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinalSrc
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser LinuxUserPrelude Sub.Kept Sub.Pid1OpenSites

/-- The source history backs the model file named by RDI at the WEIGHTS write CALL. -/
theorem weightsCallerFile {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x4031e9) :
    ∃ f, descriptorFile? s pid1 ((s.regValue .rdi).setWidth 32).toNat = some f ∧
      f.target = .file 7 := by
  have agree : Pid1FdSources.SourceAgreement :=
    fun prior facts => Pid1Table.ledgerAgrees_of_history prior facts.prefixMachine
  obtain ⟨arg, g, slot, target⟩ := Pid1Table.weights_caller_ledger agree
    (SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill) Pid1Prov.outputSpill
    Pid1Table.library_state_two inv src on (BitVec.eq_of_toNat_eq pc)
  obtain ⟨f, found, _, kept⟩ := (agree inv src).held 2 g slot
  rw [arg]
  refine ⟨f, found, ?_⟩
  have same := kept.eq ⟨by rw [target]; nofun, by rw [target]; nofun, by rw [target]; nofun⟩
  exact same.trans target

end ProvableZdr.Gate.Proof.Sub.ParkedPid1
