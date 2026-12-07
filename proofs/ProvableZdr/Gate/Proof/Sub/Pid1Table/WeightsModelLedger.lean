import ProvableZdr.Gate.Proof.Sub.Pid1Table.PrevInstruction
import ProvableZdr.Gate.Proof.Sub.Pid1Table.BootCloses
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CreateStore

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census
open Sub.Kept Sub.Pid1FdSources Sub.Pid1FdSources.ModelOpen Sub.Pid1OpenSites

/-- The preceding LOAD instruction installed the model descriptor, and the interleaving
between it and the state-byte store leaves the ledger untouched. -/
theorem model_slot_at_state_two_store_of_agreement (agree : SourceAgreement) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x400ff9) :
    SlotModel (pid1FdLedger h) := by
  obtain ⟨pre,e,_,_,_,_,prior,old,_,active,ip,_,_,ledger,_⟩ :=
    prev_instruction (q := 0x400ff3) inv src on pc (by decide +kernel) (by decide) (by decide) (by decide)
  rw [ledger]
  exact (create_store_of_agreement agree prior old active ip).2.1

end ProvableZdr.Gate.Proof.Sub.Pid1Table
