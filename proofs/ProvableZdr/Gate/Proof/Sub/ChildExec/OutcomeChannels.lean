import ProvableZdr.Gate.Proof.Sub.ChildExec.OutcomeAtFork
import ProvableZdr.Gate.Proof.Sub.ChildExec.StatusHoldWindow
import ProvableZdr.Gate.Proof.Sub.ChildExec.StatusReaders
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ChildWriteFd
import ProvableZdr.Gate.Proof.Sub.PreExec.NoTrap
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pid1FdsFrame
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.ChildPipeOutcome

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser Contracts.Attempt Sub.PhaseWindows

/-- The write descriptor comes from the child's saved reporter arguments, and
its peer remains open on the interval from this fork to the source state. -/
theorem childOutcome_of_channels (safe : Llama2c.PrefixConfined engineElf)
    (reached : ∀ {h s}, Reached installed h s → ∃ w, Invariant installed h s w)
    (voluntary : NoVoluntaryExits) :
    ChildOutcome installed := by
  have frame : Sub.Pid1OpenSites.Pid1FdsFrame := fun inv mi =>
    KernelFrame.pid1Fds_frame_at inv mi
      (KernelFrame.AllEntriesBacked.of_prefix inv.reached inv inv.sourceFacts.prefixMachine)
  intro h s boot
  exact childOutcome_of_writeFd safe reached frame KfSigkill.childWriteFd voluntary KfSigkill.preExecNoTrap
    Quiet.Handlers.writeFills Quiet.Handlers.pipeDrain statusReaders statusHeld boot

end ProvableZdr.Gate.Proof.Sub.ChildExec
