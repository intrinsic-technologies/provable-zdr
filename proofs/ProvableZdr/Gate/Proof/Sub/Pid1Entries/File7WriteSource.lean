import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteDomain
import ProvableZdr.Gate.Proof.Machine.Extra.IoReply

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The pending write uses PID 1's current descriptor table, so the measured
WEIGHTS write wrapper excludes an outstanding child at the reply source. -/
theorem file7WriteNoChild_of_source {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : Extra.KernelStop.IoFile7NoChild h s := by
  intro call _ nr f found target _
  rw [Quiet.rawFile_eq call.selected] at found
  exact ModelFile.pending_no_child inv src call
    (BitVec.eq_of_toNat_eq nr) found target

end ProvableZdr.Gate.Proof.Pid1Entries
