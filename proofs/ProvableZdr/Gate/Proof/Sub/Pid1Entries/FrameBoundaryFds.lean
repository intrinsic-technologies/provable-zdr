import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FrameBoundarySource
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinalSrc
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser

/-- At the record back edge, the two arm read descriptors retain their pipe files. -/
theorem frameBoundaryAtBack_of_fds
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x401146) :
    (monAt installed h).session.pending = .empty :=
  frameBoundaryAtBack_of_source
    (Sub.Kept.SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill) inv src sel pc

end ProvableZdr.Gate.Proof.Pid1Entries
