import ProvableZdr.Gate.Proof.Pid1Prov.ForkDirectory
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.CatalogUmask
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextHistory
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextOrdinary
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextGroup
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextRetries

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser Pid1Entries.FsContexts

/-- At the parent's pending fork its filesystem context still names the boot directory. -/
theorem rootCwd_at_fork {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) : Extra.ChildTrack.RootCwd s pid1 :=
  Pid1Prov.rootCwd_at_fork_of_table src call <|
    all_of_rows (q := fun fs => fs.currentDirectory = 0) rfl catalog_rawRows
      (ordinary_rawRows _) (group_rawRows _) (retries _) inv src

end ProvableZdr.Gate.Proof.Sub.ChildSetup
