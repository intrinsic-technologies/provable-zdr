import ProvableZdr.Gate.Proof.Sub.Pid1Entries.CatalogUmask
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextHistory
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextGroup
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextOrdinary
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextRetries

namespace ProvableZdr.Gate.Proof.Pid1Entries
open FsContexts

/-- Every context available to PID 1 inherits the boot umask through fork and keeps
it through task teardown and blocked-call retries. -/
theorem pid1Umask_of_catalog (catalog : RawRows DefaultMask catalogRows) : Pid1Umask :=
  pid1Umask_of_rows catalog (ordinary_rawRows DefaultMask) (group_rawRows DefaultMask)
    (retries DefaultMask)

end ProvableZdr.Gate.Proof.Pid1Entries
