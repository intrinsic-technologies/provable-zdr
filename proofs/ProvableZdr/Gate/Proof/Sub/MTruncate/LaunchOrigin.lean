import ProvableZdr.Gate.Proof.Sub.Pid1Entries.LoadEntry
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkAll
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Idle
import ProvableZdr.Gate.Proof.Sub.MTruncate.ReqEntryArrival
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.StartOrigin

/-! # K in the statements

`Launch.ReqEntryArrival` (K), from `Sub/Pid1OpenSites/Launch/StartOrigin.lean`, closed by
`ReqEntry.reqEntryArrival`. The `_of` form takes the read-section walk's four inputs and uses only
the three allowed axioms. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate.ReqEntry
open Spec Spec.Gate LinuxUser Pid1Entries

/-- **K** in the statement. -/
theorem launchReqEntryArrival : Pid1OpenSites.Launch.ReqEntryArrival :=
  reqEntryArrival

end ProvableZdr.Gate.Proof.Sub.MTruncate.ReqEntry
