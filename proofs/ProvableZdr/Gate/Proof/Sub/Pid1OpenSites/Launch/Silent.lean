import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Interface

/-! # `Silent`: a launch call without socket output (moved from `Observe.lean`)

The structure is unchanged; it moved here so that modules below `Machine/HistoryInduction`
(the source-facts forms of `PostForkSilent`) can state it. `Observe.lean` imports this file. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- A launch call of PID 1 under the active attempt, on an edge without socket output and with
the NSM log kept. -/
structure Silent (h : List Edge) (e : Edge) (c : Call) (i : Nat) (q : Attempt) : Prop where
  step : CallStep h e c i q
  quiet : e.events.filterMap installed.vsock.output = []
  nsm : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
