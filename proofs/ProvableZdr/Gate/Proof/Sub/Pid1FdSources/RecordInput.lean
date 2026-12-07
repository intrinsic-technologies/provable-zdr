import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.SessionSlots

/-! # The descriptor ledger across record reception

The header and body reads leave PID 1's descriptor ledger intact through the
main phase switch. The live slot classes identify the session socket as fd 1
on each pass through the record loop.
-/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude
open Sub.Kept Sub.Pid1OpenSites PipeSlots CallSetup Census
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

private def parse : Row where
  anchors := [Span.at 0x400b5d]
  live := [⟨0x400b66,0x400d32,[]⟩, ⟨0x400d9e,0x400da8,[]⟩,
    ⟨0x400e7a,0x400e89,[]⟩, ⟨0x400fae,0x400fb8,[]⟩,
    ⟨0x4000c0,0x4000d0,[0x400b79]⟩, ⟨0x4000c0,0x4000d0,[0x400ceb]⟩]

private theorem parseClosed : parse.closed = true := by kept_closed parse

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
