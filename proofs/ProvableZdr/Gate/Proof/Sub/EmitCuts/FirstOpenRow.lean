import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop
open Kept Census Census.Prov CallSetup

/-- Up to the first saved truncating open, shared syscall and wipe wrappers have their
own pre-truncation callers. Neither the retry loop nor the terminal epilogue
has an edge back to this part of the program. -/
def beforeFirst : Row where
  anchors := [.at 0x400000]
  live := [⟨0x400003,0x400046,[]⟩,⟨0x400047,0x400082,[0x40003e]⟩,
    ⟨0x400083,0x40008a,[]⟩,⟨0x4000c0,0x40021f,[]⟩,
    ⟨0x400220,0x400234,[0x4004c7]⟩,⟨0x400220,0x400234,[0x4005cb]⟩,
    ⟨0x400220,0x400234,[0x4006a7]⟩,⟨0x400220,0x400234,[0x4006f7]⟩,
    ⟨0x400220,0x400234,[0x400a6c]⟩,⟨0x400220,0x400234,[0x4032ad]⟩,
    ⟨0x400220,0x400234,[0x403409]⟩,⟨0x400220,0x400234,[0x4037d9]⟩,
    ⟨0x400220,0x400234,[0x4037fd]⟩,⟨0x400220,0x400234,[0x403821]⟩,
    ⟨0x400220,0x400234,[0x403a28]⟩,⟨0x400240,0x40032f,[]⟩,
    ⟨0x400330,0x40034b,[0x400f56]⟩,⟨0x400330,0x40034b,[0x403849]⟩,
    ⟨0x400350,0x4003cf,[]⟩,⟨0x4003d0,0x4003e6,[0x4008c9]⟩,⟨0x4003f0,0x4008c9,[]⟩,⟨0x400980,0x406fff,[]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem beforeFirst_closed : beforeFirst.closed = true := by
  kept_closed beforeFirst

end ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop
