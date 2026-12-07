import ProvableZdr.Llama2c.Parts.Forward.EntryCopy.Entry

namespace ProvableZdr.Llama2c.Parts.Forward

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Parts.Forward Compute.Forward

/-- Build the forward entry and embedding-copy input. -/
theorem entryCopy {l : Launch} (v : PositionVisit l)
    (geo : v.geometryAt v.store) :
    let a := v.activation
    Entry.CopyInput a.call a.pos a.token :=
  (EntryCopy.entryCopyLayout v geo).1

end ProvableZdr.Llama2c.Parts.Forward
