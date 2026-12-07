import ProvableZdr.Llama2c.Parts.Forward.InitialWrites.Entry
import ProvableZdr.Llama2c.ChatLoop.PositionStep
import ProvableZdr.Llama2c.Parts.Forward

namespace ProvableZdr.Llama2c.Parts.Forward

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Parts.Forward Compute.Forward

/-- Cover entry writes, residual and logits reads, and the layer spill. -/
theorem initialWrites {l : Launch} (v : PositionVisit l)
    (geo : v.geometryAt v.store)
    (owned : RunBuffersOwned v.entry v.store v.heap) :
    let a := v.activation
    Run.Contained (Entry.writes a.call a.pos) a.writable ∧
      Readable a.call.mem (Entry.x a.call) 16384 ∧
      Run.Preserves a.call a.pos [(Entry.sp a.call + 44, 4)] a.writable ∧
      Readable a.call.mem (Run.logits a.call) 128000 := InitialWrites.entryFacts v geo owned

end ProvableZdr.Llama2c.Parts.Forward
