import ProvableZdr.Llama2c.Parts.Forward.EntryCopy.Entry
import ProvableZdr.Llama2c.Parts.Forward.HqDown.Layout
import ProvableZdr.Llama2c.ChatLoop.PositionStep
import ProvableZdr.Llama2c.Parts.Forward

namespace ProvableZdr.Llama2c.Parts.Forward

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Parts.Forward Compute.Forward

/-- FFN down-projection fault layout. -/
theorem hqDown {l : Launch} (v : PositionVisit l)
    (geo : v.geometryAt v.store)
    (q : v.buffers.q ≠ 0) (sc : v.buffers.s ≠ 0) (null : v.buffers.hq = 0 ∨ v.buffers.hs = 0) :
    let a := v.activation
    ∀ r m, Entry.Started a.call r m a.pos a.token → KeptBytes a.call.mem m (Entry.writes a.call a.pos) →
      AttentionNorm.LayerWeights r m 0 → v.geometryAt m →
      Run.DownFaultLayout r m 0 a.pos a.arrays.file a.arrays.q a.arrays.s a.arrays.hq a.arrays.hs := by
  intro a r m start kept weights gm
  have entry := EntryCopy.entryCopyLayout v geo
  have localSlots := start.locals (entry.1.config.stack.ofSpace kept.space)
  have shape : Run.Shape a.call a.pos 0 r m (Entry.writes a.call a.pos) :=
    ⟨Run.Registers.atEntry start.registers, kept, start.saved, Run.slotsAtEntry localSlots,
     localSlots.input, localSlots.layer,
     fun _ _ fit => entry.2.2.field kept entry.1.injective entry.1.config.read fit⟩
  have pos : a.pos < 512 := by
    change (ForwardSite.position v.site v.regs).toNat < 512
    rw [v.selected.position]; exact v.limit
  exact HqDown.layout (LayerNorm.geom v gm) q sc null shape weights
    (LayerNorm.callSp v) (LayerNorm.callModel v) pos

end ProvableZdr.Llama2c.Parts.Forward
