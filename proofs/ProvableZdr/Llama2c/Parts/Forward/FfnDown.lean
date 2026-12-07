import ProvableZdr.Llama2c.Parts.Forward.ShapeGeometry.Down
import ProvableZdr.Llama2c.Parts.Forward.LayerNorm.Geometry

namespace ProvableZdr.Llama2c.Parts.Forward

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Parts.Forward Compute.Forward

/-- Reference down projection and layer counter. -/
theorem ffnDown {l : Launch} (v : PositionVisit l)
    (geo : v.geometryAt v.store)
    (owned : RunBuffersOwned v.entry v.store v.heap) :
    let a := v.activation
    ∀ i < 32, ∀ r m, Run.Shape a.call a.pos i r m a.writable →
      AttentionNorm.LayerWeights r m i → memLoad m (Entry.sp a.call + 44) 32 = BitVec.ofNat 32 i → v.geometryAt m →
      let ref := FFN.Incoming.reference r m i
      Projection.Outside (word r 4 + 248, 8) (FFN.hiddenWrites r ref a.pos i a.arrays.file a.arrays.q a.arrays.s) ∧
      FFN.DownInput r ref a.arrays.hq a.arrays.hs (FFN.activatedWrites r ref a.pos i a.arrays.file a.arrays.q a.arrays.s) ∧
      FFN.DownProjection r ref (FFN.downMatrix r ref i a.arrays.file a.arrays.hq a.arrays.hs)
        (FFN.downWrites r ref a.pos i a.arrays.file a.arrays.q a.arrays.s a.arrays.hq a.arrays.hs) ∧
      FFN.CounterInput r ref i (FFN.layerWrites r ref a.pos i a.arrays.file a.arrays.q a.arrays.s a.arrays.hq a.arrays.hs) := by
  intro a i hi r m shape _ _ gm
  have pos : a.pos < 512 := by
    change (ForwardSite.position v.site v.regs).toNat < 512
    rw [v.selected.position]
    exact v.limit
  exact ShapeGeometry.body gm (fun f => (owned f).1) shape (LayerNorm.callSp v) (LayerNorm.callModel v) hi pos

end ProvableZdr.Llama2c.Parts.Forward
