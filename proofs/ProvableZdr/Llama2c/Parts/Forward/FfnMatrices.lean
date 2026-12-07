import ProvableZdr.Llama2c.Parts.Forward.FfnMatrices.Body
import ProvableZdr.Llama2c.ChatLoop.PositionStep
import ProvableZdr.Llama2c.Parts.Forward

namespace ProvableZdr.Llama2c.Parts.Forward

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Parts.Forward Compute.Forward

/-- Reference normalization, matrices and activation. -/
theorem ffnMatrices {l : Launch} (v : PositionVisit l)
    (geo : v.geometryAt v.store)
    (owned : RunBuffersOwned v.entry v.store v.heap) :
    let a := v.activation
    ∀ i < 32, ∀ r m, Run.Shape a.call a.pos i r m a.writable →
      AttentionNorm.LayerWeights r m i → memLoad m (Entry.sp a.call + 44) 32 = BitVec.ofNat 32 i → v.geometryAt m →
      let ref := FFN.Incoming.reference r m i
      FFN.ScaleInput r ref a.pos i a.arrays.file a.arrays.q a.arrays.s ∧ FFN.QuantFields r ref a.pos i a.arrays.file a.arrays.q a.arrays.s ∧
      FFN.Matrices r ref i a.arrays.file a.arrays.q a.arrays.s (FFN.hiddenWrites r ref a.pos i a.arrays.file a.arrays.q a.arrays.s) ∧
      SwiGLU.ProductSpace r ref (FFN.mat .gate r ref i a.arrays.file a.arrays.q a.arrays.s) (FFN.mat .up r ref i a.arrays.file a.arrays.q a.arrays.s) := by
  intro a i hi r m shape weights _ gm
  have pos : a.pos < 512 := by
    change (ForwardSite.position v.site v.regs).toNat < 512
    rw [v.selected.position]; exact v.limit
  exact FfnMatrices.body (LayerNorm.geom v gm) (owned .xq).1 (owned .xs).1 hi shape weights
    (LayerNorm.callSp v) (LayerNorm.callModel v) pos

end ProvableZdr.Llama2c.Parts.Forward
