import ProvableZdr.Llama2c.Parts.Forward.InitialWrites.Stable
import ProvableZdr.Llama2c.Parts.Forward.InitialWrites.Suffix
import ProvableZdr.Llama2c.ChatLoop.PositionStep
import ProvableZdr.Llama2c.Parts.Forward

namespace ProvableZdr.Llama2c.Parts.Forward

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Parts.Forward Compute.Forward

/-- Preserve stable slots and descriptor through the FFN suffix. -/
theorem ffnSlots {l : Launch} (v : PositionVisit l)
    (geo : v.geometryAt v.store)
    (owned : RunBuffersOwned v.entry v.store v.heap) :
    let a := v.activation
    ∀ i < 32, ∀ r m, Run.Shape a.call a.pos i r m a.writable →
      AttentionNorm.LayerWeights r m i → memLoad m (Entry.sp a.call + 44) 32 = BitVec.ofNat 32 i → v.geometryAt m →
      (∀ j bits, (j, bits) ∈ FFN.Incoming.stable → Projection.Outside
        (word r 4 + BitVec.ofNat 64 j, bits / 8) (AttentionNorm.toHeadWrites r m i a.pos a.arrays.file a.arrays.q a.arrays.s)) ∧
      Apart m (Scores.model r m) 264 (word r 4) 280 ∧
      Projection.Outside (word r 4 + 112, 8)
        (FFN.layerSuffix r (FFN.Incoming.reference r m i) i a.arrays.file a.arrays.q a.arrays.s a.arrays.hq a.arrays.hs ++ [(word r 4 + 176, 8)]) := by
  intro a i hi r m shape _ _ geometry
  have g := LayerNorm.geom v geometry
  have model := LayerNorm.callModel v
  have sp := LayerNorm.callSp v
  have base := (Run.modelAt shape.memory shape.regs.sp).trans model
  have xb : word r 3 = LayerNorm.statePtr v .xb := by
    apply shape.regs.out.trans ((shape.memory.fields 144 64 ⟨by decide,by decide⟩).symm.trans ?_)
    change memLoad m (Entry.model a.call + 144) 64 = _
    rw [model]; exact g.load_xb
  have x : word r 14 = LayerNorm.statePtr v .x := by
    apply shape.regs.residual.trans ((shape.memory.fields 136 64 ⟨by decide,by decide⟩).symm.trans ?_)
    change memLoad m (Entry.model a.call + 136) 64 = _
    rw [model]; exact g.load_x
  have bound : a.pos < 512 := by
    change (ForwardSite.position v.site v.regs).toNat < 512
    rw [v.selected.position]; exact v.limit
  exact ⟨InitialWrites.stableOutside g (owned .xq).1 (owned .xs).1 hi shape sp model xb bound,
    InitialWrites.suffixOutside g (fun f => (owned f).1) (shape.regs.sp.trans sp) base x⟩

end ProvableZdr.Llama2c.Parts.Forward
