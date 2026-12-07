import ProvableZdr.Llama2c.Parts.Forward.VisitGeometry.Geometry
import ProvableZdr.Llama2c.ChatLoop.PositionStep
import ProvableZdr.Llama2c.Parts.Forward

namespace ProvableZdr.Llama2c.Parts.Forward

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Parts.Forward Compute.Forward

/-- Extract stack, checkpoint and allocation geometry at the call. -/
theorem visitGeometry {l : Launch} (v : PositionVisit l)
    (compute : TransformerCompute v.heap v.store (mainBase v.entry)) : v.geometryAt v.store := by
  obtain ⟨wp, sp, g⟩ := HqFault.ChatZoneGeom.ofPersistent v.persistent v.facts.mainHeap
    ⟨compute.gs, compute.weights, compute.config, compute.state⟩
  have obj := g.wObj
  have inst := g.sInst
  change ProvableZdr.Llama2c.MapWeights.Object _ (HqFault.ChatZoneGeom.tr (LayerNorm.top v) + 32) _ _ _ at obj
  change ProvableZdr.Llama2c.RunState.Installed _ (HqFault.ChatZoneGeom.tr (LayerNorm.top v) + 136) _ at inst
  rw [HqFault.ChatZoneGeom.tr_eq_mainBase] at obj inst
  have weights : LayerNorm.weightPtr v = wp := by
    funext a
    cases a with
    | embedding => exact obj.tokens
    | descriptor f => exact obj.table f
  have state : LayerNorm.statePtr v = sp := funext inst.slot
  apply VisitGeometry.geometryAt
  rw [weights, state]
  exact g

end ProvableZdr.Llama2c.Parts.Forward
