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

/-- Transport the geometry through the push and layer-zero copy. -/
theorem hqGeometry {l : Launch} (v : PositionVisit l)
    (geo : v.geometryAt v.store) (q : v.buffers.q ≠ 0) (sc : v.buffers.s ≠ 0) :
    let a := v.activation
    ∀ r m, Entry.Started a.call r m a.pos a.token → KeptBytes a.call.mem m (Entry.writes a.call a.pos) →
      v.geometryAt m := by
  intro a r m _ kept
  have g := LayerNorm.geom v geo
  have reg : word v.regs 4 = LayerNorm.top v - 3352 := v.selected.stack.trans (chatCaller_sp_eq v.entry)
  have push : word v.regs 4 - 8 = HqFault.ChatZoneGeom.sp (LayerNorm.top v) + BitVec.ofNat 64 360 := by
    rw [reg]; unfold HqFault.ChatZoneGeom.sp; bv_omega
  have pushed : KeptBytes v.store a.call.mem [(word v.regs 4 - 8, 8)] := KeptBytes.store ..
  have gc := VisitGeometry.afterLayerWrites g q sc pushed (by
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    rw [push]
    exact Or.inl (LayerNorm.stackBand_of_add g (off := 360) (n := 8) (by decide) (by decide)))
  have x : Entry.x a.call = LayerNorm.statePtr v .x := by
    unfold Entry.x; rw [LayerNorm.callModel v]; exact gc.load_x
  exact VisitGeometry.geometryAt v (VisitGeometry.afterLayerWrites gc q sc kept
    (VisitGeometry.entryWrites gc (LayerNorm.callSp v) x))

end ProvableZdr.Llama2c.Parts.Forward
