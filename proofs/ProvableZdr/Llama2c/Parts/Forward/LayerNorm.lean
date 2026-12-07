import ProvableZdr.Llama2c.Parts.Forward.LayerNorm.Norm
import ProvableZdr.Llama2c.ChatLoop.PositionStep
import ProvableZdr.Llama2c.Parts.Forward

namespace ProvableZdr.Llama2c.Parts.Forward

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Parts.Forward Compute.Forward

/-- Attention normalization and quantizer inputs. -/
theorem layerNorm {l : Launch} (v : PositionVisit l)
    (geo : v.geometryAt v.store)
    (owned : RunBuffersOwned v.entry v.store v.heap) :
    let a := v.activation
    ∀ i < 32, ∀ r m, Run.Shape a.call a.pos i r m a.writable →
      AttentionNorm.LayerWeights r m i → memLoad m (Entry.sp a.call + 44) 32 = BitVec.ofNat 32 i → v.geometryAt m →
      AttentionNorm.Input r m ∧ AttentionNorm.QuantInput r m a.pos a.arrays.q a.arrays.s := by
  intro a i hi r m shape weights index layout
  have g := LayerNorm.geom v layout
  have model : Entry.model a.call = HqFault.ChatZoneGeom.tr (LayerNorm.top v) := LayerNorm.callModel v
  have out := shape.memory.fields 144 64 ⟨by decide, by decide⟩
  have xb : word r 3 = LayerNorm.statePtr v .xb := by
    apply shape.regs.out.trans (out.symm.trans ?_)
    change memLoad m (Entry.model a.call + 144) 64 = _
    rw [model]; exact g.load_xb
  have posLt : v.activation.pos < 512 := by
    change (ForwardSite.position v.site v.regs).toNat < 512
    rw [v.selected.position]; exact v.limit
  have x := shape.memory.fields 136 64 ⟨by decide, by decide⟩
  have residual : Entry.x v.activation.call = LayerNorm.statePtr v .x := by
    apply x.symm.trans
    change memLoad m (Entry.model a.call + 136) 64 = _
    rw [model]; exact g.load_x
  exact LayerNorm.norm g (owned .xq).1 (owned .xs).1 hi shape (LayerNorm.callSp v) model residual xb posLt weights

end ProvableZdr.Llama2c.Parts.Forward
