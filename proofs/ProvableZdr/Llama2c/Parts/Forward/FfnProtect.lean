import ProvableZdr.Llama2c.Parts.Forward.FfnProtect.Writes
import ProvableZdr.Llama2c.ChatLoop.PositionStep
import ProvableZdr.Llama2c.Parts.Forward

namespace ProvableZdr.Llama2c.Parts.Forward

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Parts.Forward Compute.Forward

/-- Reference-state FFN write protection. -/
theorem ffnProtect {l : Launch} (v : PositionVisit l)
    (geo : v.geometryAt v.store)
    (owned : RunBuffersOwned v.entry v.store v.heap) :
    let a := v.activation
    ∀ i < 32, ∀ r m, Run.Shape a.call a.pos i r m a.writable →
      AttentionNorm.LayerWeights r m i → memLoad m (Entry.sp a.call + 44) 32 = BitVec.ofNat 32 i → v.geometryAt m →
      FFN.Incoming.Protect r (FFN.Incoming.reference r m i) i a.arrays.file a.arrays.q a.arrays.s a.arrays.hq a.arrays.hs
        (FFN.Incoming.slotWrites r i ++ AttentionNorm.toHeadWrites r m i a.pos a.arrays.file a.arrays.q a.arrays.s) := by
  intro a i hi r m shape weights index layout
  have g := LayerNorm.geom v layout
  let top := LayerNorm.top v
  have model : Entry.model a.call = HqFault.ChatZoneGeom.tr top := LayerNorm.callModel v
  have sp := shape.regs.sp.trans (LayerNorm.callSp v)
  have modelAt := (Run.modelAt shape.memory shape.regs.sp).trans model
  have xb : word r 3 = LayerNorm.statePtr v .xb := by
    apply shape.regs.out.trans ((shape.memory.fields 144 64 ⟨by decide, by decide⟩).symm.trans ?_)
    change memLoad m (Entry.model a.call + 144) 64 = _
    rw [model]; exact g.load_xb
  have posLt : a.pos < 512 := by
    change (ForwardSite.position v.site v.regs).toNat < 512
    rw [v.selected.position]; exact v.limit
  have writes := FfnProtect.layerWrites g hi shape (LayerNorm.callSp v) model xb posLt
  have desc := LayerNorm.outside_modelSub_of_layer g (owned .xq).1 (owned .xs).1
    (off := 176) (len := 16) (by decide) writes
  have hidden := LayerNorm.outside_modelSub_of_layer g (owned .xq).1 (owned .xs).1
    (off := 192) (len := 16) (by decide) writes
  have group := LayerNorm.outside_gs_of_layer g (owned .xq).1 (owned .xs).1 writes
  have weight (f : Weight) (bound : i < f.layers) :=
    LayerNorm.outside_weightDesc16_of_layer g (owned .xq).1 (owned .xs).1 f bound writes
  have stack : Musl.Fmt.Region m (word r 4) 280 := by
    rw [sp]; exact g.stack_region (by decide)
  have sep : Apart m (Scores.model r m) 264 (word r 4) 280 := by
    rw [modelAt, sp]
    apply g.injective.apart g.model_read.1 (g.stack_region (n := 280) (by decide)).read.1
    right
    have hm := g.tr_toNat
    have hs := g.sp_toNat
    have ht := g.top_low
    change (HqFault.ChatZoneGeom.sp (LayerNorm.top v)).toNat + 280 ≤
      (HqFault.ChatZoneGeom.tr (LayerNorm.top v)).toNat
    omega
  have ref := FFN.Incoming.refers (layer := i) stack (by rw [modelAt]; exact g.model_read) sep
  have modelRef : Scores.model r (FFN.Incoming.reference r m i) = Scores.model r m := ref.model
  have field (off : Nat) (fit : Compute.Forward.Fits off 8 264) :
      memLoad (FFN.Incoming.reference r m i)
          (Scores.model r (FFN.Incoming.reference r m i) + BitVec.ofNat 64 off) 64 =
        memLoad m (HqFault.ChatZoneGeom.tr top + BitVec.ofNat 64 off) 64 := by
    rw [modelRef, ref.fields off 64 fit, modelAt]
  let table (off : BitVec 64) := memLoad (FFN.Incoming.reference r m i)
    (Scores.model r (FFN.Incoming.reference r m i) + off) 64
  have att : table 88 = LayerNorm.weightPtr v (.descriptor .attentionOut) :=
    (field 88 ⟨by decide, by decide⟩).trans g.load_wAttOut
  have gate : table 96 = LayerNorm.weightPtr v (.descriptor .gate) :=
    (field 96 ⟨by decide, by decide⟩).trans g.load_wGate
  have down : table 104 = LayerNorm.weightPtr v (.descriptor .down) :=
    (field 104 ⟨by decide, by decide⟩).trans g.load_wDown
  have up : table 112 = LayerNorm.weightPtr v (.descriptor .up) :=
    (field 112 ⟨by decide, by decide⟩).trans g.load_wUp
  constructor
  · rw [ref.ptr, shape.regs.sp, shape.memory.ptr, model]
    exact desc
  · have h := shape.memory.slots ⟨224,64,Entry.model a.call+192⟩ (by simp [Run.permanent])
    change memLoad m (Entry.sp a.call + 224) 64 = Entry.model a.call + 192 at h
    rw [ref.hiddenPtr, shape.regs.sp, h, model]
    exact hidden
  · exact group
  · exact group
  · change Projection.Outside (memLoad _ (word r 4 + 208) 64 + table 88, 16) _
    rw [ref.offset, att, BitVec.add_comm (QKV.delta i)]
    exact weight .attentionOut hi
  · intro site
    cases site
    · change Projection.Outside (table 96 + memLoad _ (word r 4 + 208) 64, 16) _
      rw [ref.offset, gate]
      exact weight .gate hi
    · change Projection.Outside (table 112 + memLoad _ (word r 4 + 208) 64, 16) _
      rw [ref.offset, up]
      exact weight .up hi
  · change Projection.Outside (memLoad _ (word r 4 + 208) 64 + table 104, 16) _
    rw [ref.offset, down, BitVec.add_comm (QKV.delta i)]
    exact weight .down hi

end ProvableZdr.Llama2c.Parts.Forward
