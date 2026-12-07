import ProvableZdr.Llama2c.Parts.Forward.LayerNorm.Geometry

namespace ProvableZdr.Llama2c.Parts.Forward

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Parts.Forward Compute.Forward

open LayerNorm Llama2c.ChatLoop.HqFault Compute

/-- Transport the geometry through the normal write footprint. -/
theorem shapeGeometry {l : Launch} (v : PositionVisit l)
    (geo : v.geometryAt v.store) (owned : RunBuffersOwned v.entry v.store v.heap) :
    let a := v.activation
    ∀ i r m, Run.Shape a.call a.pos i r m a.writable → v.geometryAt m := by
  intro a i r m shape
  have g := geom v geo
  let t := LayerNorm.top v
  let p := HqFault.ChatZoneGeom.sp t
  have rsp : word v.regs 4 = p + 368 := by
    have s := callSp v
    change (ForwardSite.call v.site v.regs v.store).rsp - 360 = p at s
    rw [ForwardSite.stack] at s
    bv_omega
  let W := [(word v.regs 4 - 8,8)] ++ v.activation.writable
  have push : KeptBytes v.store v.activation.call.mem [(word v.regs 4 - 8,8)] :=
    KeptBytes.store _ _ _
  have fr : KeptBytes v.store m W := push.trans shape.memory.frame
  have facts (w : Range) (hw : w ∈ W) :
      w.1.toNat + w.2 ≤ Memory.userLimit ∧ NumDisjoint (HqFault.ChatZoneGeom.tr t,264) w ∧
      NumDisjoint (0x413000,0x2de8) w ∧ NumDisjoint (0x417324,4) w ∧
      ∀ f : Weight, NumDisjoint (weightPtr v (.descriptor f),16*f.layers) w := by
    change w ∈ (word v.regs 4 - 8,8) :: (word v.regs 4 - 496,488) ::
      ProvableZdr.Llama2c.RunState.Field.all.map (fun f => (statePtr v f,f.bytes)) at hw
    simp only [List.mem_cons,List.mem_map] at hw
    rcases hw with rfl | rfl | ⟨f,_,rfl⟩
    · have e : word v.regs 4 - 8 = p + 360 := by rw [rsp]; bv_omega
      rw [e]
      have h := g.sp_add_toNat (off := 360) (by decide)
      change (p+360).toNat = p.toNat+360 at h
      have band : LayerWrite t (statePtr v) (p + 360,8) :=
        Or.inl (by change p.toNat - 128 ≤ (p+360).toNat ∧ (p+360).toNat+8 ≤ p.toNat+368
                   omega)
      obtain ⟨a,b,c,d,e,_⟩ := layerWrite_facts g (owned .xq).1 (owned .xs).1 band
      exact ⟨a,b,c,d,e⟩
    · have e : word v.regs 4 - 496 = p - 128 := by rw [rsp]; bv_omega
      rw [e]
      have h := g.sp_sub_toNat (d := 128) (by decide)
      change (p-128).toNat = p.toNat-128 at h
      have hsp := g.sp_toNat
      change p.toNat = _ at hsp
      have := g.top_low
      have band : LayerWrite t (statePtr v) (p - 128,488) :=
        Or.inl (by change p.toNat - 128 ≤ (p-128).toNat ∧ (p-128).toNat+488 ≤ p.toNat+368
                   omega)
      obtain ⟨a,b,c,d,e,_⟩ := layerWrite_facts g (owned .xq).1 (owned .xs).1 band
      exact ⟨a,b,c,d,e⟩
    · have nn := (owned f).1
      exact ⟨(g.sRW f nn).2.2,
        numDisjoint_within_left_cg g.model_within_window (g.sDisjWin f nn).symm,
        (g.sDisjRo f nn).symm,(g.sDisjGs f nn).symm,
        fun wf => (g.sDisjW f (.descriptor wf) nn).symm⟩
  have gm := g.afterKept fr (fun w h => ⟨(facts w h).1,(facts w h).2.1⟩)
    (fun w h => ⟨(facts w h).1,(facts w h).2.2.1⟩)
    (fun w h => ⟨(facts w h).1,(facts w h).2.2.2.1⟩)
    (fun f w h => ⟨(facts w h).1,(facts w h).2.2.2.2 f⟩)
  rcases gm with ⟨a,b,c,d,e,f,g,h,i,j,k,n,o,p,q,r,s,t,u,x,y,z,A,B,C⟩
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,n,o,p,q,r,s,t,u,x,y,z,A,B,C⟩

end ProvableZdr.Llama2c.Parts.Forward
