import ProvableZdr.Llama2c.Parts.Forward.LayerNorm.Geometry

namespace ProvableZdr.Llama2c.Parts.Forward.VisitGeometry

open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Musl.Stdio Llama2c.Calls
open Compute Compute.Forward Llama2c.ChatLoop Llama2c.ChatLoop.HqFault
open Parts.Forward (PositionVisit)
open LayerNorm

theorem geometryAt {l : Launch} (v : PositionVisit l) {m}
    (g : ChatZoneGeom m (top v) v.buffers.file (weightPtr v) (statePtr v)) :
    v.geometryAt m := by
  rcases g with ⟨a,b,c,d,e,f,g,h,i,j,k,n,o,p,q,r,s,t,u,x,y,z,A,B,C⟩
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,n,o,p,q,r,s,t,u,x,y,z,A,B,C⟩

theorem afterLayerWrites {m n top file wptr sptr W}
    (g : ChatZoneGeom m top file wptr sptr) (q : sptr .xq ≠ 0) (sc : sptr .xs ≠ 0)
    (kept : KeptBytes m n W) (writes : ∀ w ∈ W, LayerWrite top sptr w) :
    ChatZoneGeom n top file wptr sptr :=
  g.afterKept kept (outside_model_of_layer g q sc writes) (outside_rodata_of_layer g q sc writes)
    (outside_gs_of_layer g q sc writes) (fun f => outside_weightDesc_of_layer g q sc f writes)

theorem entryWrites {m top file wptr sptr}
    (g : ChatZoneGeom m top file wptr sptr) {c : Call} {pos : Nat}
    (hSp : Entry.sp c = ChatZoneGeom.sp top) (hX : Entry.x c = sptr .x) :
    ∀ w ∈ Entry.writes c pos, LayerWrite top sptr w := by
  intro w hw
  have hSlot {s : Forward.Slot} (hFit : s.off + s.bits / 8 ≤ 368) :
      LayerWrite top sptr (Forward.Slot.range (ChatZoneGeom.sp top) s) :=
    Or.inl (stackBand_of_add g (off := s.off) (n := s.bits / 8) (by omega) hFit)
  simp only [Entry.writes, Entry.entrySaves, Entry.localSaves, Entry.copyWrites,
    Entry.entrySlots, Entry.pushes, Entry.dimSlots, Entry.dimsBeforeHidden,
    Entry.embedSlots, hSp, hX,
    List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with (((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | (rfl | rfl)) | ⟨s, hs, rfl⟩)
  · rcases hs with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> exact hSlot (by dsimp only <;> decide)
  · rcases hs with ((rfl | rfl | rfl | rfl | rfl) | rfl) | (rfl | rfl) <;> exact hSlot (by dsimp only <;> decide)
  · exact Or.inl (stackBand_of_sub g (d := 8) (n := 8) (by decide) (by decide))
  · exact Or.inr (isHeap_of_field .x (by decide))
  · have fit := (Entry.initRoom s hs).ending
    exact hSlot (by omega)

end ProvableZdr.Llama2c.Parts.Forward.VisitGeometry
