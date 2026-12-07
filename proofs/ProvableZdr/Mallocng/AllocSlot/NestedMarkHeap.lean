import ProvableZdr.Mallocng.AllocSlot.NestedMarkArea

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective KeptBytes NumDisjoint Range)

/-- The tag byte is always in the writable slot interior, including when the
pointer is the unshifted slot start. -/
theorem nestedTag_interior {E H p s} (wf : HeapWF E H) (hp : p∈H.metas) (geom : SlotGeom p s) :
    SlotInterior p s.idx (s.ptr-3,1) := by
  have pos := geom.ptrNat wf hp
  obtain ⟨first,last⟩ := geom.inSlot
  have addr : (s.ptr-3).toNat=s.ptr.toNat-3 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 3≤s.ptr.toNat)
  constructor <;> dsimp only <;> omega

/-- Executing the three retagging stores installs the parent-slot witness
in the invariant and leaves the issued meta's 52 page bits clear. -/
theorem nestedMark_heap {E H m p s addr} (inv : HeapInv E m H) (hp : p∈H.metas) (owner : p.addr=s.owner)
    (geom : SlotGeom p s) (vacant : ∀ t∈H.slots,p.addr=t.owner → s.idx≠t.idx)
    (inj : AllInjective m) (code : E.code=image.code) (issued : H.Issued addr)
    (fresh : addr∉H.metaAddrs++H.freeAddrs) (check : memLoad m (s.ptr-4) 8=0)
    (offset : memLoad m (s.ptr-2) 16=BitVec.ofNat 16 s.offset) :
    let z := nestedMark m addr s.ptr s.hdr
    HeapInv E z (H.addSlot (s.asGroup addr)) ∧ memLoad z (addr+32) 64=mappedWord 0 (memLoad m (addr+32) 64) := by
  intro z
  have a := nestedMark_area inv hp geom code issued
  obtain ⟨headers,raw⟩ := nestedMark_inputs a inj check offset
  have keep := nestedMark_kept m addr s.ptr s.hdr
  have site := nestedTag_interior inv.1 hp geom
  have metaSite := struct_sub a.metaR.1 (o:=32) (n:=8) (by decide)
  have old : HeapMem E z H := by
    apply inv.2.1.frame inj keep
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact ⟨a.tag.2.1.1,inv.1.vacantRangeApart hp geom.idxLe site vacant⟩
    · exact ⟨a.raw.1.1,fun f hf => NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ metaSite
        (inv.1.layout.unused_apart issued fresh hf)⟩
    · exact ⟨a.tag.2.1.1,inv.1.vacantRangeApart hp geom.idxLe site vacant⟩
  refine ⟨⟨inv.1.addGroupSlot hp owner (geom.asGroup addr) rfl vacant,⟨?_,old.rw,old.ctxRW⟩,
    (inv.2.2.of_kept keep).congr rfl rfl rfl rfl⟩,raw⟩
  intro f hf
  rcases HeapState.addSlot_fieldCases inv.1 hp (s:=s.asGroup addr) owner hf with prev|hdr|tail
  · exact old.fields f prev
  · exact headers f hdr
  · simp [HeapState.tailFieldsOf,Slot.asGroup] at tail

/-- Every retagging write is inside the metadata or parent-group region. -/
theorem nestedMark_scope {E H p s addr} (wf : HeapWF E H) (hp : p∈H.metas) (geom : SlotGeom p s)
    (issued : H.Issued addr) {w : Range} (hw : w∈[(s.ptr-3,1),(addr+32,8),(s.ptr-3,1)]) :
    ∃ r∈H.regions,Within w r.range := by
  obtain ⟨a,ha,k,hk,e,_⟩ := issued
  obtain ⟨r,hr,_,part,_⟩ := wf.layout.slot_region (show AreaSlot H addr from ⟨a,ha,k,hk,e⟩)
  obtain ⟨root,_,prov,reg,within⟩ := wf.groupRoot p hp
  have tag := geom.headerWithin wf hp (f:=⟨s.ptr-3,1,s.hdr.setWidth 64⟩) (by simp [HeapState.slotFieldsOf])
  have hdr : Within (s.ptr-3,1) (root.group,root.maplen*4096) := tag.trans within
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact ⟨_,reg,hdr⟩
  · exact ⟨r,hr,(struct_sub (Nat.le_trans part.2 (wf.regionsLow r hr)) (o:=32) (n:=8) (by decide)).trans part⟩
  · exact ⟨_,reg,hdr⟩

end ProvableZdr.Mallocng.AllocSlot
