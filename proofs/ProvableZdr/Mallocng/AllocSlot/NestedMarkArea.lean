import ProvableZdr.Mallocng.AllocSlot.NestedSlot
import ProvableZdr.Mallocng.AllocSlot.NestedMark
import ProvableZdr.Mallocng.AllocSlot.MappedPrepare

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (KeptBytes AllInjective NumDisjoint Range)

/-- The three in-band fields of the parent slot and the unpublished meta
occupy distinct allocator mappings. -/
structure NestedMarkArea (m : KernelData) (s : Slot) (addr : BitVec 64) : Prop where
  fields : ∀ f∈HeapState.slotFieldsOf s, Readable m f.addr f.width ∧ Writable image.code m f.addr f.width ∧
    NumDisjoint f.range (addr,40)
  metaR : Readable m addr 40
  metaW : Writable image.code m addr 40

theorem nestedMark_area {E H m p s addr} (inv : HeapInv E m H) (hp : p∈H.metas) (geom : SlotGeom p s)
    (code : E.code=image.code) (issued : H.Issued addr) : NestedMarkArea m s addr := by
  obtain ⟨a,ha,k,hk,eq,_⟩ := issued
  obtain ⟨r,hr,kind,part,_⟩ := inv.1.layout.slot_region (show AreaSlot H addr from ⟨a,ha,k,hk,eq⟩)
  obtain ⟨read,write⟩ := inv.2.1.rw r hr (by rw [kind]; rfl)
  obtain ⟨root,_,prov,reg,incl⟩ := inv.1.groupRoot p hp
  obtain ⟨gr,gw⟩ := inv.2.1.rw _ reg rfl
  have diff : (⟨root.group,root.maplen*4096,prov,.group root.addr⟩:Region)≠r := by
    intro e; rw [←e] at kind; contradiction
  have apart := inv.1.layout.regions_disjoint reg hr diff
  refine ⟨fun f hf => ?_,read.sub part.1 part.2,code ▸ write.sub part.1 part.2⟩
  have site := (geom.headerWithin inv.1 hp hf).trans incl
  exact ⟨gr.sub site.1 site.2, code ▸ gw.sub site.1 site.2, NumDisjoint.within site part apart⟩

theorem NestedMarkArea.tag {m s addr} (a : NestedMarkArea m s addr) :
    Readable m (s.ptr-3) 1 ∧ Writable image.code m (s.ptr-3) 1 ∧
      NumDisjoint (s.ptr-3,1) (addr+32,8) := by
  obtain ⟨r,w,apart⟩ := a.fields ⟨s.ptr-3,1,s.hdr.setWidth 64⟩ (by simp [HeapState.slotFieldsOf])
  exact ⟨r,w,NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩
    (struct_sub a.metaR.1 (o:=32) (n:=8) (by decide)) apart⟩

theorem NestedMarkArea.raw {m s addr} (a : NestedMarkArea m s addr) :
    Readable m (addr+32) 8 ∧ Writable image.code m (addr+32) 8 := by
  have win := struct_sub a.metaR.1 (o:=32) (n:=8) (by decide)
  exact ⟨a.metaR.sub win.1 win.2,a.metaW.sub win.1 win.2⟩

theorem nestedMark_inputs {m s addr} (area : NestedMarkArea m s addr) (inj : AllInjective m)
    (check : memLoad m (s.ptr-4) 8=0) (offset : memLoad m (s.ptr-2) 16=BitVec.ofNat 16 s.offset) :
    let z := nestedMark m addr s.ptr s.hdr
    (∀ f∈HeapState.slotFieldsOf (s.asGroup addr),f.Holds z) ∧
    memLoad z (addr+32) 64=mappedWord 0 (memLoad m (addr+32) 64) := by
  intro z
  let k := nestedMark_kept m addr s.ptr s.hdr
  let a := memStore m (s.ptr-3) s.hdr
  let b := memStore a (addr+32) (mappedWord 0 (memLoad m (addr+32) 64))
  let first := KeptBytes.store m (s.ptr-3) s.hdr
  let middle := KeptBytes.store a (addr+32) (mappedWord 0 (memLoad m (addr+32) 64))
  let last := KeptBytes.store b (s.ptr-3) ((s.asGroup addr).hdr)
  obtain ⟨_,tagW,apart⟩ := area.tag
  obtain ⟨_,rawW⟩ := area.raw
  have k2 := first.trans middle
  have raw := memLoad_memStore_kernel image.code a (addr+32) (by decide) (by decide) (mappedWord 0 (memLoad m (addr+32) 64)) (first.writable rawW)
  have tag := memLoad_memStore_kernel image.code b (s.ptr-3) (by decide) (by decide) ((s.asGroup addr).hdr) (k2.writable tagW)
  have q {x : BitVec 64} {n : Nat} (low : x.toNat+n/8≤Memory.userLimit) (off : NumDisjoint (x,n/8) (s.ptr-3,1))
      (metaApart : NumDisjoint (x,n/8) (addr,40)) : memLoad z x n=memLoad m x n := by
    apply k.load_disj inj low
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact ⟨tagW.1,off⟩
    · exact ⟨rawW.1,NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩
        (struct_sub area.metaR.1 (o:=32) (n:=8) (by decide)) metaApart⟩
    · exact ⟨tagW.1,off⟩
  obtain ⟨r4,_,d4⟩ := area.fields ⟨s.ptr-4,1,0⟩ (by simp [HeapState.slotFieldsOf])
  obtain ⟨r2,_,d2⟩ := area.fields ⟨s.ptr-2,2,BitVec.ofNat 64 s.offset⟩ (by simp [HeapState.slotFieldsOf])
  have le : 4≤s.ptr.toNat := by
    have h : (s.ptr-4).toNat+1≤Memory.userLimit := r4.1
    unfold Memory.userLimit at h
    bv_omega
  have n4 : (s.ptr-4).toNat=s.ptr.toNat-4 := ProvableZdr.Llama2c.rsp_sub_toNat le
  have n3 : (s.ptr-3).toNat=s.ptr.toNat-3 := ProvableZdr.Llama2c.rsp_sub_toNat (a:=s.ptr) (by omega : 3≤s.ptr.toNat)
  have n2 : (s.ptr-2).toNat=s.ptr.toNat-2 := ProvableZdr.Llama2c.rsp_sub_toNat (a:=s.ptr) (by omega : 2≤s.ptr.toNat)
  constructor
  · intro f hf
    simp only [HeapState.slotFieldsOf,Slot.asGroup,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · exact ⟨k.readable r4,(q (n:=8) r4.1 (.inl (by dsimp only; omega)) d4).trans check⟩
    · exact ⟨k.readable area.tag.1,by simpa [z,nestedMark,b,a,Slot.asGroup] using tag⟩
    · exact ⟨k.readable r2,by simpa [BitVec.setWidth_ofNat_of_le (by decide : 16≤64)] using
        (q (n:=16) r2.1 (.inr (by dsimp only; omega)) d2).trans offset⟩
  · refine (last.load_disj (inj.of_space k2.space) rawW.1 ?_).trans raw
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact ⟨tagW.1,apart.symm⟩

end ProvableZdr.Mallocng.AllocSlot
