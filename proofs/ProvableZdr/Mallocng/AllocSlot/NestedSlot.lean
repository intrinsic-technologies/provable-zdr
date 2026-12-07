import ProvableZdr.Mallocng.SlotInstall

namespace ProvableZdr.Mallocng
open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (NumDisjoint Range)

def Slot.asGroup (s : Slot) (child : BitVec 64) : Slot :=
  {s with hdr:=s.hdr &&& 31 ||| 192,occ:=.group child}

/-- The two mask bits, slot index, offset and extent survive the nested tag
store. The byte's high three bits become six, as mallocng requires. -/
theorem SlotGeom.asGroup {p s} (geom : SlotGeom p s) (child : BitVec 64) : SlotGeom p (s.asGroup child) := by
  have bits : ∀ b : BitVec 8, (b &&& 31 ||| 192).toNat % 32=b.toNat % 32 ∧ (b &&& 31 ||| 192).toNat / 32=6 := by decide
  have tag := bits s.hdr
  refine ⟨geom.idxLe,geom.availClear,geom.freedClear,tag.1.trans geom.hdrIdx,geom.ptrEq,geom.offsetLt,
    geom.inSlot,geom.classRange,geom.inMap,?_,?_,fun _ _ => tag.2⟩
  all_goals intro _ h; cases h

theorem HeapState.addSlot_noUser {H : HeapState} {s : Slot} {child} (nested : s.occ=.group child) :
    (H.addSlot s).allocs=H.allocs := by simp [addSlot,allocs,nested]

/-- Install a vacant parent slot as the backing for a fresh child. The
allocation list is unchanged and the upper three header bits have been checked. -/
theorem HeapWF.addGroupSlot {E H p s child} (wf : HeapWF E H) (hp : p∈H.metas) (owner : p.addr=s.owner)
    (geom : SlotGeom p s) (nested : s.occ=.group child)
    (vacant : ∀ t∈H.slots,p.addr=t.owner → s.idx≠t.idx) : HeapWF E (H.addSlot s) := by
  obtain ⟨root,_,prov,r,incl⟩ := wf.groupRoot p hp
  have casesF {f : Field} (hf : f∈(H.addSlot s).fields) : f∈H.fields ∨ SlotInterior p s.idx f.range := by
    rcases HeapState.addSlot_fieldCases wf hp owner hf with prev|hdr|tail
    · exact .inl prev
    · exact (geom.headerFieldSite wf hp hdr).1
    · simp [HeapState.tailFieldsOf,nested] at tail
  refine {wf with empty:=?_,groupOk:=?_,slotOk:=?_,slotKeys:=?_,allocsApart:=?_,allocsGroup:=?_,groupZone:=?_,headerExcl:=?_}
  · intro zero
    have nil := (wf.empty zero).2.1; rw [nil] at hp; contradiction
  · intro g hg
    obtain ⟨al,mapped,nest⟩ := wf.groupOk g hg
    refine ⟨al,mapped,fun page => ?_⟩
    obtain ⟨t,ht,rest⟩ := nest page
    exact ⟨t,List.mem_cons_of_mem _ ht,rest⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨p,hp,owner,geom⟩
    · exact wf.slotOk _ ht
  · refine List.nodup_cons.mpr ⟨?_,wf.slotKeys⟩
    intro mem; obtain ⟨t,ht,eq⟩ := List.mem_map.mp mem
    exact vacant _ ht (owner.trans (congrArg Prod.fst eq).symm) (congrArg Prod.snd eq).symm
  · intro a ha f hf
    rw [HeapState.addSlot_noUser nested] at ha
    rcases casesF hf with old|site
    · exact wf.allocsApart _ ha _ old
    · exact wf.vacantRangeAllocs hp geom.idxLe site vacant _ ha
  · intro a ha
    exact wf.allocsGroup a (HeapState.addSlot_noUser nested ▸ ha)
  · intro f hf
    rcases HeapState.addSlot_zoneCases wf hp owner hf with old|hdr|tail
    · exact wf.groupZone f old
    · exact ⟨_,r,⟨root.addr,rfl⟩,(geom.headerWithin wf hp hdr).trans incl⟩
    · simp [HeapState.tailFieldsOf,nested] at tail
  · intro g hg f hf
    rcases casesF hf with old|site
    · exact wf.headerExcl g hg f old
    · right
      have back := HeapState.mem_fields_group (H:=H) hg (f:=⟨g.group,8,g.addr⟩) (by simp [HeapState.groupFieldsOf])
      exact wf.vacantRangeApart hp geom.idxLe site vacant _ back |>.symm

end ProvableZdr.Mallocng
