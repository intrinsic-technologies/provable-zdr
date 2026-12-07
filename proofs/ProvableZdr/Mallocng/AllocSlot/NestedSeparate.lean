import ProvableZdr.Mallocng.AllocSlot.NestedSlot
import ProvableZdr.Mallocng.AllocSlot.GroupOrigin

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (NumDisjoint Range)

private theorem alignedEnd_apart {g : Meta} {a : Range} (addr : a.1.toNat % 16=0)
    (endAlign : (g.group.toNat+g.extent.2) % 16=0)
    (before : NumDisjoint a (g.group,g.extent.2-4)) : NumDisjoint a g.extent := by
  rcases before with l|r
  · exact .inl l
  · right
    change g.group.toNat+(g.extent.2-4)≤a.1.toNat at r
    change g.group.toNat+g.extent.2≤a.1.toNat
    omega

/-- The last four bytes of a nested group's extent may coincide with the
parent's boundary. All live pointers and group bases are 16-byte aligned,
so disjointness of the payload already excludes them from the full extent. -/
theorem GroupApart.nestedSlot {E H p s g} (wf : HeapWF E H) (hp : p∈H.metas) (owner : p.addr=s.owner)
    (geom : SlotGeom p s) (nested : s.occ=.group g.addr) (ptr : s.ptr=g.group) (pages : g.maplen=0)
    (fits : 16*s.offset+g.extent.2≤p.stride*(s.idx+1))
    (vacant : ∀ t∈H.slots,p.addr=t.owner → s.idx≠t.idx) : GroupApart (H.addSlot s) g := by
  have pos := geom.ptrNat wf hp
  rw [ptr] at pos
  obtain ⟨beginAt,endAt⟩ := geom.inSlot
  have len : 16≤g.extent.2 := by dsimp [Meta.extent];omega
  have al := ptr_aligned (wf.groupOk p hp).1 geom
  rw [ptr] at al
  have units : g.stride=16*sizeClass g.sc := by rw [Meta.stride,ite_eq_right (fun h => h.2 pages)]
  have endAlign : (g.group.toNat+g.extent.2) % 16=0 := by
    change (g.group.toNat+(16+g.stride*(g.lastIdx+1))) % 16=0
    rw [units,Nat.mul_assoc]
    omega
  have payload : SlotInterior p s.idx (g.group,g.extent.2-4) := by
    constructor <;> dsimp only <;> omega
  have header : SlotInterior p s.idx (g.group,9) := by
    constructor <;> dsimp only <;> omega
  constructor
  · intro f hf
    rcases HeapState.addSlot_fieldCases wf hp owner hf with old|newHeader|tail
    · exact wf.vacantRangeApart hp geom.idxLe header vacant _ old
    · exact .inl (ptr ▸ (geom.headerFieldSite wf hp newHeader).2)
    · simp [HeapState.tailFieldsOf,nested] at tail
  · intro a ha
    rw [HeapState.addSlot_noUser nested] at ha
    apply alignedEnd_apart (g:=g) _ endAlign (wf.vacantRangeAllocs hp geom.idxLe payload vacant _ ha)
    obtain ⟨u,hu,user⟩ := List.mem_filterMap.mp ha
    cases occ : u.occ with
    | group => simp [occ] at user
    | user n =>
      simp only [occ,Option.some.injEq] at user; subst a
      obtain ⟨q,hq,_,shape⟩ := wf.slotOk u hu
      exact ptr_aligned (wf.groupOk q hq).1 shape
  · intro q hq
    have field := HeapState.mem_fields_group (H:=H) hq (f:=⟨q.group,8,q.addr⟩) (by simp [HeapState.groupFieldsOf])
    exact alignedEnd_apart (wf.groupOk q hq).1 endAlign (wf.vacantRangeApart hp geom.idxLe payload vacant _ field)

/-- Construct the immediate parent witness expected by the common initializer. -/
theorem GroupOrigin.ofParentSlot {H : HeapState} {p g : Meta} {s : Slot}
    (hp : p∈H.metas) (owner : p.addr=s.owner) (nested : s.occ=.group g.addr) (ptr : s.ptr=g.group)
    (pages : g.maplen=0) (larger : g.sc<p.sc) (fits : 16*s.offset+g.extent.2≤p.stride*(s.idx+1)) :
    GroupOrigin (H.addSlot s) g := .nested pages s List.mem_cons_self nested ptr p hp owner larger (by simpa only [Meta.extent,Nat.add_assoc] using fits)

end ProvableZdr.Mallocng.AllocSlot
