import ProvableZdr.Mallocng.AllocSlot.InitFrame
import ProvableZdr.Mallocng.AllocMeta.Slots

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (NumDisjoint Range)

/-- The mapped ancestor that supplies storage for a new group, including a
child group lying in an occupied slot of that ancestor. -/
def HasBacking (H : HeapState) (g : Meta) : Prop :=
  ∃ r∈H.regions, (∃ owner,r.kind=.group owner) ∧ Within g.extent r.range

theorem HasBacking.low {E H g} (back : HasBacking H g) (hl : HeapLayout E H) :
    g.group.toNat+(16+g.stride*(g.lastIdx+1))≤Memory.userLimit := by
  obtain ⟨r,hr,_,_,hi⟩ := back
  exact Nat.le_trans hi (hl.regionsLow r hr)

theorem HasBacking.apartMeta {E H g} (back : HasBacking H g) (hl : HeapLayout E H) (slot : AreaSlot H g.addr) :
    NumDisjoint g.extent (g.addr,40) := by
  obtain ⟨r,hr,⟨o,kind⟩,within⟩ := back
  obtain ⟨a,ha,area,part,_⟩ := hl.slot_region slot
  have diff : r≠a := by intro e; rw [e,area] at kind; contradiction
  exact NumDisjoint.within within part (hl.regions_disjoint hr ha diff)

theorem HasBacking.apartCtx {E H g} (back : HasBacking H g) (hl : HeapLayout E H) :
    NumDisjoint g.extent (ctxAddr,ctxSize) := by
  obtain ⟨r,hr,_,part⟩ := back
  exact NumDisjoint.within part ⟨Nat.le_refl _,Nat.le_refl _⟩ (hl.regionsCtx _ hr)

theorem HasBacking.readWrite {E H m g} (back : HasBacking H g) (mem : HeapMem E m H) :
    Readable m g.group g.extent.2 ∧ Writable E.code m g.group g.extent.2 := by
  obtain ⟨r,hr,⟨o,kind⟩,left,right⟩ := back
  obtain ⟨read,write⟩ := mem.rw _ hr (by rw [kind]; rfl)
  exact ⟨read.sub left right,write.sub left right⟩

theorem HasBacking.initArea {E H m g} (back : HasBacking H g) (hl : HeapLayout E H)
    (mem : HeapMem E m H) (slot : AreaSlot H g.addr) (code : E.code=image.code) : InitArea m g := by
  obtain ⟨r,hr,kind,part,_⟩ := hl.slot_region slot
  obtain ⟨ar,aw⟩ := mem.rw _ hr (by rw [kind]; rfl)
  obtain ⟨gr,gw⟩ := back.readWrite mem
  have header : Within (g.group,9) g.extent := ⟨Nat.le_refl _,by dsimp [Meta.extent]; omega⟩
  refine ⟨ar.sub part.1 part.2,code ▸ aw.sub part.1 part.2,gr.sub header.1 header.2,code ▸ gw.sub header.1 header.2,?_⟩
  exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ header (back.apartMeta hl slot).symm

/-- The sentinel before slot start is within the group's extent, including
the sentinel at the start of the slot after the last one. -/
theorem sentinelNat {g : Meta} (hi : g.group.toNat+g.extent.2≤Memory.userLimit) {i : Nat} (idx : i≤g.lastIdx+1) :
    (g.slotStart i-4).toNat=g.group.toNat+12+g.stride*i := by
  have bound := Nat.mul_le_mul_left g.stride idx
  change g.group.toNat+(16+g.stride*(g.lastIdx+1))≤Memory.userLimit at hi
  have base : g.storage.toNat=g.group.toNat+16 := toNat_add_small (c:=16) (by unfold Memory.userLimit at hi; omega)
  have st : (g.slotStart i).toNat=g.group.toNat+16+g.stride*i := by
    rw [Meta.slotStart,toNat_add_small (by rw [base]; unfold Memory.userLimit at hi; omega),base]
  rw [show (g.slotStart i-4).toNat=(g.slotStart i).toNat-4 from ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 4≤(g.slotStart i).toNat)]
  omega

theorem HasBacking.withinField {E H g f} (back : HasBacking H g) (hl : HeapLayout E H)
    (hf : f∈HeapState.groupFieldsOf g) : Within f.range g.extent := by
  have hi := back.low hl
  simp only [HeapState.groupFieldsOf,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,List.mem_range] at hf
  rcases hf with (rfl|rfl)|⟨i,idx,rfl⟩
  · exact ⟨Nat.le_refl _,by dsimp only [Field.range,Meta.extent]; omega⟩
  · have n : (g.group+8).toNat=g.group.toNat+8 := toNat_add_small (c:=8) (by unfold Memory.userLimit at hi; omega)
    constructor <;> dsimp only [Field.range,Meta.extent] <;> omega
  · have le : i≤g.lastIdx+1 := by omega
    have st := sentinelNat hi le
    have bound := Nat.mul_le_mul_left g.stride le
    constructor <;> dsimp only [Field.range,Meta.extent] <;> omega

theorem HasBacking.groupZone {E H g} (back : HasBacking H g) (hl : HeapLayout E H) :
    ∀ f∈HeapState.groupFieldsOf g, ∃ r∈H.regions, (∃ o,r.kind=.group o) ∧ Within f.range r.range := by
  intro f hf
  have field := back.withinField hl hf
  obtain ⟨r,hr,kind,part⟩ := back
  exact ⟨r,hr,kind,field.trans part⟩

end ProvableZdr.Mallocng.AllocSlot
