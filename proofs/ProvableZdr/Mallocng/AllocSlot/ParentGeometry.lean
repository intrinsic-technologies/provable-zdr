import ProvableZdr.Mallocng.AllocSlot.UserSlot
import ProvableZdr.Mallocng.AllocSlot.GroupSize

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86Proofs LinuxUser LinuxUserProofs

/-- Block 103 uses the full parent-class payload when framing the backing
slot. The earlier recursive request may be smaller. -/
def parentSlot (p : Meta) (i : Nat) : Slot :=
  userSlot p i (sizeClass p.sc*i) (16*sizeClass p.sc-4)

theorem recursiveParent_class {sc use : Nat} (valid : sc<48)
    (small : 16*(sizeClass sc*groupCount sc use)+16≤2048) :
    let parent := parentClass (sizeClass sc*groupCount sc use)
    (parent=15 ∨ parent=19 ∨ parent=23) ∧ sc<parent ∧
      16*(sizeClass sc*groupCount sc use)+16≤16*sizeClass parent := by
  intro parent
  obtain ⟨choice,larger,fit,_⟩ := (groupCount_facts sc use valid).2.2.2 small
  change sizeClass sc*groupCount sc use+1≤sizeClass parent at fit
  exact ⟨choice,larger,by omega⟩

/-- A parent of one of the three recursive classes has at most 4,064 units
over all slots. With the nominal stride its full payload leaves zero slack,
so the group pointer is the unshifted slot start and the reserve is zero. -/
theorem parentSlot_geometry {E H p} (wf : HeapWF E H) (hp : p∈H.metas) {i : Nat} (ix : i≤p.lastIdx)
    (choice : p.sc=15 ∨ p.sc=19 ∨ p.sc=23) (stride : p.stride=16*sizeClass p.sc)
    (avail : p.avail.getLsbD i=false) (freed : p.freed.getLsbD i=false) :
    let s := parentSlot p i
    SlotGeom p s ∧ s.ptr=p.slotStart i ∧ (HeapState.slotEnd p i).toNat=s.ptr.toNat+(16*sizeClass p.sc-4) ∧
      HeapState.reservedOf p s (16*sizeClass p.sc-4)=0 ∧ s.hdr=BitVec.ofNat 8 i := by
  intro s
  have cls : p.sc<48 := by omega
  have uc : 1≤sizeClass p.sc ∧ sizeClass p.sc≤127 := by
    rcases choice with c|c|c <;> rw [c] <;> decide
  have last := (wf.metaOk p hp).1
  have cap : sizeClass p.sc*(p.lastIdx+1)≤65536 := by
    have u := Nat.mul_le_mul uc.2 (by omega : p.lastIdx+1≤32)
    omega
  have geom : SlotGeom p s := by
    simpa [s,parentSlot] using class_user_slot wf hp (shift:=0) (n:=16*sizeClass p.sc-4) cls ix avail freed stride cap (by omega)
  have at_ : s.ptr=p.slotStart i := by
    change p.storage+BitVec.ofNat 64 (16*(sizeClass p.sc*i))=p.storage+BitVec.ofNat 64 (p.stride*i)
    rw [stride,Nat.mul_assoc]
  have start := wf.slotStartNat hp (Nat.le_trans ix (Nat.le_succ _))
  have stop := geom.endNat wf hp
  change (HeapState.slotEnd p i).toNat=p.group.toNat+16+p.stride*(i+1)-4 at stop
  have en : (HeapState.slotEnd p i).toNat=s.ptr.toNat+(16*sizeClass p.sc-4) := by
    rw [at_,start,stop,Nat.mul_succ,stride];omega
  have res : HeapState.reservedOf p s (16*sizeClass p.sc-4)=0 := by
    change (HeapState.slotEnd p i).toNat-s.ptr.toNat-(16*sizeClass p.sc-4)=0
    rw [en];omega
  refine ⟨geom,at_,en,res,?_⟩
  change BitVec.ofNat 8 (i+32*min (HeapState.reservedOf p s (16*sizeClass p.sc-4)) 5)=_
  simp [res]

end ProvableZdr.Mallocng.AllocSlot
