import ProvableZdr.Llama2c.Musl.Stdio.FdopenHeap
import ProvableZdr.Llama2c.Musl.Stdio.HeapMemory
import ProvableZdr.Mallocng.Model

namespace ProvableZdr.Llama2c.Musl.Stdio.FileHeap
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng

private abbrev capacityOf (g : Meta) := 16+g.stride*(g.lastIdx+1)

private theorem inGroup {E H} (wf : HeapWF E H) (g : Meta) (hg : g∈H.metas) :
    ∃ r∈H.regions, r.kind.isRW=true ∧ r.base.toNat≤g.group.toNat ∧ g.group.toNat+capacityOf g≤r.base.toNat+r.len := by
  obtain ⟨_,mapped,nested⟩ := wf.groupOk g hg
  by_cases big : g.maplen≠0
  · obtain ⟨⟨prov,region⟩,_,total⟩ := mapped big
    exact ⟨⟨g.group,g.maplen*4096,prov,.group g.addr⟩,region,rfl,Nat.le_refl _,Nat.add_le_add_left total _⟩
  · obtain ⟨s,hs,_,ptr,parent,hp,owner,larger,fit⟩ := nested (by omega)
    obtain ⟨other,ho,same,geo⟩ := wf.slotOk s hs
    have eq := wf.layout.meta_unique hp ho (same.trans owner.symm); subst other
    obtain ⟨r,hr,rw_,bottom,top⟩ := inGroup wf parent hp
    have maxSlot := Nat.mul_le_mul_left parent.stride (Nat.succ_le_succ geo.idxLe)
    change parent.stride*(s.idx+1)≤parent.stride*(parent.lastIdx+1) at maxSlot
    have low := wf.regionsLow r hr
    have offset : g.group=parent.group+BitVec.ofNat 64 (16+16*s.offset) := by
      rw [←ptr,geo.ptrEq,Meta.storage,BitVec.ofNat_add,BitVec.add_assoc]; rfl
    have addr : g.group.toNat=parent.group.toNat+(16+16*s.offset) := by
      rw [offset]; apply toNat_add_ofNat (n:=capacityOf parent)
      · omega
      · unfold capacityOf at *; omega
    refine ⟨r,hr,rw_,by omega,?_⟩
    unfold capacityOf at *; omega
termination_by 64-g.sc
decreasing_by
  have kind := (wf.metaOk parent hp).2.1
  rcases kind with h|h <;> omega

/-- Every live malloc result, including a slot in a nested group, still
lies wholly in one of the allocator's writable mappings. -/
theorem allocationRegion {E m H p n} (inv : HeapInv E m H) (own : owns H m p n) :
    ∃ r∈H.regions, r.kind.isRW=true ∧ r.base.toNat≤p.toNat ∧ p.toNat+n≤r.base.toNat+r.len := by
  obtain ⟨s,hs,member⟩ := List.mem_filterMap.mp own
  cases occ : s.occ with
  | group addr => rw [occ] at member; contradiction
  | user sz =>
    rw [occ] at member; cases member
    obtain ⟨g,hg,_,geo⟩ := inv.1.slotOk s hs
    obtain ⟨r,hr,rw_,bottom,top⟩ := inGroup inv.1 g hg
    have maxSlot := Nat.mul_le_mul_left g.stride (Nat.succ_le_succ geo.idxLe)
    change g.stride*(s.idx+1)≤g.stride*(g.lastIdx+1) at maxSlot
    have extent := (geo.user _ occ).1
    have low := inv.1.regionsLow r hr
    have ptr : s.ptr=g.group+BitVec.ofNat 64 (16+16*s.offset) := by
      rw [geo.ptrEq,Meta.storage,BitVec.ofNat_add,BitVec.add_assoc]; rfl
    have addr : s.ptr.toNat=g.group.toNat+(16+16*s.offset) := by
      rw [ptr]; apply toNat_add_ofNat (n:=capacityOf g)
      · omega
      · unfold capacityOf; omega
    exact ⟨r,hr,rw_,by omega,by unfold capacityOf at top; omega⟩

theorem allocationAccess {E m H p n} (inv : HeapInv E m H) (own : owns H m p n) :
    Readable m p n ∧ Writable E.code m p n := by
  obtain ⟨r,hr,kind,lo,hi⟩ := allocationRegion inv own
  obtain ⟨rd,wr⟩ := inv.2.1.rw r hr kind
  exact ⟨rd.sub lo hi,wr.sub lo hi⟩

end ProvableZdr.Llama2c.Musl.Stdio.FileHeap
