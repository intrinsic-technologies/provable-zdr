import ProvableZdr.Mallocng.AllocSlot.ParentCycle
import ProvableZdr.Mallocng.AllocSlot.NestedMarkArea

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe)

/-- The actual parent-slot offset path uses the old offset byte or the
mmap counter, checks the permanent sentinel, and reaches the unshifted
header for every candidate including 255. -/
theorem parent_select {E H m p} (v : Regs) (fs : List (Frame KernelData)) (i : Nat)
    (inv : HeapInv E m H) (hp : p∈H.metas) (ix : i≤p.lastIdx)
    (size : word v 0=BitVec.ofNat 64 p.stride) (req : word v 6=BitVec.ofNat 64 (p.stride-4))
    (idx : (word v 1).setWidth 32=BitVec.ofNat 32 i) (greg : word v 7=p.addr)
    (pos : 4≤p.stride) :
    ∃ w, StepsLe image 96 (blk 111 Fn.alloc_slot.b111 v m fs) (blk 122 Fn.alloc_slot.b122 w m fs) ∧
      parentLive w=parentLive v ∧ word w 6=p.slotStart i ∧ word w 10=HeapState.slotEnd p i := by
  let b := p.slotStart i
  have f := MetaFacts.of_fields fun f hf => inv.2.1.fields f (HeapState.mem_fields_meta hp hf)
  have start : b.toNat=p.group.toNat+16+p.stride*i := inv.1.slotStartNat hp (Nat.le_succ_of_le ix)
  have p3 : (b-3).toNat=b.toNat-3 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 3≤b.toNat)
  have p2 : (b-2).toNat=b.toNat-2 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 2≤b.toNat)
  obtain ⟨root,_,prov,reg,l,h⟩ := inv.1.groupRoot p hp
  change root.group.toNat≤p.group.toNat at l
  change p.group.toNat+(16+p.stride*(p.lastIdx+1))≤root.group.toNat+root.maplen*4096 at h
  have read := (inv.2.1.rw _ reg rfl).1
  have le := Nat.mul_le_mul_left p.stride (Nat.le_succ_of_le ix)
  change p.stride*i≤p.stride*(p.lastIdx+1) at le
  have r3 : Readable m (b-3) 1 := read.sub (by dsimp only;omega) (by dsimp only;omega)
  have r2 : Readable m (b-2) 2 := read.sub (by dsimp only;omega) (by dsimp only;omega)
  have field : (⟨b-4,1,0⟩:Field)∈HeapState.groupFieldsOf p := by
    apply List.mem_append_right;exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩
  have chk := inv.2.1.fields _ (HeapState.mem_fields_group hp field)
  obtain ⟨u,s111,obs,base,delta,slack,stop⟩ := b111_parent v m fs i (by have := (inv.1.metaOk p hp).1;omega) pos
    size req idx (greg ▸ f.group.1) (greg ▸ f.group.2) r3
  have after (y : Regs) (d : Nat) (hd : d<256) (raw : (word y 0).setWidth 32=BitVec.ofNat 32 d)
      (d8 : word y 8=word u 8) (s9 : word y 9=word u 9) (keep : parentCycle y=parentCycle u) :
      ∃ w, StepsLe image 60 (blk 113 Fn.alloc_slot.b113 y m fs) (blk 122 Fn.alloc_slot.b122 w m fs) ∧
        parentLive w=parentLive v ∧ word w 6=b ∧ word w 10=HeapState.slotEnd p i := by
    have at_ : word y 6=b := (congrArg ParentCycle.ptr keep).trans base
    obtain ⟨w,run,eq⟩ := parent_cycle_run y m fs d hd raw (d8.trans delta) (s9.trans slack)
      (at_ ▸ chk.1) (at_ ▸ chk.2)
    have endAt := eq.trans keep
    exact ⟨w,run,(congrArg ParentCycle.live endAt).trans obs,(congrArg ParentCycle.ptr endAt).trans base,
      (congrArg ParentCycle.stop endAt).trans stop⟩
  by_cases z : memLoad m (b-3) 8=0
  · rw [ite_eq_left z] at s111
    have counter : Readable m (ctxAddr+12) 1 := inv.2.1.ctxRW.1.sub (by decide) (by decide)
    obtain ⟨y,s119,raw,d8,s9,keep⟩ := b119_parent u m fs counter
    obtain ⟨w,run,obs',ptr',end'⟩ := after y _ (memLoad m (ctxAddr+12) 8).isLt raw d8 s9 keep
    exact ⟨w,(((StepsLe.blockAt (n:=24) func_alloc_slot s111 (by decide)).trans
      (StepsLe.blockAt (n:=8) func_alloc_slot s119 (by decide))).trans run).mono (by decide),obs',ptr',end'⟩
  · rw [ite_eq_right z] at s111
    obtain ⟨y,s112,raw,d8,s9,keep⟩ := b112_parent u m fs (base ▸ r2)
    obtain ⟨w,run,obs',ptr',end'⟩ := after y _ (BitVec.isLt _) raw d8 s9 keep
    exact ⟨w,(((StepsLe.blockAt (n:=24) func_alloc_slot s111 (by decide)).trans
      (StepsLe.blockAt (n:=8) func_alloc_slot s112 (by decide))).trans run).mono (by decide),obs',ptr',end'⟩

end ProvableZdr.Mallocng.AllocSlot
