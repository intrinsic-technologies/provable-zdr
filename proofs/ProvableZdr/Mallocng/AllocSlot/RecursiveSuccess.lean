import ProvableZdr.Mallocng.AllocSlot.ParentCapacityReturn
import ProvableZdr.Mallocng.AllocSlot.ParentResume

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective NumDisjoint Regs word ExecWithin StepsLe Call savedControls)

/-- A nonnegative recursive return restores both spills and constructs the child group. -/
theorem recursive_success_return {E H m p} (c : Call) (v : Regs) (addr : BitVec 64) (i sc count : Nat)
    (inv : HeapInv E m H) (inj : AllInjective m) (code : E.code=image.code)
    (hp : p∈H.metas) (ix : i≤p.lastIdx) (choices : p.sc=15 ∨ p.sc=19 ∨ p.sc=23)
    (ordinary : ¬(p.lastIdx=0 ∧ p.maplen≠0)) (avail : p.avail.getLsbD i=false) (freed : p.freed.getLsbD i=false)
    (larger : sc<p.sc) (cls : sc<48) (pos : 0<count) (cnt : count≤32) (fits : 16+16*sizeClass sc*count≤p.stride)
    (vacant : ∀ t∈H.slots,p.addr=t.owner → i≠t.idx) (issued : H.Issued addr)
    (fresh : addr∉H.metaAddrs++H.freeAddrs) (empty : H.rings sc=[])
    (active : H.active p.sc=p.addr) (idx : (word v 0).setWidth 32=BitVec.ofNat 32 i)
    (parentClassWord : memLoad m (word v 4+16) 32=BitVec.ofNat 32 p.sc)
    (countR : Readable m (word v 4+24) 8) (countWord : memLoad m (word v 4+24) 64=BitVec.ofNat 64 count)
    (r3 : word v 3=BitVec.ofNat 64 count)
    (r5 : word v 5=addr) (r12 : word v 12=BitVec.ofNat 64 sc)
    (r13 : word v 13=BitVec.ofNat 64 (16*sizeClass sc)) (r14 : word v 14=BitVec.ofNat 64 sc)
    (r15 : word v 15=ctxAddr)
    (reqR : Readable m (word v 4+16) 4) (reqW : Writable image.code m (word v 4+16) 4)
    (zero : memLoad m addr 128=0) (spill : memLoad m (word v 4) 128=pairOf addr) (rd : Readable m (word v 4) 16)
    (al : (word v 4).toNat % 16=0) (low : (word v 4).toNat+32≤Memory.userLimit)
    (stackCtx : NumDisjoint (ctxAddr,ctxSize) (word v 4,32))
    (stackRegions : ∀ r∈H.regions,NumDisjoint r.range (word v 4,32))
    (statics : ∀ f∈rodataFields++globalFields,NumDisjoint f.range (word v 4,32))
    (stk : SlotStack c H) (saved : SavedWords c m) (sp : word v 4=c.rsp-88) (ret : c.Returnable)
    (ctrl : savedControls v=savedControls c.args) :
    let s := parentSlot p i
    let m1 := parentHeader (capacityStore v m p.sc) p i
    let g := nestedGroup (nestedMark m1 addr s.ptr s.hdr) addr s.ptr sc count
    let out := publishedHeap (H.addSlot (s.asGroup addr)) g
    let t := selfLinked {g with avail:=g.avail-1}
    ∃ o, ExecWithin image 550 (blk 102 Fn.alloc_slot.b102 v m []) o ∧ c.Returns o ∧
      o.store=nestedOutput m1 s g ∧ word o.values 0=0 ∧ o.values[22]=v[22] ∧ HeapInv E o.store out ∧
      t∈out.metas ∧ out.active sc=addr ∧ (∀ u∈out.slots,u.owner=addr → u.idx≠0) ∧
      out.allocs=H.allocs ∧ out.regions=H.regions ∧ out.dataPages=H.dataPages ∧ BytesKept m o.store H.allocs := by
  intro s m1 g out t
  have lt : i<32 := Nat.lt_of_le_of_lt ix (inv.1.metaOk p hp).1
  have sign : (BitVec.ofNat 32 i).msb=false := (show ∀ n,n<32 → (BitVec.ofNat 32 n).msb=false by decide) _ lt
  obtain ⟨u,step,id,ct,parent,table,ku⟩ := b102_resume v m [] _ _ reqR countR parentClassWord countWord
  rw [idx,sign] at step
  simp only [Bool.false_eq_true,↓reduceIte] at step
  obtain ⟨uc,rsp,ua,u12,u13,u14,u15,df,control⟩ := ku
  have store : capacityStore u m p.sc=capacityStore v m p.sc := by unfold capacityStore;rw [rsp]
  obtain ⟨o,run,ret',mem,result,flags,heap,member,head,free,allocs,regions,pages,kept⟩ :=
    parent_capacity_return c u addr i sc count inv inj code hp ix choices ordinary avail freed larger cls pos cnt fits
      vacant issued fresh empty active (id.trans idx) parent table ct (uc.trans r3) (ua.trans r5)
      (u12.trans r12) (u13.trans r13) (u14.trans r14) (u15.trans r15) (rsp ▸ reqR) (rsp ▸ reqW)
      zero (rsp ▸ spill) (rsp ▸ rd) (rsp ▸ al) (rsp ▸ low) (rsp ▸ stackCtx) (rsp ▸ stackRegions)
      (rsp ▸ statics) stk saved (rsp.trans sp) ret (control.trans ctrl)
  rw [store] at mem heap member head free allocs regions pages
  exact ⟨o,(StepsLe.blockAt (n:=12) func_alloc_slot step (by decide)).exec run,ret',mem,result,flags.trans df,
    heap,member,head,free,allocs,regions,pages,kept⟩

end ProvableZdr.Mallocng.AllocSlot
