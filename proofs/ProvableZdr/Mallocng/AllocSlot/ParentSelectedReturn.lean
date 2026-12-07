import ProvableZdr.Mallocng.AllocSlot.ParentSelection
import ProvableZdr.Mallocng.AllocSlot.ParentReturn

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective NumDisjoint Regs word ExecWithin StepsLe Call savedControls)

/-- Frame the selected nominal-stride parent, install the child and return slot zero. -/
theorem parent_selected_return {E H m p} (c : Call) (v : Regs) (addr : BitVec 64) (i sc count : Nat)
    (inv : HeapInv E m H) (inj : AllInjective m) (code : E.code=image.code)
    (hp : p∈H.metas) (ix : i≤p.lastIdx) (choices : p.sc=15 ∨ p.sc=19 ∨ p.sc=23)
    (stride : p.stride=16*sizeClass p.sc) (avail : p.avail.getLsbD i=false) (freed : p.freed.getLsbD i=false)
    (larger : sc<p.sc) (cls : sc<48) (pos : 0<count) (cnt : count≤32) (fits : 16+16*sizeClass sc*count≤p.stride)
    (vacant : ∀ t∈H.slots,p.addr=t.owner → i≠t.idx) (issued : H.Issued addr)
    (fresh : addr∉H.metaAddrs++H.freeAddrs) (empty : H.rings sc=[])
    (size : word v 0=BitVec.ofNat 64 p.stride) (len : word v 6=BitVec.ofNat 64 (p.stride-4))
    (idx : (word v 1).setWidth 32=BitVec.ofNat 32 i) (greg : word v 7=p.addr)
    (r2 : word v 2=BitVec.ofNat 64 count) (r3 : word v 3=BitVec.ofNat 64 count)
    (r5 : word v 5=addr) (r12 : word v 12=BitVec.ofNat 64 sc)
    (r13 : word v 13=BitVec.ofNat 64 (16*sizeClass sc)) (r14 : word v 14=BitVec.ofNat 64 sc)
    (r15 : word v 15=ctxAddr)
    (reqR : Readable m (word v 4+16) 4) (req : memLoad m (word v 4+16) 32=BitVec.ofNat 32 (p.stride-4))
    (zero : memLoad m addr 128=0) (spill : memLoad m (word v 4) 128=pairOf addr) (rd : Readable m (word v 4) 16)
    (al : (word v 4).toNat % 16=0) (stackCtx : NumDisjoint (word v 4,16) (ctxAddr,ctxSize))
    (stackRegions : ∀ r∈H.regions,NumDisjoint (word v 4,16) r.range)
    (stk : SlotStack c H) (saved : SavedWords c m) (sp : word v 4=c.rsp-88) (ret : c.Returnable)
    (ctrl : savedControls v=savedControls c.args) :
    let s := parentSlot p i
    let m1 := parentHeader m p i
    let g := nestedGroup (nestedMark m1 addr s.ptr s.hdr) addr s.ptr sc count
    let out := publishedHeap (H.addSlot (s.asGroup addr)) g
    let t := selfLinked {g with avail:=g.avail-1}
    ∃ o, ExecWithin image 496 (blk 111 Fn.alloc_slot.b111 v m []) o ∧ c.Returns o ∧
      o.store=nestedOutput m1 s g ∧ word o.values 0=0 ∧ o.values[22]=v[22] ∧ HeapInv E o.store out ∧
      t∈out.metas ∧ out.active sc=addr ∧ (∀ u∈out.slots,u.owner=addr → u.idx≠0) ∧
      out.allocs=H.allocs ∧ out.regions=H.regions ∧ out.dataPages=H.dataPages ∧ BytesKept m o.store H.allocs
    := by
  intro s m1 g out t
  have four : 4≤p.stride := by
    rcases choices with a|a|a <;> rw [stride,a] <;> decide
  obtain ⟨w,path,keep,ptr,stop⟩ := parent_select v [] i inv hp ix size len idx greg four
  have rsp : word w 4=word v 4 := congrArg ParentLive.rsp keep
  have fi : word w 1=word v 1 := congrArg ParentLive.idx keep
  have ix8 : (word w 1).setWidth 8=BitVec.ofNat 8 i := by
    rw [fi]
    have h := congrArg (BitVec.setWidth 8) idx
    simpa using h
  have regs : NestedCoreRegs w addr (p.slotStart i) sc count := ⟨(congrArg ParentLive.count2 keep).trans r2,
    (congrArg ParentLive.count3 keep).trans r3,(congrArg ParentLive.child keep).trans r5,ptr,
    (congrArg ParentLive.sc12 keep).trans r12,(congrArg ParentLive.stride13 keep).trans r13,
    (congrArg ParentLive.sc14 keep).trans r14,(congrArg ParentLive.ctx keep).trans r15⟩
  obtain ⟨o,run,returns,mem,result,flags,heap,member,head,free,allocs,regions,pages,kept⟩ :=
    parent_header_return c w addr i sc count inv inj code hp ix choices stride avail freed larger cls pos cnt fits
      vacant issued fresh empty regs ((congrArg ParentLive.parent keep).trans greg) stop ix8 (rsp ▸ reqR) (rsp ▸ req)
      zero (rsp ▸ spill) (rsp ▸ rd) (rsp ▸ al) (rsp ▸ stackCtx) (rsp ▸ stackRegions) stk saved (rsp.trans sp) ret
      ((congrArg ParentLive.control keep).trans ctrl)
  exact ⟨o,path.exec run,returns,mem,result,flags.trans (congrArg ParentLive.df keep),heap,member,head,free,
    allocs,regions,pages,kept⟩

end ProvableZdr.Mallocng.AllocSlot
