import ProvableZdr.Mallocng.AllocSlot.ParentDispatch
import ProvableZdr.Mallocng.AllocSlot.ParentSpill
import ProvableZdr.Mallocng.AllocSlot.ParentSelectedReturn

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective NumDisjoint Regs word ExecWithin StepsLe Call savedControls)

/-- Frame the parent after reading its active-ring head and overwriting the saved capacity. -/
theorem parent_capacity_return {E H m p} (c : Call) (v : Regs) (addr : BitVec 64) (i sc count : Nat)
    (inv : HeapInv E m H) (inj : AllInjective m) (code : E.code=image.code)
    (hp : p∈H.metas) (ix : i≤p.lastIdx) (choices : p.sc=15 ∨ p.sc=19 ∨ p.sc=23)
    (ordinary : ¬(p.lastIdx=0 ∧ p.maplen≠0)) (avail : p.avail.getLsbD i=false) (freed : p.freed.getLsbD i=false)
    (larger : sc<p.sc) (cls : sc<48) (pos : 0<count) (cnt : count≤32) (fits : 16+16*sizeClass sc*count≤p.stride)
    (vacant : ∀ t∈H.slots,p.addr=t.owner → i≠t.idx) (issued : H.Issued addr)
    (fresh : addr∉H.metaAddrs++H.freeAddrs) (empty : H.rings sc=[])
    (active : H.active p.sc=p.addr) (idx : (word v 1).setWidth 32=BitVec.ofNat 32 i)
    (parentClassReg : (word v 7).setWidth 32=BitVec.ofNat 32 p.sc) (table : word v 8=sizeClassesAddr)
    (r2 : word v 2=BitVec.ofNat 64 count) (r3 : word v 3=BitVec.ofNat 64 count)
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
    ∃ o, ExecWithin image 538 (blk 103 Fn.alloc_slot.b103 v m []) o ∧ c.Returns o ∧
      o.store=nestedOutput m1 s g ∧ word o.values 0=0 ∧ o.values[22]=v[22] ∧ HeapInv E o.store out ∧
      t∈out.metas ∧ out.active sc=addr ∧ (∀ u∈out.slots,u.owner=addr → u.idx≠0) ∧
      out.allocs=H.allocs ∧ out.regions=H.regions ∧ out.dataPages=H.dataPages ∧ BytesKept m o.store H.allocs := by
  intro s m1 g out t
  have frame := capacity_frame c v p.sc inv inj issued saved sp stk.depth low reqR reqW rd spill zero stackCtx stackRegions statics
  have stride : p.stride=16*sizeClass p.sc := by rw [Meta.stride,ite_eq_right ordinary]
  have cap : parentCapacity p.sc=p.stride-4 := by rw [stride,parentCapacity]
  have pcls : p.sc<48 := by rcases choices with h|h|h <;> omega
  obtain ⟨w,path,size,len,keep⟩ := parent_capacity_run v [] pcls active inv.2.1 parentClassReg r15 table reqW hp frame.inv.2.1 ordinary
  have rsp : word w 4=word v 4 := congrArg ParentLive.rsp keep
  have sub : Within (word v 4,16) (word v 4,32) := ⟨Nat.le_refl _,by dsimp;omega⟩
  obtain ⟨o,run,returns,mem,result,flags,heap,member,head,free,allocs,regions,pages,kept⟩ :=
    parent_selected_return c w addr i sc count frame.inv frame.inj code hp ix choices stride avail freed larger cls pos cnt fits
      vacant issued fresh empty size len ((congrArg (BitVec.setWidth 32) (congrArg ParentLive.idx keep)).trans idx)
      (congrArg ParentLive.parent keep) ((congrArg ParentLive.count2 keep).trans r2) ((congrArg ParentLive.count3 keep).trans r3)
      ((congrArg ParentLive.child keep).trans r5) ((congrArg ParentLive.sc12 keep).trans r12)
      ((congrArg ParentLive.stride13 keep).trans r13) ((congrArg ParentLive.sc14 keep).trans r14)
      ((congrArg ParentLive.ctx keep).trans r15) (rsp ▸ frame.capR) (by rw [rsp,frame.cap,cap])
      frame.zero (rsp ▸ frame.pair) (rsp ▸ frame.pairR) (rsp ▸ al)
      (rsp ▸ NumDisjoint.within sub ⟨Nat.le_refl _,Nat.le_refl _⟩ stackCtx.symm)
      (fun r hr => rsp ▸ NumDisjoint.within sub ⟨Nat.le_refl _,Nat.le_refl _⟩ (stackRegions r hr).symm)
      stk frame.saved (rsp.trans sp) ret ((congrArg ParentLive.control keep).trans ctrl)
  exact ⟨o,path.exec run,returns,mem,result,flags.trans (congrArg ParentLive.df keep),heap,member,head,free,
    allocs,regions,pages,fun a ha j hj => (kept a ha j hj).trans (frame.users a ha j hj)⟩

end ProvableZdr.Mallocng.AllocSlot
