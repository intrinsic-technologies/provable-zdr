import ProvableZdr.Mallocng.AllocSlot.NestedUsers
import ProvableZdr.Mallocng.AllocSlot.NestedPublish

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective NumDisjoint Regs word ExecWithin StepsLe Call savedControls)

/-- The executable finishes retagging and initializing the child, publishes
slot zero, and restores the caller's saved registers, stack and direction flag. -/
theorem nested_group_return {E H m p s} (c : Call) (v : Regs) (addr : BitVec 64) (sc count : Nat)
    (inv : HeapInv E m H) (inj : AllInjective m) (code : E.code=image.code)
    (hp : p∈H.metas) (owner : p.addr=s.owner) (geom : SlotGeom p s) (larger : sc<p.sc)
    (cls : sc<48) (pos : 0<count) (cnt : count≤32)
    (half : 16 * (sizeClass sc * count) + 16 ≤ 2048)
    (fits : 16*s.offset+(16+16*sizeClass sc*count)≤p.stride*(s.idx+1))
    (vacant : ∀ t∈H.slots,p.addr=t.owner → s.idx≠t.idx)
    (issued : H.Issued addr) (fresh : addr∉H.metaAddrs++H.freeAddrs) (empty : H.rings sc=[])
    (regs : NestedCoreRegs v addr s.ptr sc count)
    (value : (((word v 0).setWidth 32 &&& 31)+(word v 7).setWidth 32).setWidth 8=s.hdr)
    (check : memLoad m (s.ptr-4) 8=0) (offset : memLoad m (s.ptr-2) 16=BitVec.ofNat 16 s.offset)
    (zero : memLoad m addr 128=0) (spill : memLoad m (word v 4) 128=pairOf addr) (rd : Readable m (word v 4) 16)
    (al : (word v 4).toNat % 16=0) (stackCtx : NumDisjoint (word v 4,16) (ctxAddr,ctxSize))
    (stackRegions : ∀ r∈H.regions,NumDisjoint (word v 4,16) r.range)
    (stk : SlotStack c H) (saved : SavedWords c m) (sp : word v 4=c.rsp-88) (ret : c.Returnable)
    (ctrl : savedControls v=savedControls c.args) :
    let m1 := nestedMark m addr s.ptr s.hdr
    let g := nestedGroup m1 addr s.ptr sc count
    let out := publishedHeap (H.addSlot (s.asGroup addr)) g
    let t := selfLinked {g with avail:=g.avail-1}
    ∃ o, ExecWithin image 384 (blk 125 Fn.alloc_slot.b125 v m []) o ∧ c.Returns o ∧
      o.store=nestedOutput m s g ∧ word o.values 0=0 ∧ o.values[22]=v[22] ∧
      HeapInv E o.store out ∧ t∈out.metas ∧ out.active sc=addr ∧ (∀ u∈out.slots,u.owner=addr → u.idx≠0) ∧
      out.allocs=H.allocs ∧ out.regions=H.regions ∧ out.dataPages=H.dataPages ∧ BytesKept m o.store H.allocs := by
  intro m1 g out t
  have area := nestedMark_area inv hp geom code issued
  obtain ⟨u,mark,index,first,keep⟩ := b125_nested v m [] addr s.ptr s.hdr inj regs.base6 regs.metaPtr value
    area.tag.1 area.tag.2.1 area.raw.1 area.raw.2 area.tag.2.2
  have kw (j : Nat) (hj : j<Reg.count := by decide) (h0 : j≠0 := by decide) (h1 : j≠1 := by decide) :
      word u j hj=word v j hj := congrArg (Value.get 64) (keep j hj h0 h1)
  have init : NestedRegs u addr s.ptr sc count := ⟨⟨(kw 2).trans regs.count2,(kw 3).trans regs.count3,
    (kw 5).trans regs.metaPtr,(kw 6).trans regs.base6,(kw 12).trans regs.class12,(kw 13).trans regs.stride,
    (kw 14).trans regs.class14,(kw 15).trans regs.ctx⟩,index,first⟩
  obtain ⟨inv1,raw⟩ := nestedMark_heap inv hp owner geom vacant inj code issued fresh check offset
  have k := nestedMark_kept m addr s.ptr s.hdr
  obtain ⟨links,atStack⟩ := nestedMark_savedInputs inv hp geom code issued inj rd stackRegions
  obtain ⟨w,run,zeroW,spW,dfW,ctlW,heap,member,head,free,allocs,regions⟩ := nested_group_publish (s:=s.asGroup addr) u [] addr sc count
    inv.1 hp owner (geom.asGroup addr) rfl larger cls pos cnt half fits vacant inv1 (inj.of_space k.space) code issued fresh empty init
    (links.trans zero) ⟨_,raw⟩ (kw 4 ▸ atStack.trans spill) (kw 4 ▸ k.readable rd) (kw 4 ▸ al) (kw 4 ▸ stackCtx) (kw 4 ▸ stackRegions)
  have idx : count-1<32 := by omega
  obtain ⟨cc,ll,_,_,pg⟩ := newGroup_fields (pages:=0) addr s.ptr (memLoad m1 (s.ptr+8) 8) (by omega : sc<64)
    idx (Nat.le_refl _) (by decide)
  change g.sc=sc at cc
  change g.lastIdx=count-1 at ll
  change g.maplen=0 at pg
  have stride : g.stride=16*sizeClass sc := by rw [Meta.stride,ite_eq_right (fun h => h.2 pg),cc]
  have countEq : g.lastIdx+1=count := by omega
  have len : g.lastIdx+2=count+1 := by omega
  have fit : 16*s.offset+g.extent.2≤p.stride*(s.idx+1) := by simpa only [Meta.extent,countEq,stride] using fits
  have org := GroupOrigin.ofParentSlot (s:=s.asGroup addr) (g:=g) hp owner rfl rfl pg (cc ▸ larger) fit
  have back : HasBacking H g := org.backing inv1.1
  have output : nestedOutput m s g=publishedMem (clearBoundaries s.ptr (16*sizeClass sc) (count+1) 0 m1) g := by
    unfold nestedOutput
    rw [stride,len]
    rfl
  have sep := GroupApart.nestedSlot (s:=s.asGroup addr) inv.1 hp owner (geom.asGroup addr) (g:=g) rfl rfl pg fit vacant
  have unchanged := nestedOutput_users inv inj hp geom vacant issued back code (cc ▸ cls)
    (fun a ha => sep.users a (HeapState.addSlot_noUser (s:=s.asGroup addr) (child:=addr) rfl ▸ ha))
  have saved' := nestedOutput_saved inv inj hp geom issued back code (cc ▸ cls) stk saved
  have controls : savedControls u=savedControls v := by unfold savedControls; rw [keep 53,keep 39] <;> decide
  obtain ⟨o,done,returns,mem,result,flags⟩ := slot_return c w _ (output ▸ saved') ((spW.trans (kw 4)).trans sp)
    ret ((ctlW.trans controls).trans ctrl)
  refine ⟨o,?_,returns,mem.trans output.symm,result.trans zeroW,(flags.trans dfW).trans (keep 22 (by decide)
    (by decide) (by decide)),mem ▸ heap,member,head,free,allocs,regions,rfl,mem.trans output.symm ▸ unchanged⟩
  exact (((StepsLe.blockAt (n:=20) func_alloc_slot mark (by decide)).trans run).exec done)

end ProvableZdr.Mallocng.AllocSlot
