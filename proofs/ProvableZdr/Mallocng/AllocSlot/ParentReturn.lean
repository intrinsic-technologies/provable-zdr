import ProvableZdr.Mallocng.AllocSlot.ParentHeader
import ProvableZdr.Mallocng.AllocSlot.NestedReturn

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective NumDisjoint Regs word ExecWithin StepsLe Call savedControls)

theorem parent_header_return {E H m p} (c : Call) (v : Regs) (addr : BitVec 64) (i sc count : Nat)
    (inv : HeapInv E m H) (inj : AllInjective m) (code : E.code=image.code)
    (hp : p∈H.metas) (ix : i≤p.lastIdx) (choices : p.sc=15 ∨ p.sc=19 ∨ p.sc=23)
    (stride : p.stride=16*sizeClass p.sc) (avail : p.avail.getLsbD i=false) (freed : p.freed.getLsbD i=false)
    (larger : sc<p.sc) (cls : sc<48) (pos : 0<count) (cnt : count≤32) (fits : 16+16*sizeClass sc*count≤p.stride)
    (vacant : ∀ t∈H.slots,p.addr=t.owner → i≠t.idx) (issued : H.Issued addr)
    (fresh : addr∉H.metaAddrs++H.freeAddrs) (empty : H.rings sc=[])
    (regs : NestedCoreRegs v addr (p.slotStart i) sc count) (greg : word v 7=p.addr)
    (end_ : word v 10=HeapState.slotEnd p i) (idx : (word v 1).setWidth 8=BitVec.ofNat 8 i)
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
    ∃ o, ExecWithin image 400 (blk 122 Fn.alloc_slot.b122 v m []) o ∧ c.Returns o ∧
      o.store=nestedOutput m1 s g ∧ word o.values 0=0 ∧ o.values[22]=v[22] ∧ HeapInv E o.store out ∧
      t∈out.metas ∧ out.active sc=addr ∧ (∀ u∈out.slots,u.owner=addr → u.idx≠0) ∧
      out.allocs=H.allocs ∧ out.regions=H.regions ∧ out.dataPages=H.dataPages ∧ BytesKept m o.store H.allocs := by
  intro s m1 g out t
  obtain ⟨geom,start,stop,_,hdr⟩ := parentSlot_geometry inv.1 hp ix choices stride avail freed
  change s.ptr=p.slotStart i at start
  change s.hdr=BitVec.ofNat 8 i at hdr
  have area := nestedMark_area inv hp geom code issued
  obtain ⟨r2,w2,_⟩ := area.fields ⟨s.ptr-2,2,BitVec.ofNat 64 s.offset⟩ (by simp [s,HeapState.slotFieldsOf])
  have f := MetaFacts.of_fields fun f hf => inv.2.1.fields f (HeapState.mem_fields_meta hp hf)
  have sub : (HeapState.slotEnd p i-s.ptr).setWidth 32=BitVec.ofNat 32 (p.stride-4) := by
    change (HeapState.slotEnd p i).toNat=s.ptr.toNat+(16*sizeClass p.sc-4) at stop
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_sub,BitVec.toNat_ofNat,stride]
    omega
  have ptr := regs.base6.trans start.symm
  obtain ⟨u,step,di,_,ax,keep⟩ := b122_header v m [] s.ptr p.group _ 0 _ _ _ ptr end_ idx reqR req
    (greg ▸ f.group.1) (greg ▸ f.group.2) (parentOffset_value p i) (by rw [sub,BitVec.sub_self]; rfl) area.tag.2.1 w2
  rw [ite_eq_left rfl] at step
  have k := parentHeader_kept m p i
  have site {w : ProvableZdr.Llama2c.Range} (hw : w∈[(s.ptr-3,1),(s.ptr-2,2)]) := parent_header_sites inv.1 hp geom hw
  obtain ⟨inv1,users⟩ := vacantStores_preserve inv inj hp ix vacant k (fun _ hw => site hw)
  obtain ⟨check,offset⟩ := parentHeader_fields inv inj hp geom issued code start
  have saved' := vacantStores_saved inv.1 inj hp ix k (fun _ hw => site hw) stk saved
  obtain ⟨root,_,prov,reg,part⟩ := inv.1.groupRoot p hp
  have ⟨a,ha,j,hj,e,_⟩ := issued
  obtain ⟨r,hr,kind,ms,_⟩ := inv.1.layout.slot_region (show AreaSlot H addr from ⟨a,ha,j,hj,e⟩)
  have diff : r≠(⟨root.group,root.maplen*4096,prov,.group root.addr⟩:Region) := by
    intro eq; rw [eq] at kind; contradiction
  have tracked {x : BitVec 64} {n : Nat} := @vacantStores_load E H m m1 p i _ inv.1 inj hp ix k (fun _ hw => site hw) x n
  have first : Within (addr,16) (addr,40) := ⟨Nat.le_refl _,by dsimp;omega⟩
  have links := (tracked (n:=128) (Nat.le_trans first.2 area.metaR.1) (NumDisjoint.within (first.trans ms) part
    (inv.1.layout.regions_disjoint hr reg diff))).trans zero
  have stack := (tracked (n:=128) rd.1 (NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ part (stackRegions _ reg))).trans spill
  have win : 16*s.offset+(16+16*sizeClass sc*count)≤p.stride*(s.idx+1) := by
    change 16*(sizeClass p.sc*i)+_≤p.stride*(i+1)
    have mul : p.stride*i=16*(sizeClass p.sc*i) := by rw [stride,Nat.mul_assoc]
    rw [Nat.mul_succ,mul]
    exact Nat.add_le_add_left fits _
  have init : NestedCoreRegs u addr s.ptr sc count := ⟨(keep.word 2).trans regs.count2,(keep.word 3).trans regs.count3,
    (keep.word 5).trans regs.metaPtr,(keep.word 6).trans ptr,(keep.word 12).trans regs.class12,(keep.word 13).trans regs.stride,
    (keep.word 14).trans regs.class14,(keep.word 15).trans regs.ctx⟩
  have val : (((word u 0).setWidth 32 &&& 31)+(word u 7).setWidth 32).setWidth 8=s.hdr := by
    have packed (x : BitVec 64) : ((x.setWidth 32 &&& 31)+(0:BitVec 32)).setWidth 8=x.setWidth 8 &&& 31 := by simp
    rw [di,hdr]; change (((word u 0).setWidth 32 &&& 31)+(0:BitVec 32)).setWidth 8=_
    rw [packed,ax]
    have last := (inv.1.metaOk p hp).1
    exact (show ∀ i,i<32 → BitVec.ofNat 8 i &&& (31:BitVec 32).setWidth 8=BitVec.ofNat 8 i by decide) _ (by omega)
  have ctl : savedControls u=savedControls v := by
    unfold savedControls; rw [keep 53,keep 39] <;> decide
  have parentSize : sizeClass p.sc ≤ 127 := by rcases choices with h | h | h <;> rw [h] <;> decide
  have half : 16 * (sizeClass sc * count) + 16 ≤ 2048 := by
    rw [stride, Nat.mul_assoc] at fits
    omega
  obtain ⟨o,run,returns,mem,result,flags,heap,member,head,free,allocs,regions,pages,kept⟩ :=
    nested_group_return (s:=s) c u addr sc count inv1 (inj.of_space k.space) code hp rfl geom larger cls pos cnt half win vacant issued fresh
      empty init val check offset links (keep.word 4 ▸ stack) (keep.word 4 ▸ k.readable rd) (keep.word 4 ▸ al)
      (keep.word 4 ▸ stackCtx) (keep.word 4 ▸ stackRegions) stk saved' ((keep.word 4).trans sp) ret (ctl.trans ctrl)
  exact ⟨o,(StepsLe.blockAt (n:=16) func_alloc_slot step (by decide)).exec run,returns,mem,result,
    flags.trans (keep 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),heap,
    member,head,free,allocs,regions,pages,fun a ha j hj => (kept a ha j hj).trans (users a ha j hj)⟩

end ProvableZdr.Mallocng.AllocSlot
