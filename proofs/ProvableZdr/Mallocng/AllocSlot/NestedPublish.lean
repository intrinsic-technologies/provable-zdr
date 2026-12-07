import ProvableZdr.Mallocng.AllocSlot.NestedReads
import ProvableZdr.Mallocng.AllocSlot.MappedReads
import ProvableZdr.Mallocng.AllocSlot.PublishRun

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective NumDisjoint Regs word StepsLe savedControls)

structure NestedCoreRegs (v : Regs) (addr base : BitVec 64) (sc count : Nat) : Prop where
  count2 : word v 2=BitVec.ofNat 64 count
  count3 : word v 3=BitVec.ofNat 64 count
  metaPtr : word v 5=addr
  base6 : word v 6=base
  class12 : word v 12=BitVec.ofNat 64 sc
  stride : word v 13=BitVec.ofNat 64 (16*sizeClass sc)
  class14 : word v 14=BitVec.ofNat 64 sc
  ctx : word v 15=ctxAddr

structure NestedRegs (v : Regs) (addr base : BitVec 64) (sc count : Nat) : Prop extends NestedCoreRegs v addr base sc count where
  index : word v 0=0
  first : word v 1=base+12

def nestedGroup (m : KernelData) (addr base : BitVec 64) (sc count : Nat) : Meta :=
  newGroup addr base sc (count-1) (count-1) 0 (memLoad m (base+8) 8)

/-- From the first boundary test through group publication, the executable
clears the check bytes, initializes the child at its parent pointer, and
takes slot zero. The region list and the public allocations are unchanged. -/
theorem nested_group_publish {E H m p s} (v : Regs) (fs : List (Frame KernelData)) (addr : BitVec 64)
    (sc count : Nat) (wf : HeapWF E H) (hp : p∈H.metas) (owner : p.addr=s.owner) (geom : SlotGeom p s)
    (nested : s.occ=.group addr) (larger : sc<p.sc) (cls : sc<48) (pos : 0<count) (cnt : count≤32)
    (half : 16 * (sizeClass sc * count) + 16 ≤ 2048)
    (fits : 16*s.offset+(16+16*sizeClass sc*count)≤p.stride*(s.idx+1))
    (vacant : ∀ t∈H.slots,p.addr=t.owner → s.idx≠t.idx)
    (inv : HeapInv E m (H.addSlot s)) (inj : AllInjective m) (code : E.code=image.code)
    (issued : H.Issued addr) (fresh : addr∉H.metaAddrs++H.freeAddrs) (empty : H.rings sc=[])
    (regs : NestedRegs v addr s.ptr sc count) (zero : memLoad m addr 128=0)
    (raw : ∃ b,memLoad m (addr+32) 64=mappedWord 0 b)
    (spill : memLoad m (word v 4) 128=pairOf addr) (rd : Readable m (word v 4) 16)
    (al : (word v 4).toNat % 16=0) (stackCtx : NumDisjoint (word v 4,16) (ctxAddr,ctxSize))
    (stackRegions : ∀ r∈H.regions,NumDisjoint (word v 4,16) r.range) :
    let g := nestedGroup m addr s.ptr sc count
    let z := clearBoundaries s.ptr (16*sizeClass sc) (count+1) 0 m
    let out := publishedHeap (H.addSlot s) g
    let t := selfLinked {g with avail:=g.avail-1}
    ∃ w, StepsLe image 352 (blk 128 Fn.alloc_slot.b128 v m fs) (blk 33 Fn.alloc_slot.b33 w (publishedMem z g) fs) ∧
      word w 0=0 ∧ word w 4=word v 4 ∧ w[22]=v[22] ∧ savedControls w=savedControls v ∧
      HeapInv E (publishedMem z g) out ∧ t∈out.metas ∧ out.active sc=addr ∧
      (∀ u∈out.slots,u.owner=addr → u.idx≠0) ∧ out.allocs=H.allocs ∧ out.regions=H.regions := by
  intro g z out t
  let byte := memLoad m (s.ptr+8) 8
  have baseEq : g.group=s.ptr := rfl
  have limit : count-1<32 := by omega
  obtain ⟨cc,ll,aa,free,pg⟩ := newGroup_fields (pages:=0) addr s.ptr byte (by omega : sc<64) limit (Nat.le_refl _) (by decide)
  change g.sc=sc at cc
  change g.lastIdx=count-1 at ll
  change g.activeIdx=count-1 at aa
  change g.maplen=0 at pg
  have countEq : g.lastIdx+1=count := by omega
  have stride : g.stride=16*sizeClass sc := by rw [Meta.stride,ite_eq_right (fun h => h.2 pg),cc]
  have fit : 16*s.offset+g.extent.2≤p.stride*(s.idx+1) := by simpa only [Meta.extent,stride,countEq,baseEq] using fits
  have org := GroupOrigin.ofParentSlot (g:=g) hp owner nested rfl pg (cc ▸ larger) fit
  have sep := GroupApart.nestedSlot wf hp owner geom nested (g:=g) rfl pg fit vacant
  have back := org.backing inv.1
  obtain ⟨read,write⟩ := back.readWrite inv.2.1
  rw [code] at write
  have area : Writable image.code m s.ptr (16+(16*sizeClass sc)*count) := by
    simpa only [Meta.extent,countEq,stride,baseEq] using write
  have width : 0<16*sizeClass sc := by have := (show ∀ k,k<48 → 0<sizeClass k by decide) sc cls; omega
  obtain ⟨u,steps,active,last,keeps⟩ := nested_sentinels v m fs s.ptr _ count pos cnt (fun i le => boundaryWritable area le)
    regs.index regs.first regs.stride regs.count3
  have kw (j : Nat) (hj : j<Reg.count := by decide) (h0 : j≠0 := by decide) (h1 : j≠1 := by decide)
      (h7 : j≠7 := by decide) (h8 : j≠8 := by decide) (h20 : j≠20 := by decide) (h21 : j≠21 := by decide) :
      word u j hj=word v j hj := congrArg (Value.get 64) (keeps j hj h0 h1 h7 h8 h20 h21)
  have init : InitRegs u g := ⟨(kw 15).trans regs.ctx,cc ▸ (kw 12).trans regs.class12,cc ▸ (kw 14).trans regs.class14,
    (kw 5).trans regs.metaPtr,(kw 6).trans regs.base6,countEq ▸ (kw 2).trans regs.count2,countEq ▸ (kw 3).trans regs.count3,
    aa ▸ active,ll ▸ last⟩
  have len : g.lastIdx+2=count+1 := by omega
  have toZ : clearBoundaries g.group g.stride (g.lastIdx+2) 0 m=z := by rw [stride,len,baseEq]
  have invZ := toZ ▸ nested_boundaries_inv wf hp owner geom nested (g:=g) rfl fit vacant inv inj write
  have slot : AreaSlot (H.addSlot s) addr := by obtain ⟨a,ha,k,hk,eq,_⟩ := issued; exact ⟨a,ha,k,hk,eq⟩
  obtain ⟨links,rawZ,header,atStack⟩ := nestedLoopInputs inv inj slot back rd stackRegions
  rw [toZ] at links rawZ header atStack
  obtain ⟨prev,next⟩ := links_of_zero (links.trans zero)
  obtain ⟨b,hb⟩ := raw
  obtain ⟨nibble,upper⟩ := mappedWord_inputs (rawZ.trans hb) (by omega : sc<64) limit
  have vals := newGroup_initValues z addr s.ptr cls limit (Nat.le_refl _) (by decide : 0<2^52) next nibble
  change memLoad z (s.ptr+8) 8=byte at header
  rw [header] at vals
  have masks := newGroup_masks (pages:=0) addr s.ptr byte 0 cls limit (Nat.le_refl _) (by decide) (Or.inl rfl)
  have shape := Meta.ClassedBounds.of_nested pg (by rwa [cc, countEq])
  have bufR : Readable m s.ptr (16+16*sizeClass sc*count) := by simpa only [Meta.extent,stride,countEq,baseEq] using read
  have bounds := nested_boundary_fields (g:=g) width inj area bufR rfl stride countEq
  have kept := clearBoundaries_kept m s.ptr (16*sizeClass sc) (count+1) 0
  obtain ⟨w,run,index,sp,df,ctl,heap,member,head,avail⟩ := newGroup_publish (g:=g) u fs
    invZ (inj.of_space kept.space) code (cc ▸ cls) free masks shape org sep issued fresh (cc ▸ empty) init vals rfl rfl
    prev upper bounds (kw 4 ▸ atStack.trans spill) (kw 4 ▸ kept.readable rd) (kw 4 ▸ al) (kw 4 ▸ stackCtx) (kw 4 ▸ stackRegions)
  refine ⟨w,steps.trans run,index,sp.trans (kw 4),df.trans (keeps 22 _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)),?_,heap,member,cc ▸ head,avail,?_,rfl⟩
  · rw [ctl]
    unfold savedControls
    rw [keeps 53,keeps 39] <;> decide
  · change (H.addSlot s).allocs=H.allocs
    exact HeapState.addSlot_noUser nested

end ProvableZdr.Mallocng.AllocSlot
