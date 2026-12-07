import ProvableZdr.Mallocng.AllocSlot.MappedFrame
import ProvableZdr.Mallocng.AllocSlot.MappedSeparate
import ProvableZdr.Mallocng.AllocSlot.MappedZero

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective NumDisjoint Regs StepsLe savedControls word)

def mappedGroup (m : KernelData) (addr base : BitVec 64) (sc count stride pages : Nat) : Meta :=
  newGroup addr base sc (count-1) (min (count-1) (4080/stride-1)) pages
    (memLoad (mappedSetup m addr pages) (base+8) 8)

structure MappedRegs (v : Regs) (addr base : BitVec 64) (sc count stride pages : Nat) : Prop where
  ctx : word v 15=ctxAddr
  class12 : word v 12=BitVec.ofNat 64 sc
  class14 : word v 14=BitVec.ofNat 64 sc
  ptr : word v 5=addr
  mem : word v 6=base
  size : word v 10=BitVec.ofNat 64 (4096*pages)
  divisor : word v 13=BitVec.ofNat 64 stride
  count3 : word v 3=BitVec.ofNat 64 count

/-- From the successful mmap continuation through the last queue store,
the new group is active and slot zero is vacant. The proof permits reused
metadata, where only the two links start at zero. -/
theorem mapped_group_publish {E H m} (v : Regs) (s : List (Frame KernelData)) (addr base : BitVec 64)
    (sc count stride pages usage : Nat) (inv : HeapInv E m H) (inj : AllInjective m) (code : E.code=image.code)
    (cls : sc<48) (pos : 0<count) (countBound : count≤32) (width : 16≤stride) (cap : stride<2^64)
    (pageBound : pages<2^52) (large : 2048<16*(sizeClass sc*groupCount sc usage)+16)
    (issued : H.Issued addr) (fresh : addr∉H.metaAddrs++H.freeAddrs) (empty : H.rings sc=[])
    (regs : MappedRegs v addr base sc count stride pages)
    (zero : memLoad m addr 128=0) (spill : memLoad m (word v 4) 128=pairOf addr) (rd : Readable m (word v 4) 16)
    (al : (word v 4).toNat % 16=0) (stackCtx : NumDisjoint (word v 4,16) (ctxAddr,ctxSize))
    (stackRegions : ∀ r∈H.regions,NumDisjoint (word v 4,16) r.range) :
    let g := mappedGroup m addr base sc count stride pages
    let z := mappedSetup m addr pages
    let t := selfLinked {g with avail:=g.avail-1}
    g.ClassedBounds → GroupOrigin H g → GroupApart H g → (∀ i,i≤g.lastIdx+1 → Field.Holds m ⟨g.slotStart i-4,1,0⟩) →
    ∃ w, StepsLe image 112 (blk 67 Fn.alloc_slot.b67 v m s) (blk 33 Fn.alloc_slot.b33 w (publishedMem z g) s) ∧
      word w 0=0 ∧ word w 4=word v 4 ∧ w[22]=v[22] ∧ savedControls w=savedControls v ∧
      HeapInv E (publishedMem z g) (publishedHeap H g) ∧ t∈(publishedHeap H g).metas ∧
      (publishedHeap H g).active sc=addr ∧ ∀ u∈(publishedHeap H g).slots,u.owner=addr → u.idx≠0 := by
  intro g z t classBounds origin sep bounds
  let old := memLoad z (base+8) 8
  have last : count-1<32 := by omega
  have active := Nat.min_le_left (count-1) (4080/stride-1)
  obtain ⟨cc,ll,aa,free,_⟩ := newGroup_fields (pages:=pages) addr base old (by omega : sc<64) last active pageBound
  change g.sc=sc at cc
  change g.lastIdx=count-1 at ll
  change g.activeIdx=min (count-1) (4080/stride-1) at aa
  have back := origin.backing inv.1
  have slot : AreaSlot H addr := by obtain ⟨a,ha,k,hk,eq,_⟩ := issued; exact ⟨a,ha,k,hk,eq⟩
  obtain ⟨u,steps,regs,sp,df,ctl⟩ := mapped_initPrefix v s inv code back slot stride count pages width cap pos countBound
    ll aa regs.ctx (cc ▸ regs.class12) (cc ▸ regs.class14) regs.ptr regs.mem regs.size regs.divisor regs.count3
  have kept := mappedSetup_kept m addr pages
  have inputs := mappedSetup_inputs inv inj slot back pages (word v 4) rd stackCtx stackRegions zero spill bounds
  obtain ⟨prev,next⟩ := links_of_zero inputs.1
  have area := back.initArea inv.1.layout inv.2.1 slot code
  have raw := mappedSetup_raw pages inj (area.metaRW 32 8 (by decide)).2
    (NumDisjoint.within (struct_sub area.metaR.1 (o:=32) (n:=8) (by decide))
      (initContext_apart inv.1.layout sc cls (Or.inr rfl)).1 (inv.1.layout.slot_ctx slot))
  obtain ⟨bits,upper⟩ := mappedWord_inputs raw (by omega : sc<64) last
  have masks := newGroup_masks addr base old usage cls last active pageBound (Or.inr large)
  have vals := newGroup_initValues z addr base cls last active pageBound next bits
  obtain ⟨w,run,idx,rsp,flag,control,heap,member,head,vacant⟩ := newGroup_publish (g:=g) u s
    (mappedSetup_oldInv inv inj addr pages issued fresh) (inj.of_space kept.space) code (cc ▸ cls) free masks classBounds
    origin sep issued fresh (cc ▸ empty) regs vals rfl rfl prev upper inputs.2.2
    (sp ▸ inputs.2.1) (sp ▸ kept.readable rd) (sp ▸ al) (sp ▸ stackCtx) (sp ▸ stackRegions)
  exact ⟨w,steps.trans run,idx,rsp.trans sp,flag.trans df,control.trans ctl,heap,member,cc ▸ head,vacant⟩

end ProvableZdr.Mallocng.AllocSlot
