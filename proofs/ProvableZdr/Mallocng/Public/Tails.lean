import ProvableZdr.Mallocng.Public.Slot
import ProvableZdr.Mallocng.AllocSlot.NestedAvailable
import ProvableZdr.Mallocng.AllocSlot.RecycleReturn
import ProvableZdr.Mallocng.AllocSlot.MappedRegion
import ProvableZdr.Mallocng.AllocSlot.MappedReturn
import ProvableZdr.Mallocng.AllocSlot.RecursiveFailure
import ProvableZdr.Mallocng.AllocSlot.RecursiveSuccess

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call AllInjective NumDisjoint savedControls ExecWithin)
open AllocSlot hiding blk

/-- Each constructor lists precisely the inputs of the existing bounded return
theorem at that label. The final index retains its full concrete output. -/
inductive Tail (E : HeapEnv) (c : Call) : Nat → (Frames → Thread KernelData) → (Output → Prop) → Prop where
  | metaNull {H : HeapState} (v : Regs) (m : KernelData)
    (zero : word v 0 = 0) (inv : HeapInv E m H) (inj : AllInjective m)
    (sp : word v 4 = c.rsp - 88) (depth : 88 ≤ c.rsp.toNat) (align : c.rsp.toNat % 16 = 8)
    (write : Writable image.code m (word v 4) 16)
    (away : ∀ f ∈ H.fields, NumDisjoint f.range (word v 4, 16))
    (frame : SavedWords c m) (ret : c.Returnable) (ctrl : savedControls v = savedControls c.args) :
    Tail E c 32 (fun s => AllocSlot.blk 132 Fn.alloc_slot.b132 v m s) (fun o =>
      word o.values 0 = 0xffffffff ∧ o.values[22] = v[22] ∧
      o.store = memStore m (word v 4) (0 : BitVec 128) ∧ HeapInv E o.store H)

  | availableParent {H : HeapState} {m : KernelData} {p : Meta} (v : Regs) (addr : BitVec 64) (sc : Nat)
    (inv : HeapInv E m H) (inj : AllInjective m) (code : E.code=image.code) (cls : sc<48)
    (issued : H.Issued addr) (fresh : addr∉H.metaAddrs++H.freeAddrs) (empty : H.rings sc=[])
    (hp : p∈H.metas) (active : H.active p.sc=p.addr) (nz : p.avail≠0)
    (r5 : word v 5=addr) (r12 : word v 12=BitVec.ofNat 64 sc) (r13 : word v 13=BitVec.ofNat 64 (16*sizeClass sc))
    (r14 : word v 14=BitVec.ofNat 64 sc) (r15 : word v 15=ctxAddr)
    (zero : memLoad m addr 128=0) (pair : memLoad m (word v 4) 128=pairOf addr)
    (site : RecursiveSite H m (word v 4)) (stk : SlotStack c H) (saved : SavedWords c m)
    (sp : word v 4=c.rsp-88) (ret : c.Returnable) (ctrl : savedControls v=savedControls c.args)
      (nested : let usage := (memLoad m (ctxAddr+BitVec.ofNat 64 (0x1d0+8*sc)) 64).toNat
        let n := groupCount sc usage
        let units := sizeClass sc*n
        16*units+16≤2048)
      (parent : let usage := (memLoad m (ctxAddr+BitVec.ofNat 64 (0x1d0+8*sc)) 64).toNat
        let n := groupCount sc usage
        let units := sizeClass sc*n
        p.sc=parentClass units) :
    Tail E c 1405 (fun s => AllocSlot.blk 133 Fn.alloc_slot.b133 v m s) (fun o =>
      ∃ J g, word o.values 0=0 ∧ o.values[22]=v[22] ∧ HeapInv E o.store J ∧ g∈J.metas ∧ g.addr=addr ∧
      J.active sc=addr ∧ (∀ t∈J.slots,t.owner=addr → t.idx≠0) ∧ J.allocs=H.allocs ∧ J.regions=H.regions ∧
      J.dataPages=H.dataPages ∧ BytesKept m o.store H.allocs)

  | mapFailed {H : HeapState} {m : KernelData} {a : BitVec 64} (v : Regs) (inv : HeapInv E m H) (inj : AllInjective m)
    (code : E.code=image.code) (issued : H.Issued a) (fresh : a∉H.metaAddrs++H.freeAddrs)
    (failed : word v 0=BitVec.allOnes 64) (ptr : word v 5=a)
    (lengthWord : Readable m (word v 4+16) 8) (rd : Readable m (word v 4) 16)
    (align : (word v 4).toNat % 16=0) (spill : memLoad m (word v 4) 128=pairOf a)
    (stackRegions : ∀ r∈H.regions,NumDisjoint (word v 4,16) r.range) (stk : SlotStack c H)
    (saved : SavedWords c m) (sp : word v 4=c.rsp-88) (ret : c.Returnable) (ctl : savedControls v=savedControls c.args) :
    Tail E c 64 (fun s => AllocSlot.blk 66 Fn.alloc_slot.b66 v m s) (fun o =>
      word o.values 0=0xffffffff ∧ o.values[22]=v[22] ∧ o.store=recycleQueue (clearUnused m a) H a ∧
      HeapInv E o.store (freeQueue H a) ∧ (freeQueue H a).allocs=H.allocs ∧
      (freeQueue H a).dataPages=H.dataPages ∧ BytesKept m o.store H.allocs)

  | mapped {H : HeapState} {m : KernelData} (v : Regs) (addr base : BitVec 64)
    (sc count pages usage : Nat) (old : HeapWF E H) (inj : AllInjective m) (code : E.code=image.code)
    (cls : sc<48) (pos : 0<count) (countBound : count≤32) (pagePos : 0<pages) (pageBound : pages<2^52)
    (aligned : base.toNat % 4096=0) (large : 2048<16*(sizeClass sc*groupCount sc usage)+16)
    (sizing : count=1 ∨ 16+16*sizeClass sc*count≤pages*4096)
    (issued : H.Issued addr) (fresh : addr∉H.metaAddrs++H.freeAddrs) (empty : H.rings sc=[])
    (regs : MappedRegs v addr base sc count (16*sizeClass sc) pages)
    (zero : memLoad m addr 128=0) (spill : memLoad m (word v 4) 128=pairOf addr)
    (rd : Readable m (word v 4) 16) (al : (word v 4).toNat % 16=0)
    (stackCtx : NumDisjoint (word v 4,16) (ctxAddr,ctxSize))
    (saved : SavedWords c m) (sp : word v 4=c.rsp-88) (ret : c.Returnable)
    (control : savedControls v=savedControls c.args)
    (capacity : let g := mappedGroup m addr base sc count (16*sizeClass sc) pages
      ∃ request planned, Malloc.ChosenClass request sc ∧ request < 131052 ∧
        (planned = groupCount sc usage ∨ planned = 2 ∨ planned = 3 ∨ planned = 5) ∧
        Malloc.MappedSizing g sc planned request)
    (mappedInv : HeapInv E m {H with regions := H.regions ++ [groupRegion base addr pages]})
    (stack : SlotStack c {H with regions := H.regions ++ [groupRegion base addr pages]})
    (apart : ∀ r ∈ H.regions ++ [groupRegion base addr pages], NumDisjoint (word v 4,16) r.range)
    (sentinels : let g := mappedGroup m addr base sc count (16*sizeClass sc) pages
      ∀ i, i ≤ g.lastIdx+1 → Field.Holds m ⟨g.slotStart i-4,1,0⟩) :
    Tail E c 124 (fun s => AllocSlot.blk 67 Fn.alloc_slot.b67 v m s) (fun o =>
      let r : Region := ⟨base,pages*4096,.mmap,.group addr⟩
      let H' := {H with regions:=H.regions++[r]}
      let g := mappedGroup m addr base sc count (16*sizeClass sc) pages
      let out := publishedHeap H' g
      let t := selfLinked {g with avail:=g.avail-1}
      o.store=publishedMem (mappedSetup m addr pages) g ∧ word o.values 0=0 ∧ o.values[22]=v[22] ∧
      HeapInv E o.store out ∧ t∈out.metas ∧ out.active sc=addr ∧ ∀ u∈out.slots,u.owner=addr → u.idx≠0)

  | parentFailed {H : HeapState} {m : KernelData} {a : BitVec 64} (v : Regs) (inv : HeapInv E m H) (inj : AllInjective m)
    (code : E.code=image.code) (issued : H.Issued a) (fresh : a∉H.metaAddrs++H.freeAddrs)
    (failed : ((word v 0).setWidth 32).msb=true) (ptr : word v 5=a)
    (classR : Readable m (word v 4+16) 4) (countR : Readable m (word v 4+24) 8) (rd : Readable m (word v 4) 16)
    (align : (word v 4).toNat % 16=0) (spill : memLoad m (word v 4) 128=pairOf a)
    (regions : ∀ r∈H.regions,NumDisjoint (word v 4,16) r.range) (stk : SlotStack c H)
    (saved : SavedWords c m) (sp : word v 4=c.rsp-88) (ret : c.Returnable) (ctl : savedControls v=savedControls c.args) :
    Tail E c 68 (fun s => AllocSlot.blk 102 Fn.alloc_slot.b102 v m s) (fun o =>
      word o.values 0=0xffffffff ∧ o.values[22]=v[22] ∧ o.store=recycleQueue (clearUnused m a) H a ∧
      HeapInv E o.store (freeQueue H a) ∧ (freeQueue H a).allocs=H.allocs ∧
      (freeQueue H a).dataPages=H.dataPages ∧ BytesKept m o.store H.allocs)

  | parentSelected {H : HeapState} {m : KernelData} {p : Meta} (v : Regs) (addr : BitVec 64) (i sc count : Nat)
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
    Tail E c 550 (fun s => AllocSlot.blk 102 Fn.alloc_slot.b102 v m s) (fun o =>
      let s := parentSlot p i
      let m1 := parentHeader (capacityStore v m p.sc) p i
      let g := nestedGroup (nestedMark m1 addr s.ptr s.hdr) addr s.ptr sc count
      let out := publishedHeap (H.addSlot (s.asGroup addr)) g
      let t := selfLinked {g with avail:=g.avail-1}
      o.store=nestedOutput m1 s g ∧ word o.values 0=0 ∧ o.values[22]=v[22] ∧ HeapInv E o.store out ∧
      t∈out.metas ∧ out.active sc=addr ∧ (∀ u∈out.slots,u.owner=addr → u.idx≠0) ∧
      out.allocs=H.allocs ∧ out.regions=H.regions ∧ out.dataPages=H.dataPages ∧ BytesKept m o.store H.allocs)

theorem Tail.run {E d n start post} (tail : Tail E d n start post) :
    ∃ o, ExecWithin image n (start []) o ∧ d.Returns o ∧ post o := by
  cases tail with
  | metaNull v m zero inv inj sp depth align write away frame ret ctrl =>
    exact AllocSlot.meta_failure_return d v m zero inv inj sp depth align write away frame ret ctrl
  | availableParent v addr sc inv inj code cls issued fresh empty hp active nz r5 r12 r13 r14 r15 zero pair site
      stk saved sp ret ctrl nested parent =>
    obtain ⟨o,J,g,run,ret,post⟩ := AllocSlot.nested_available_return d v addr sc inv inj code cls issued fresh
      empty hp active nz r5 r12 r13 r14 r15 zero pair site stk saved sp ret ctrl nested parent
    exact ⟨o,run,ret,J,g,post⟩
  | mapFailed v inv inj code issued fresh failed ptr lengthWord rd align spill stackRegions stk saved sp ret ctl =>
    exact AllocSlot.mmap_failure_return d v inv inj code issued fresh failed ptr lengthWord rd align spill
      stackRegions stk saved sp ret ctl
  | mapped v addr base sc count pages usage old inj code cls pos countBound pagePos pageBound aligned large sizing
      issued fresh empty regs zero spill rd al stackCtx saved sp ret control capacity mappedInv stack apart
      sentinels =>
    exact AllocSlot.mapped_group_return d v addr base sc count pages usage old inj code cls pos countBound pagePos
      pageBound aligned large sizing issued fresh empty regs zero spill rd al stackCtx saved sp ret control
      capacity mappedInv stack apart sentinels
  | parentFailed v inv inj code issued fresh failed ptr classR countR rd align spill regions stk saved sp ret ctl =>
    exact AllocSlot.recursive_failure_return d v inv inj code issued fresh failed ptr classR countR rd align spill
      regions stk saved sp ret ctl
  | parentSelected v addr i sc count inv inj code hp ix choices ordinary avail freed larger cls pos cnt fits
      vacant issued fresh empty active idx parentClassWord countR countWord r3 r5 r12 r13 r14 r15 reqR reqW zero
      spill rd al low stackCtx stackRegions statics stk saved sp ret ctrl =>
    exact AllocSlot.recursive_success_return d v addr i sc count inv inj code hp ix choices ordinary avail freed
      larger cls pos cnt fits vacant issued fresh empty active idx parentClassWord countR countWord r3 r5 r12 r13
      r14 r15 reqR reqW zero spill rd al low stackCtx stackRegions statics stk saved sp ret ctrl

end ProvableZdr.Mallocng.Malloc.Public
