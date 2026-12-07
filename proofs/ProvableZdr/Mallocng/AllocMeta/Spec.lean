import ProvableZdr.Mallocng.AllocMeta.Placement
import ProvableZdr.Mallocng.AllocMeta.Protected
import ProvableZdr.Mallocng.AllocMeta.Slots
import ProvableZdr.Mallocng.DestructiveRequest
import ProvableZdr.Llama2c.Musl.Mman.Mmap

/-!
# `__malloc_alloc_meta`'s contract (statement)

`alloc_meta` (`src/malloc/mallocng/malloc.c`) hands out a `struct meta`: the head of the free-meta
ring, the next slot of the tail area, or the first slot of a new area (from the reserve after an
`mprotect`, from `brk`, or from a new `mmap` reserve). The contract (`amSiteSpec`, through the kernel):

- **Pre** (`AmPre`): the call, `HeapInv`, `AllInjective`, `errno` (for `__mprotect`/`__mmap`'s
  `__syscall_ret` and the `errno != ENOSYS` test), the kernel facts (`HeapSys`), the auxiliary
  vector while `init_done = 0`, 256 bytes of stack below RSP apart from the context, the heap's
  regions and the static fields, and `RLIMIT_DATA` room for 2 data pages (`DataRoom`).
- **Post** (`AmPost`), for some `H'`: the return, `HeapInv`, `AllInjective`, `errno`, the frame
  (`HeapFrameW`: mappings change only on heap regions; bytes change only in heap regions, the
  context, `errno` and the stack scratch; the file system and every kernel field but the address
  spaces and the backing store as at entry after timer expiries), the kernel facts, the image's
  data pages and at most 2 more heap data pages, and `AmRel`: the metas, slots and rings are the
  entry's, `init_done = 1`, the group regions are the entry's, old group data and outstanding metadata slots are preserved, mapped caller addresses stay outside the heap, the free ring lost at most its
  head, and a nonzero result is an area slot issued by this call with its first 16 bytes zero.
- **Calls**: each carries the entry task and the proved raw arguments of its heap syscall site (`HeapReply`).
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c (Call word Range NumDisjoint AllInjective)

/-- Stack bytes below RSP that `alloc_meta` and its callees use (its 40-byte frame, `__mmap`'s
return address and 64-byte frame), with room. -/
def amDepth : Nat := 256

def amScratchBase (c : HeapCall) : BitVec 64 := c.call.rsp - BitVec.ofNat 64 amDepth

/-- What `alloc_meta` writes outside heap regions: the context, `errno` and its stack scratch. -/
def amWrites (c : HeapCall) : List Range :=
  [(ctxAddr, ctxSize), (errnoAddr c.tp, 4), (amScratchBase c, amDepth)]

/-- **The frame of a heap call** writing `W` outside heap regions (`HeapFrame` with a given write
list). -/
structure HeapFrameW (H : HeapState) (W : List Range) (m m' : KernelData) (H' : HeapState) :
    Prop where
  mappings : ∀ x, OffHeap H H' x → (Memory.space m').mappingAt? x = (Memory.space m).mappingAt? x
  bytes : ∀ x : BitVec 64, x.toNat < Memory.userLimit → OffHeap H H' x.toNat →
    OutsideAll W x.toNat → memByte m' x = memByte m x
  files : m'.fileSystem = m.fileSystem ∧ ∀ p ∈ m.fileSystem.pages, ∀ off,
    off < BackingStore.pageSize → m'.backing.read p off = m.backing.read p off
  kernel : KernelKept m m'

namespace AmPlacement

variable {H J : HeapState} {m z : KernelData} {regs : List Region}

theorem appendFresh {W : List Range} (h : AmPlacement H m J.regions) (frame : HeapFrameW H W m z J)
    (fresh : ∀ r ∈ regs, ∀ x, r.base.toNat ≤ x → x < r.base.toNat+r.len → (Memory.space z).mappingAt? x = none) :
    AmPlacement H m (J.regions ++ regs) := by
  intro x mapped outside r hr point
  have mid := h x mapped outside
  rcases List.mem_append.mp hr with member | member
  · exact mid r member point
  · have off : OffHeap H J x := fun t ht => (List.mem_append.mp ht).elim (outside t) (mid t)
    exact mapped ((frame.mappings x off).symm.trans (fresh r member x point.1 point.2))

/-- The mapping frame yields read permissions and byte-table equality for an external range.
At every represented byte its old page was present and disjoint from the old heap. -/
theorem off {W : List Range} (h : AmPlacement H m J.regions) (frame : HeapFrameW H W m z J)
    {w : Range} (rd : Readable m w.1 w.2) (apart : ∀ r ∈ H.regions,NumDisjoint w r.range)
    (i : Nat) (hi : i < w.2) : OffHeap H J (w.1.toNat+i) ∧
    (Memory.space z).mappingAt? (w.1.toNat+i) = (Memory.space m).mappingAt? (w.1.toNat+i) := by
  obtain ⟨mp,mapped,_⟩ := rd.2 i hi
  have old : ∀ r ∈ H.regions, ¬ (r.base.toNat ≤ w.1.toNat+i ∧ w.1.toNat+i < r.base.toNat+r.len) := by
    intro r hr point
    have d := apart r hr
    simp only [NumDisjoint,Region.range] at d
    omega
  have later := h _ (fun none => by rw [none] at mapped; cases mapped) old
  have outside : OffHeap H J (w.1.toNat+i) := fun t ht => (List.mem_append.mp ht).elim (old t) (later t)
  exact ⟨outside,frame.mappings _ outside⟩

theorem readable {W : List Range} (h : AmPlacement H m J.regions) (frame : HeapFrameW H W m z J)
    {w : Range} (rd : Readable m w.1 w.2) (apart : ∀ r ∈ H.regions,NumDisjoint w r.range) :
    Readable z w.1 w.2 :=
  ⟨rd.1,fun i hi => by rw [(h.off frame rd apart i hi).2]; exact rd.2 i hi⟩

end AmPlacement

/-- **`alloc_meta`'s precondition.** -/
structure AmPre (c : HeapCall) (args : CFG.Values Value Reg.count) (m : KernelData) : Prop where
  holds : c.call.Holds args m
  ret : c.call.Returnable
  inj : AllInjective m
  inv : HeapInv c.E m c.H
  errno : ErrnoOk c.E m c.tp
  /-- FS's base is the thread pointer (`__errno_location` reads `fs:0`). -/
  fs : word c.call.args 53 = c.tp
  code : c.E.code = ProvableZdr.Llama2c.Img.image.code
  /-- The direction flag is clear (`memcpy`'s precondition; the boundary invariant's `df`). -/
  df : c.call.args[22].get 1 = 0
  sys : HeapSys m
  auxv : c.H.ctx.initDone = 0 → AuxvIn (amScratchBase c, amDepth + 8) m
  stack : amDepth ≤ c.call.rsp.toNat ∧ Readable m (amScratchBase c) amDepth ∧
    Writable c.E.code m (amScratchBase c) amDepth
  /-- The thread pointer's word, `errno` and the stack window with the return address are apart
  from the context, the heap's regions and the static fields; the first two from the window. -/
  scratchApart : ∀ w ∈ [(c.tp, 8), (errnoAddr c.tp, 4), (amScratchBase c, amDepth + 8)],
    NumDisjoint w (ctxAddr, ctxSize) ∧ (∀ r ∈ c.H.regions, NumDisjoint r.range w) ∧
      ∀ f ∈ rodataFields ++ globalFields, NumDisjoint f.range w
  tlsApart : NumDisjoint (c.tp, 8) (amScratchBase c, amDepth + 8) ∧
    NumDisjoint (errnoAddr c.tp, 4) (amScratchBase c, amDepth + 8)
  room : DataRoom m c.H 2

/-- Outstanding meta slots stay issued, and the new result cannot denote a
slot that was already issued and absent from the free list. -/
def HoldsIssued (H H' : HeapState) (result : BitVec 64) : Prop :=
  ∀ a, H.Issued a → a ∉ H.freeAddrs → H'.Issued a ∧ (result ≠ 0 → a ≠ result)

/-- **What `alloc_meta` leaves of the heap**, with result `r`. -/
structure AmRel (H H' : HeapState) (r : BitVec 64) : Prop where
  metas : H'.metas = H.metas
  slots : H'.slots = H.slots
  rings : H'.rings = H.rings
  init : H'.ctx.initDone = 1
  groupsOut : ∀ g ∈ H'.regions, (∃ o, g.kind = .group o) → g ∈ H.regions
  groupsIn : ∀ g ∈ H.regions, (∃ o, g.kind = .group o) → g ∈ H'.regions
  frees : H'.freeAddrs = H.freeAddrs ∨ (r ≠ 0 ∧ r = H.freeHead ∧ H'.freeAddrs = H.freeAddrs.tail)
  fresh : r ≠ 0 → AreaSlot H' r ∧ H'.Issued r ∧ r ∉ H'.metaAddrs ++ H'.freeAddrs
  held : HoldsIssued H H' r

/-- A nested metadata call cannot consume or requeue the outstanding outer
meta slot. This applies on failure as well as success. -/
theorem AmRel.heldSlot {H H' r a} (rel : AmRel H H' r) (issued : H.Issued a)
    (unlisted : a ∉ H.metaAddrs ++ H.freeAddrs) :
    H'.Issued a ∧ a ∉ H'.metaAddrs ++ H'.freeAddrs ∧ (r ≠ 0 → a ≠ r) := by
  have free : a ∉ H.freeAddrs := fun h => unlisted (List.mem_append_right _ h)
  obtain ⟨remains,distinct⟩ := rel.held a issued free
  refine ⟨remains,?_,distinct⟩
  intro member
  rcases List.mem_append.mp member with owned | avail
  · apply unlisted
    exact List.mem_append_left _ (show a ∈ H.metaAddrs by simpa only [HeapState.metaAddrs,rel.metas] using owned)
  · apply free
    rcases rel.frees with same | ⟨_,_,tail⟩
    · rwa [same] at avail
    · exact List.mem_of_mem_tail (tail ▸ avail)

/-- All bytes of a region remain in the described heap when an active reserve splits. -/
def RegionCoverage (old new : List Region) : Prop :=
  ∀ r∈old, ∀ x : Nat, r.base.toNat≤x ∧ x<r.base.toNat+r.len →
    ∃ t∈new, t.base.toNat≤x ∧ x<t.base.toNat+t.len

theorem RegionCoverage.of_members {old new : List Region} (inc : ∀ r∈old, r∈new) : RegionCoverage old new :=
  fun r hr _ hit => ⟨r,inc r hr,hit⟩

theorem RegionCoverage.trans {a b c : List Region} (h : RegionCoverage a b) (k : RegionCoverage b c) :
    RegionCoverage a c := by
  intro r hr x hx
  obtain ⟨t,ht,inside⟩ := h r hr x hx
  exact k t ht x inside

/-- The heap and ABI facts established by each pure metadata return path. -/
structure AmHeapPost (c : HeapCall) (o : CFG.Output Value KernelData Reg.count) (H' : HeapState) :
    Prop where
  returns : c.call.Returns o
  inv : HeapInv c.E o.store H'
  inj : AllInjective o.store
  errno : ErrnoOk c.E o.store c.tp
  frame : HeapFrameW c.H (amWrites c) c.call.mem o.store H'
  sys : HeapSys o.store
  dataBase : H'.dataBase = c.H.dataBase
  dataPages : H'.dataPages ≤ c.H.dataPages + 2
  rel : AmRel c.H H' (word o.values 0)
  zero : word o.values 0 ≠ 0 → memLoad o.store (word o.values 0) 128 = 0
  bytes : AmBytes c.H c.call.mem o.store
  placement : AmPlacement c.H c.call.mem H'.regions
  coverage : RegionCoverage c.H.regions H'.regions

/-- A complete metadata return preserves the heap facts and the clear direction flag. -/
structure AmPost (c : HeapCall) (o : CFG.Output Value KernelData Reg.count) (H' : HeapState)
    : Prop extends AmHeapPost c o H' where
  df : o.values[22].get 1 = 0

/-- **`alloc_meta`'s contract through the kernel.** -/
def amSpec : CallsSpec where
  Ctx := HeapCall
  pre := AmPre
  post c o rs := (∀ r ∈ rs, HeapReply c.call.mem.current r) ∧ ∃ H', AmPost c o H'

/-- The same metadata return with the destructive-request guarantee for each reply. -/
def amSiteSpec : CallsSpec :=
  {amSpec with post := fun c o rs => (∀ r ∈ rs, SiteReply c.E c.call.mem.current r) ∧ ∃ H', AmPost c o H'}

end ProvableZdr.Mallocng
