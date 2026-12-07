import ProvableZdr.Llama2c.Basic.Ranges
import LinuxUserProofs.Lift.Eval

/-!
# mallocng's heap invariant for `runq` 

musl 1.2.6's mallocng as linked into the frozen `build/llama2c/runq` (SHA-256 `28259211…3cd4`),
stated over LinuxUser's `KernelData`. Design and the table from every `a_crash` site to the
clause that rules it out: `docs/status/llama2c-heap.md`.

- `HeapState`: the abstract heap, a mirror of mallocng's own data. The context's scalars
  (`Ctx`), the meta areas, the metas in use (`Meta`), the free-meta ring, the 48 active rings,
  the occupied slots (`Slot`: a live allocation or a nested group) and the address-space regions
  the heap owns (`Region`, with their `brk` or `mmap` provenance).
- `HeapState.fields`: every value the invariant pins in memory, as `Field`s (address, width,
  value): the context, the fixed globals (`libc.need_locks`, `__malloc_lock`,
  `__malloc_replaced`), the read-only tables, each area's `check`, each meta's six words, each
  group's header and slot-boundary check bytes, each occupied slot's in-band header, and each
  live allocation's reserved tail.
- `HeapWF E H`: the pure well-formedness of `H` (layout, masks, rings, disjointness), against the
  environment `E` (the image's code map and the ranges that are never heap: ELF segments, stack,
  checkpoint mapping, TLS).
- `HeapMem E m H`: memory `m` realises `H`: every field holds, and every read-write heap region
  and the context are readable and writable. That no heap page is a file-system page is the
  boundary invariant's `Space.FilesApart` (every writable mapping), not repeated here.
- `HeapInv E m H := HeapWF E H ∧ HeapMem E m H`.
- `SlotView`: what `get_meta` reads about one occupied slot, derived from `HeapInv`
  (`HeapInv.slotView`); the contracts of `get_meta` and `__malloc_allzerop` take it.

`libc.need_locks = 0` and `__malloc_lock = 0` are fields, so `__lock`/`__unlock` never reach
their LOCK and futex sites; every meta lies at `area + 24 + 40 k`, so its two atomic words are
4-byte aligned and the three live LOCK sites stay in one cache line (`metaSlot_masks_inLine`).
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint)

/-! ## 1. The frozen binary's addresses (`nm build/llama2c/runq`) -/

/-- `__malloc_context` (`ctx`), 0x3a0 bytes in `.bss`. -/
def ctxAddr : BitVec 64 := 0x417400
def ctxSize : Nat := 0x3a0
/-- `__malloc_lock[1]`, read by every `unlock()`. -/
def mallocLockAddr : BitVec 64 := 0x4177a0
/-- `__malloc_replaced`, read by `calloc`. -/
def mallocReplacedAddr : BitVec 64 := 0x4177a8
/-- `__libc.need_locks` (the byte at `__libc + 3`): mallocng's `MT`. -/
def needLocksAddr : BitVec 64 := 0x417363
/-- `__malloc_size_classes`: 48 little-endian `uint16_t` in `.rodata`. -/
def sizeClassesAddr : BitVec 64 := 0x413920
/-- `a_ctz_32`'s `debruijn32` table (32 bytes, `.rodata`). -/
def debruijnAddr : BitVec 64 := 0x4138c0
/-- `med_cnt_tab` (4 bytes) and `small_cnt_tab` (9 × 3 bytes), `.rodata`. -/
def medCntAddr : BitVec 64 := 0x4138e0
def smallCntAddr : BitVec 64 := 0x4138f0

/-! ## 2. musl's constants (`src/malloc/mallocng/{meta.h,malloc.c}`) -/

def unitBytes : Nat := 16
def ibBytes : Nat := 4
def pageBytes : Nat := 4096
def mmapThreshold : Nat := 131052
/-- `sizeof (struct meta)`, `sizeof (struct meta_area)` and `nslots`. -/
def metaBytes : Nat := 40
def areaHeader : Nat := 24
def areaSlots : Nat := 101

def sizeClasses : List Nat :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 18, 20, 25, 31, 36, 42, 50, 63, 72, 84, 102, 127,
    146, 170, 204, 255, 292, 340, 409, 511, 584, 682, 818, 1023, 1169, 1364, 1637, 2047, 2340,
    2730, 3276, 4095, 4680, 5460, 6552, 8191]

/-- `size_classes[sc]`, in units of 16 bytes. -/
def sizeClass (sc : Nat) : Nat := sizeClasses.getD sc 0

def debruijn32 : List Nat :=
  [0, 1, 23, 2, 29, 24, 19, 3, 30, 27, 25, 11, 20, 8, 4, 13, 31, 22, 28, 18, 26, 10, 7, 12, 21,
    17, 9, 6, 16, 5, 15, 14]
def medCnt : List Nat := [28, 24, 20, 32]
def smallCnt : List Nat :=
  [30, 30, 30, 31, 15, 15, 20, 10, 10, 31, 15, 7, 25, 12, 6, 21, 10, 5, 18, 8, 4, 31, 15, 7, 28,
    14, 6]

/-! ## 3. Fields: values the invariant pins in memory -/

/-- `width` bytes (1, 2, 4 or 8) at `addr`, little-endian, hold the low `8 * width` bits of
`value`. -/
structure Field where
  addr : BitVec 64
  width : Nat
  value : BitVec 64

/-- The field's bytes are readable and hold its value. -/
def Field.Holds (m : KernelData) (f : Field) : Prop :=
  Readable m f.addr f.width ∧ memLoad m f.addr (8 * f.width) = f.value.setWidth (8 * f.width)

/-- The field's byte range. -/
def Field.range (f : Field) : Range := (f.addr, f.width)

/-- The read-only tables mallocng reads: they never change, and the image facts give them. -/
def rodataFields : List Field :=
  (List.range 48).map (fun i => ⟨sizeClassesAddr + BitVec.ofNat 64 (2 * i), 2,
      BitVec.ofNat 64 (sizeClass i)⟩) ++
    (List.range 32).map (fun i => ⟨debruijnAddr + BitVec.ofNat 64 i, 1,
      BitVec.ofNat 64 (debruijn32.getD i 0)⟩) ++
    (List.range 4).map (fun i => ⟨medCntAddr + BitVec.ofNat 64 i, 1,
      BitVec.ofNat 64 (medCnt.getD i 0)⟩) ++
    (List.range 27).map (fun i => ⟨smallCntAddr + BitVec.ofNat 64 i, 1,
      BitVec.ofNat 64 (smallCnt.getD i 0)⟩)

/-- The fixed globals: one thread (`libc.need_locks = 0`), the malloc lock never taken, malloc
not replaced. -/
def globalFields : List Field :=
  [⟨needLocksAddr, 1, 0⟩, ⟨mallocLockAddr, 4, 0⟩, ⟨mallocReplacedAddr, 4, 0⟩]

/-! ## 4. The abstract heap -/

/-- The scalar fields of `ctx` the invariant pins and the lists of `HeapState` do not determine.
(`free_meta_head`, `meta_area_tail` and `active[]` are the heads and ends of those lists.) The
other fields, `mmap_counter`, `meta_alloc_shift`, `meta_area_head`, `usage_by_class`,
`unmap_seq`, `bounces` and `seq`, steer only sizing and reuse heuristics: every value of them is
safe, so they are not pinned (their bytes are the context's, readable and writable). -/
structure Ctx where
  secret : BitVec 64
  initDone : BitVec 32
  availMeta : BitVec 64
  availMetaCount : Nat
  availMetaAreaCount : Nat
  availMetaAreas : BitVec 64
  brk : BitVec 64

/-- A `struct meta` in use: it owns the group `group`. `word` is the bitfield word at `+0x20`
(`last_idx:5, freeable:1, sizeclass:6, maplen:52`); `activeByte` is the group header's byte at
`+8`, whose low five bits are `active_idx`. -/
structure Meta where
  addr : BitVec 64
  /-- `prev`, `next`: the active-ring neighbours, or 0 off every ring. -/
  prev : BitVec 64
  next : BitVec 64
  group : BitVec 64
  avail : BitVec 32
  freed : BitVec 32
  word : BitVec 64
  activeByte : BitVec 8

namespace Meta

def lastIdx (g : Meta) : Nat := g.word.toNat % 32
def freeable (g : Meta) : Bool := g.word.toNat / 32 % 2 == 1
def sc (g : Meta) : Nat := g.word.toNat / 64 % 64
def maplen (g : Meta) : Nat := g.word.toNat / 4096
def activeIdx (g : Meta) : Nat := g.activeByte.toNat % 32
/-- `get_stride`. -/
def stride (g : Meta) : Nat :=
  if g.lastIdx = 0 ∧ g.maplen ≠ 0 then g.maplen * 4096 - 16 else 16 * sizeClass g.sc
/-- `g->mem->storage`. -/
def storage (g : Meta) : BitVec 64 := g.group + 16
/-- The start of slot `i` (`storage + stride * i`). -/
def slotStart (g : Meta) (i : Nat) : BitVec 64 := g.storage + BitVec.ofNat 64 (g.stride * i)
/-- `(2u << last_idx) - 1`: every slot. -/
def allMask (g : Meta) : Nat := 2 ^ (g.lastIdx + 1) - 1
/-- `(2u << active_idx) - 1`: the activated slots. -/
def activeMask (g : Meta) : Nat := 2 ^ (g.activeIdx + 1) - 1
/-- Not every slot activated yet. -/
def Partial (g : Meta) : Prop := g.activeIdx < g.lastIdx

/-- Static bounds encoded in the group word at creation. The first bound makes
the in-band slot displacement representable. The second describes the classes
and page counts of singly occupied mappings. -/
structure ClassedBounds (g : Meta) : Prop where
  units : sizeClass g.sc * (g.lastIdx + 1) ≤ 65536
  singleton : g.lastIdx = 0 → g.maplen ≠ 0 →
    24 ≤ g.sc ∧ g.maplen ≤ 256 ∧ (g.sc < 28 → g.maplen = 1)

theorem ClassedBounds.of_word {x y : Meta} (h : x.ClassedBounds) (eq : y.word = x.word) :
    y.ClassedBounds := by
  constructor
  · simpa only [sc, lastIdx, eq] using h.units
  · simpa only [sc, lastIdx, maplen, eq] using h.singleton

theorem ClassedBounds.regular_of_lt24 {g : Meta} (h : g.ClassedBounds) (lt : g.sc < 24) :
    ¬ (g.lastIdx = 0 ∧ g.maplen ≠ 0) := by
  rintro ⟨one, mapped⟩
  exact (Nat.not_le.mpr lt) (h.singleton one mapped).1

/-- A nested group fits inside the half-page threshold that selected recursion. -/
theorem ClassedBounds.of_nested {g : Meta} (nested : g.maplen = 0)
    (bytes : 16 * (sizeClass g.sc * (g.lastIdx + 1)) + 16 ≤ 2048) : g.ClassedBounds :=
  ⟨by omega, fun _ mapped => False.elim (mapped nested)⟩


/-- The masks: `avail` and `freed` are disjoint subsets of the slots; `avail` lies in the
activated slots, and every slot beyond them is in `freed`; `active_idx ≤ last_idx`. -/
structure MasksOk (g : Meta) : Prop where
  disjoint : g.avail &&& g.freed = 0
  availIn : g.avail.toNat &&& g.allMask = g.avail.toNat
  freedIn : g.freed.toNat &&& g.allMask = g.freed.toNat
  availActive : g.avail.toNat &&& g.activeMask = g.avail.toNat
  inactiveFreed : ∀ i, g.activeIdx < i → i ≤ g.lastIdx → g.freed.getLsbD i = true
  activeLe : g.activeIdx ≤ g.lastIdx
  /-- Class zero groups fit wholly in a nested slot and are born fully active. -/
  classZeroFull : g.sc = 0 → g.activeIdx = g.lastIdx

end Meta

/-- A mapping shorter than the class's nominal stride holds a single
allocation. Its slot never reappears in either reusable mask. -/
def Meta.ReuseSafe (g : Meta) : Prop :=
  g.stride < 16 * sizeClass g.sc → g.avail = 0 ∧ g.freed = 0

theorem Meta.ReuseSafe.fits {g : Meta} (safe : g.ReuseSafe)
    (nonempty : g.avail ≠ 0 ∨ g.freed ≠ 0) : 16 * sizeClass g.sc ≤ g.stride := by
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨a, f⟩ := safe short
  exact nonempty.elim (fun nz => nz a) (fun nz => nz f)

theorem Meta.ReuseSafe.of_fits {g : Meta} (fits : 16 * sizeClass g.sc ≤ g.stride) : g.ReuseSafe :=
  fun short => False.elim ((Nat.not_lt_of_ge fits) short)

theorem Meta.ReuseSafe.transport {x y : Meta} (old : x.ReuseSafe) (word : y.word = x.word)
    (masks : x.avail = 0 → x.freed = 0 → y.avail = 0 ∧ y.freed = 0) : y.ReuseSafe := by
  intro short
  have stride : y.stride = x.stride := by unfold Meta.stride Meta.sc Meta.maplen Meta.lastIdx; rw [word]
  have cls : y.sc = x.sc := by unfold Meta.sc; rw [word]
  rw [stride, cls] at short
  obtain ⟨a, f⟩ := old short
  exact masks a f


/-- A `struct meta` on the free ring (`free_meta` zeroed it; only the links are read). -/
structure FreeMeta where
  addr : BitVec 64
  prev : BitVec 64
  next : BitVec 64

/-- What occupies a slot that is neither available nor freed. -/
inductive Occupant where
  /-- A live allocation of nominal size `n` (what `malloc(n)` returned). -/
  | user (n : Nat)
  /-- A group nested in this slot, owned by the meta at `child`. -/
  | group (child : BitVec 64)

/-- An occupied slot: slot `idx` of the group of the meta at `owner`, handed out at `ptr`, with its
in-band header: `p[-4] = 0`, `p[-3] = hdr` (`idx | reserved << 5`), `*(uint16_t *)(p - 2) =
offset`, the distance from the group's storage in units. -/
structure Slot where
  owner : BitVec 64
  idx : Nat
  ptr : BitVec 64
  hdr : BitVec 8
  offset : Nat
  occ : Occupant

/-- Where a heap region's pages came from. -/
inductive Prov where
  | brk
  | mmap
  deriving DecidableEq

/-- What a heap region holds. -/
inductive RegionKind where
  /-- The page below the brk meta areas, or the first page of an mmap'd meta reserve, mapped
  `PROT_NONE` (the brk guard's `mmap` result is ignored, so nothing relies on its protection). -/
  | guard
  /-- One 4096-byte meta area, read-write. -/
  | metaArea
  /-- mmap'd `PROT_NONE` pages that `alloc_meta` has not yet made into areas. -/
  | reserve
  /-- The mapping of the group (or single large chunk) of the meta at `owner`, read-write. -/
  | group (owner : BitVec 64)
  deriving DecidableEq

/-- Read-write kinds: their pages are readable and writable. -/
def RegionKind.isRW : RegionKind → Bool
  | .metaArea => true
  | .group _ => true
  | _ => false

structure Region where
  base : BitVec 64
  len : Nat
  prov : Prov
  kind : RegionKind
  deriving DecidableEq

def Region.range (r : Region) : Range := (r.base, r.len)

/-- **The abstract heap.** -/
structure HeapState where
  ctx : Ctx
  /-- Meta areas, `ctx.meta_area_head` first. -/
  areas : List (BitVec 64)
  /-- The metas in use. -/
  metas : List Meta
  /-- The `ctx.free_meta_head` ring, head first. -/
  frees : List FreeMeta
  /-- `ctx.active[sc]`'s ring, head first (empty for `sc ≥ 48`). -/
  rings : Nat → List (BitVec 64)
  slots : List Slot
  regions : List Region
  /-- Ghost: the writable private non-stack pages of the address space outside the heap (the
  image's data and bss), fixed at launch (`HeapData`). -/
  dataBase : Nat := 0
  /-- Ghost: reserve pages released by successful group unmaps, plus pages a failed `mprotect` made writable without an area (each failure of
  `alloc_meta`'s `mprotect` may have processed its one page), counted in the data budget. -/
  spent : Nat := 0

namespace HeapState

/-- `ctx.active[sc]`. -/
def active (H : HeapState) (sc : Nat) : BitVec 64 := (H.rings sc).headD 0

/-- Every node of an active ring. -/
def ringed (H : HeapState) : List (BitVec 64) := (List.range 48).flatMap H.rings

def metaAddrs (H : HeapState) : List (BitVec 64) := H.metas.map (·.addr)

def freeAddrs (H : HeapState) : List (BitVec 64) := H.frees.map (·.addr)

/-- `ctx.free_meta_head`. -/
def freeHead (H : HeapState) : BitVec 64 := (H.freeAddrs).headD 0

/-- `ctx.meta_area_tail`. -/
def tail (H : HeapState) : BitVec 64 := H.areas.getLastD 0

/-- The meta slot at `a` was issued by `alloc_meta`: slot `k` of an area, below `ctx.avail_meta`
if the area is the tail. -/
def Issued (H : HeapState) (a : BitVec 64) : Prop :=
  ∃ A ∈ H.areas, ∃ k < areaSlots, a = A + BitVec.ofNat 64 (areaHeader + metaBytes * k) ∧
    (A = H.tail → k < areaSlots - H.ctx.availMetaCount)

/-- The slots of the meta at `a`. -/
def slotsOf (H : HeapState) (a : BitVec 64) : List Slot := H.slots.filter (·.owner == a)

/-! ### The fields -/

def ctxField (off width : Nat) (v : BitVec 64) : Field := ⟨ctxAddr + BitVec.ofNat 64 off, width, v⟩

/-- The pinned context fields (`struct malloc_context`, `PAGESIZE` fixed). -/
def ctxFields (H : HeapState) : List Field :=
  [ctxField 0x0 8 H.ctx.secret, ctxField 0x8 4 (H.ctx.initDone.setWidth 64),
    ctxField 0x10 8 H.freeHead, ctxField 0x18 8 H.ctx.availMeta,
    ctxField 0x20 8 (BitVec.ofNat 64 H.ctx.availMetaCount),
    ctxField 0x28 8 (BitVec.ofNat 64 H.ctx.availMetaAreaCount),
    ctxField 0x40 8 H.tail, ctxField 0x48 8 H.ctx.availMetaAreas] ++
  (List.range 48).map (fun i => ctxField (0x50 + 8 * i) 8 (H.active i)) ++
  [ctxField 0x398 8 H.ctx.brk]

/-- Each area's `check` word: the secret. -/
def areaFields (H : HeapState) : List Field := H.areas.map fun A => ⟨A, 8, H.ctx.secret⟩

/-- A meta in use: `prev`, `next`, `mem`, `avail_mask`, `freed_mask`, the bitfield word (also
at the 16- and 8-bit widths the code loads it). -/
def metaFieldsOf (g : Meta) : List Field :=
  [⟨g.addr, 8, g.prev⟩, ⟨g.addr + 8, 8, g.next⟩,
    ⟨g.addr + 16, 8, g.group⟩, ⟨g.addr + 0x18, 4, g.avail.setWidth 64⟩,
    ⟨g.addr + 0x1c, 4, g.freed.setWidth 64⟩, ⟨g.addr + 0x20, 8, g.word⟩,
    ⟨g.addr + 0x20, 2, g.word⟩, ⟨g.addr + 0x20, 1, g.word⟩]

def metaFields (H : HeapState) : List Field := H.metas.flatMap metaFieldsOf

/-- A free meta: its ring links (`free_meta` zeroed the rest, which nothing reads). -/
def freeFieldsOf (f : FreeMeta) : List Field := [⟨f.addr, 8, f.prev⟩, ⟨f.addr + 8, 8, f.next⟩]

def freeMetaFields (H : HeapState) : List Field := H.frees.flatMap freeFieldsOf

/-- A group: `group->meta`, the `active_idx` byte, and the check byte before every slot
boundary, the end of the last slot included (`slotStart i - 4`, `i ≤ last_idx + 1`). -/
def groupFieldsOf (g : Meta) : List Field :=
  [⟨g.group, 8, g.addr⟩, ⟨g.group + 8, 1, g.activeByte.setWidth 64⟩] ++
    (List.range (g.lastIdx + 2)).map fun i => ⟨g.slotStart i - 4, 1, 0⟩

def groupFields (H : HeapState) : List Field := H.metas.flatMap groupFieldsOf

/-- An occupied slot's in-band header. -/
def slotFieldsOf (s : Slot) : List Field :=
  [⟨s.ptr - 4, 1, 0⟩, ⟨s.ptr - 3, 1, s.hdr.setWidth 64⟩, ⟨s.ptr - 2, 2, BitVec.ofNat 64 s.offset⟩]

def slotFields (H : HeapState) : List Field := H.slots.flatMap slotFieldsOf

/-- The end `end = slotStart idx + stride - 4` of a slot of `g`. -/
def slotEnd (g : Meta) (i : Nat) : BitVec 64 := g.slotStart i + BitVec.ofNat 64 (g.stride - 4)

/-- `reserved = end - p - n` of a live allocation of `n` bytes at `p` in slot `i` of `g`. -/
def reservedOf (g : Meta) (s : Slot) (n : Nat) : Nat :=
  (slotEnd g s.idx).toNat - s.ptr.toNat - n

/-- For an individually mapped allocation, page rounding leaves less than one page
after the requested bytes. Moving the pointer forward within the slot only reduces this tail. -/
theorem reservedOf_lt_page {g : Meta} {s : Slot} {n : Nat} (last : g.lastIdx = 0)
    (idx : s.idx = 0) (pages : g.maplen = (n + 20 + 4095) / 4096)
    (ptr : g.storage.toNat ≤ s.ptr.toNat) : reservedOf g s n < 4096 := by
  have pos : g.maplen ≠ 0 := by omega
  have stride : g.stride = g.maplen * 4096 - 16 := by simp [Meta.stride, last, pos]
  have endLe : (slotEnd g s.idx).toNat ≤ g.storage.toNat + (g.stride - 4) := by
    have start : g.slotStart s.idx = g.storage := by simp [Meta.slotStart, idx]
    rw [slotEnd, start, BitVec.toNat_add, BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add_left (Nat.mod_le _ _) _)
  unfold reservedOf
  omega

/-- A live allocation's reserved tail (`set_size`): `end[-reserved] = 0`, and for
`reserved ≥ 5` the 32-bit `reserved` at `end - 4` and `end[-5] = 0`. -/
def tailFieldsOf (g : Meta) (s : Slot) : List Field :=
  match s.occ with
  | .user n =>
    let e := slotEnd g s.idx
    let r := reservedOf g s n
    (if r = 0 then [] else [⟨e - BitVec.ofNat 64 r, 1, 0⟩]) ++
      (if 5 ≤ r then [⟨e - 4, 4, BitVec.ofNat 64 r⟩, ⟨e - 5, 1, 0⟩] else [])
  | .group _ => []

def tailFields (H : HeapState) : List Field :=
  H.metas.flatMap fun g => (H.slotsOf g.addr).flatMap (tailFieldsOf g)

/-- **Every value the invariant pins.** -/
def fields (H : HeapState) : List Field :=
  rodataFields ++ globalFields ++ H.ctxFields ++ H.areaFields ++ H.metaFields ++
    H.freeMetaFields ++ H.groupFields ++ H.slotFields ++ H.tailFields

/-- The live allocations: `(ptr, n)`. -/
def allocs (H : HeapState) : List Range :=
  H.slots.filterMap fun s => match s.occ with
    | .user n => some (s.ptr, n)
    | .group _ => none

/-- The bytes heap code may write besides the stack: the context, every meta struct (in use or
free, 40 bytes), and every group's `meta` back-pointer (`free_group`'s `g->mem->meta = 0`). -/
def footprint (H : HeapState) : List Range :=
  (ctxAddr, ctxSize) :: (H.metaAddrs ++ H.freeAddrs).map (fun a => (a, metaBytes)) ++
    H.metas.map (fun g => (g.group, 8))

/-- The fields that live in group memory. -/
def groupZoneFields (H : HeapState) : List Field := H.groupFields ++ H.slotFields ++ H.tailFields

end HeapState

/-! ## 5. Well-formedness (pure) -/

/-- What the heap is checked against: the image's code map (`Writable`'s code guard) and the
launch-fixed ranges that are never heap: the ELF segments, the stack window mapped at launch
(the loader maps `[bottom, top)`, 128 KiB below the argument strings; the model grows the stack
on demand below it, and those pages are not listed) and the TLS block. A range mapped later
(the checkpoint) is not listed: it is apart from the heap's regions because it is fresh when
mapped, and the heap calls keep it through `HeapCall.keep`. -/
structure HeapEnv where
  code : CodeMap
  foreign : List Range

open HeapState in
/-- An occupied slot `s` of the meta `g`: the geometry `get_meta`'s and `free`'s checks test. -/
structure SlotGeom (g : Meta) (s : Slot) : Prop where
  idxLe : s.idx ≤ g.lastIdx
  availClear : g.avail.getLsbD s.idx = false
  freedClear : g.freed.getLsbD s.idx = false
  hdrIdx : s.hdr.toNat % 32 = s.idx
  ptrEq : s.ptr = g.storage + BitVec.ofNat 64 (16 * s.offset)
  offsetLt : s.offset < 65536
  /-- The pointer lies in its slot: `slotStart idx ≤ p` and `p + 4 ≤ end`. -/
  inSlot : g.stride * s.idx ≤ 16 * s.offset ∧ 16 * s.offset + 4 ≤ g.stride * (s.idx + 1) - 4
  /-- `get_meta`'s class range check (also for a single-slot mapped group of a class). -/
  classRange : g.sc < 48 →
    sizeClass g.sc * s.idx ≤ s.offset ∧ s.offset < sizeClass g.sc * (s.idx + 1)
  /-- `get_meta`'s mapping check. -/
  inMap : g.maplen ≠ 0 → s.offset < g.maplen * 256
  /-- A live allocation: `n` fits before `end`, and `hdr`'s top bits are `min reserved 5`. -/
  user : ∀ n, s.occ = .user n →
    16 * s.offset + n + 4 ≤ g.stride * (s.idx + 1) ∧
      s.hdr.toNat / 32 = min (reservedOf g s n) 5
  /-- The four-byte tail written by set_size represents the full reserved count. -/
  reservedLt32 : ∀ n, s.occ = .user n → reservedOf g s n < 2 ^ 32
  /-- A nested group: `hdr`'s top bits are 6 (`alloc_group`), so `free` is never called on it. -/
  nested : ∀ c, s.occ = .group c → s.hdr.toNat / 32 = 6

/-- Decoding the unsigned tail dword of a live allocation recovers its reserved count. -/
theorem SlotGeom.reservedDword {g : Meta} {s : Slot} (geom : SlotGeom g s) {n : Nat}
    (live : s.occ = .user n) :
    (BitVec.ofNat 32 (HeapState.reservedOf g s n)).toNat = HeapState.reservedOf g s n :=
  Nat.mod_eq_of_lt (geom.reservedLt32 n live)

/-- **Well-formedness of the abstract heap.** -/
structure HeapWF (E : HeapEnv) (H : HeapState) : Prop where
  /-- C1: before the first `alloc_meta` the heap is empty. -/
  init : H.ctx.initDone = 0 ∨ H.ctx.initDone = 1
  empty : H.ctx.initDone = 0 →
    H.areas = [] ∧ H.metas = [] ∧ H.frees = [] ∧ H.slots = [] ∧ ∀ sc, H.rings sc = []
  /-- C2: meta areas are page-aligned read-write areas the heap owns. -/
  areaAligned : ∀ A ∈ H.areas, A.toNat % 4096 = 0
  areaRegion : ∀ A ∈ H.areas, ∃ prov, ⟨A, 4096, prov, .metaArea⟩ ∈ H.regions
  areasNodup : H.areas.Nodup
  /-- C3: every meta in use or free sits in a slot `alloc_meta` issued; all are distinct; the
  unissued slots of the tail start at `ctx.avail_meta`. -/
  issued : ∀ a ∈ H.metaAddrs ++ H.freeAddrs, H.Issued a
  metasNodup : (H.metaAddrs ++ H.freeAddrs).Nodup
  availCount : H.ctx.availMetaCount ≤ areaSlots
  availMeta : 0 < H.ctx.availMetaCount → H.areas ≠ [] ∧
    H.ctx.availMeta = H.tail + BitVec.ofNat 64 (areaHeader +
      metaBytes * (areaSlots - H.ctx.availMetaCount))
  /-- C4: each meta's word and masks. Never donated: `freeable`. Class 63 is a single mapped
  chunk. -/
  metaOk : ∀ g ∈ H.metas, g.lastIdx < 32 ∧ (g.sc < 48 ∨ g.sc = 63) ∧ g.freeable = true ∧
    g.MasksOk ∧ (g.sc = 63 → g.lastIdx = 0 ∧ g.maplen ≠ 0)
  /-- Static limits on slot offsets and singly occupied mappings, fixed by group creation. -/
  classBounds : ∀ g ∈ H.metas, g.sc < 48 → g.ClassedBounds
  /-- A short mapped singleton cannot supply a later allocation in its class. -/
  reuseSafe : ∀ g ∈ H.metas, g.ReuseSafe
  /-- C5: each group: 16-aligned; mapped (`maplen ≠ 0`, its own region, page-aligned, holding
  every slot) or nested in an occupied slot of a larger class whose usable bytes hold it. -/
  groupOk : ∀ g ∈ H.metas, g.group.toNat % 16 = 0 ∧
    (g.maplen ≠ 0 → (∃ prov, ⟨g.group, g.maplen * 4096, prov, .group g.addr⟩ ∈ H.regions) ∧
      g.group.toNat % 4096 = 0 ∧ 16 + g.stride * (g.lastIdx + 1) ≤ g.maplen * 4096) ∧
    (g.maplen = 0 → ∃ s ∈ H.slots, s.occ = .group g.addr ∧ s.ptr = g.group ∧
      ∃ p ∈ H.metas, p.addr = s.owner ∧ g.sc < p.sc ∧
        16 * s.offset + 16 + g.stride * (g.lastIdx + 1) ≤ p.stride * (s.idx + 1))
  /-- C6: occupied slots. -/
  slotOk : ∀ s ∈ H.slots, ∃ g ∈ H.metas, g.addr = s.owner ∧ SlotGeom g s
  slotKeys : (H.slots.map fun s => (s.owner, s.idx)).Nodup
  /-- C7: the active rings. Members are metas of the ring's class (`< 48`), linked in ring order
  (`prev`, `next`); no meta is in two rings; every member but the head has `avail = 0` and
  `freed ≠ 0`; at most one member per ring is partially activated; a meta on no ring is full
  (`avail = freed = 0`) with null links. The free ring is linked in its order. -/
  ringClass : ∀ sc, ∀ a ∈ H.rings sc, sc < 48 ∧ ∃ g ∈ H.metas, g.addr = a ∧ g.sc = sc
  ringLinked : ∀ sc, ∀ i (hi : i < (H.rings sc).length), ∃ g ∈ H.metas,
    g.addr = (H.rings sc)[i] ∧
    g.prev = (H.rings sc).getD ((i + (H.rings sc).length - 1) % (H.rings sc).length) 0 ∧
    g.next = (H.rings sc).getD ((i + 1) % (H.rings sc).length) 0
  freeLinked : ∀ i (hi : i < H.frees.length),
    H.frees[i].prev = H.freeAddrs.getD ((i + H.frees.length - 1) % H.frees.length) 0 ∧
    H.frees[i].next = H.freeAddrs.getD ((i + 1) % H.frees.length) 0
  ringsNodup : H.ringed.Nodup
  ringTail : ∀ sc, ∀ a ∈ (H.rings sc).tail, ∀ g ∈ H.metas, g.addr = a →
    g.avail = 0 ∧ g.freed ≠ 0
  ringPartial : ∀ sc, ((H.rings sc).filter fun a =>
    H.metas.any fun g => g.addr == a && decide (g.activeIdx < g.lastIdx)).length ≤ 1
  offRing : ∀ g ∈ H.metas, g.addr ∉ H.ringed →
    g.avail = 0 ∧ g.freed = 0 ∧ g.prev = 0 ∧ g.next = 0
  /-- C8: the context's mmap'd meta reserve and brk. -/
  reserve : 0 < H.ctx.availMetaAreaCount →
    ⟨H.ctx.availMetaAreas, H.ctx.availMetaAreaCount * 4096, .mmap, .reserve⟩ ∈ H.regions
  /-- The reserve starts on a page (`mmap` answers page-aligned): `alloc_meta` then always
  `mprotect`s the area it takes. -/
  reserveAligned : 0 < H.ctx.availMetaAreaCount → H.ctx.availMetaAreas.toNat % 4096 = 0
  brkOk : H.ctx.brk = 0 ∨ H.ctx.brk = BitVec.allOnes 64 ∨ H.ctx.brk.toNat % 4096 = 0
  /-- C9: heap regions are pairwise disjoint, below the user limit, and apart from every
  foreign range and from `ctx`. -/
  regionsDisjoint : H.regions.Pairwise fun r r' => NumDisjoint r.range r'.range
  regionsLow : ∀ r ∈ H.regions, r.base.toNat + r.len ≤ Memory.userLimit
  regionsForeign : ∀ r ∈ H.regions, ∀ x ∈ E.foreign, NumDisjoint r.range x
  /-- No code byte lies in a heap region (each region was fresh when the code was mapped), so a
  reserve page may be `mprotect`ed. -/
  regionsCode : ∀ r ∈ H.regions, ∀ b ∈ E.code, ¬ (r.base.toNat ≤ b.1.toNat ∧ b.1.toNat < r.base.toNat + r.len)
  regionsCtx : ∀ r ∈ H.regions, NumDisjoint r.range (ctxAddr, ctxSize)
  /-- C10: no field byte lies in a live allocation, so the caller's writes inside its
  allocations keep every field (`HeapMem.frame`). -/
  allocsApart : ∀ a ∈ H.allocs, ∀ f ∈ H.fields, NumDisjoint a f.range
  /-- Every live allocation lies in a group mapping (a nested group's slots lie in a slot of a
  larger class, whose chain ends in a mapped group). -/
  allocsGroup : ∀ a ∈ H.allocs, ∃ r ∈ H.regions, (∃ o, r.kind = .group o) ∧
    r.base.toNat ≤ a.1.toNat ∧ a.1.toNat + a.2 ≤ r.base.toNat + r.len
  /-- L1 (layout): every group, slot and tail field lies in a group mapping; so it is apart from
  the meta areas and the context. -/
  groupZone : ∀ f ∈ H.groupZoneFields, ∃ r ∈ H.regions, (∃ o, r.kind = .group o) ∧
    r.base.toNat ≤ f.addr.toNat ∧ f.addr.toNat + f.width ≤ r.base.toNat + r.len
  /-- L2 (layout): no field but a group's own back-pointer touches that back-pointer's 8 bytes
  (the bytes `free_group` clears). -/
  headerExcl : ∀ g ∈ H.metas, ∀ f ∈ H.fields,
    f = ⟨g.group, 8, g.addr⟩ ∨ NumDisjoint f.range (g.group, 8)
  /-- L3 (layout): the static fields (tables, globals) are apart from every heap region. -/
  staticApart : ∀ r ∈ H.regions, ∀ f ∈ rodataFields ++ globalFields, NumDisjoint r.range f.range
  /-- Every region has positive length (a range apart from every byte of every region is apart
  from the region, `HeapInv.regionPos`). -/
  regionsPos : ∀ r ∈ H.regions, 0 < r.len
  /-- Nonfixed mmap placement and the initial program break exclude page zero. -/
  regionsAboveZero : ∀ r ∈ H.regions, BackingStore.pageSize ≤ r.base.toNat
  /-- The heap's mmap and brk regions end within the kernel task-size limit. -/
  regionsBelowTaskSize : ∀ r ∈ H.regions, r.base.toNat + r.len ≤ AddressSpace.userAddressLimit

/-- Updating links, masks or the active byte keeps the bounds encoded in the meta word. -/
theorem HeapWF.boundsOfWord {E H} {x y : Meta} (wf : HeapWF E H) (hx : x ∈ H.metas)
    (word : y.word = x.word) (cls : y.sc < 48) : y.ClassedBounds :=
  (wf.classBounds x hx (by simpa only [Meta.sc, word] using cls)).of_word word

theorem HeapWF.boundsMap {E H} (wf : HeapWF E H) (f : Meta → Meta)
    (words : ∀ x, (f x).word = x.word) :
    ∀ y ∈ H.metas.map f, y.sc < 48 → y.ClassedBounds := by
  intro y hy cls
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact wf.boundsOfWord hx (words x) cls

theorem HeapWF.reuseMap {E H} (wf : HeapWF E H) (f : Meta → Meta)
    (safe : ∀ x ∈ H.metas, x.ReuseSafe → (f x).ReuseSafe) :
    ∀ y ∈ H.metas.map f, y.ReuseSafe := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact safe x hx (wf.reuseSafe x hx)

/-- A live allocation, including the FILE buffer, lies below the task-size ceiling. -/
theorem HeapWF.allocBelowTaskSize {E H} (wf : HeapWF E H) {a : Range} (ha : a ∈ H.allocs) :
    a.1.toNat + a.2 ≤ AddressSpace.userAddressLimit := by
  obtain ⟨r, hr, _, _, finish⟩ := wf.allocsGroup a ha
  exact Nat.le_trans finish (wf.regionsBelowTaskSize r hr)

/-- **The layout part of `HeapWF`**: the clauses about addresses (areas, issued metas, regions,
field zones). Updating links and masks keeps it (`HeapLayout.updMetas`), so the store lemmas take
it rather than `HeapWF`, which a run breaks between its stores. -/
structure HeapLayout (E : HeapEnv) (H : HeapState) : Prop where
  areaAligned : ∀ A ∈ H.areas, A.toNat % 4096 = 0
  areaRegion : ∀ A ∈ H.areas, ∃ prov, ⟨A, 4096, prov, .metaArea⟩ ∈ H.regions
  issued : ∀ a ∈ H.metaAddrs ++ H.freeAddrs, H.Issued a
  metasNodup : (H.metaAddrs ++ H.freeAddrs).Nodup
  regionsDisjoint : H.regions.Pairwise fun r r' => NumDisjoint r.range r'.range
  regionsLow : ∀ r ∈ H.regions, r.base.toNat + r.len ≤ Memory.userLimit
  regionsForeign : ∀ r ∈ H.regions, ∀ x ∈ E.foreign, NumDisjoint r.range x
  regionsCtx : ∀ r ∈ H.regions, NumDisjoint r.range (ctxAddr, ctxSize)
  groupZone : ∀ f ∈ H.groupZoneFields, ∃ r ∈ H.regions, (∃ o, r.kind = .group o) ∧
    r.base.toNat ≤ f.addr.toNat ∧ f.addr.toNat + f.width ≤ r.base.toNat + r.len
  staticApart : ∀ r ∈ H.regions, ∀ f ∈ rodataFields ++ globalFields, NumDisjoint r.range f.range

theorem HeapWF.layout {E : HeapEnv} {H : HeapState} (h : HeapWF E H) : HeapLayout E H :=
  ⟨h.areaAligned, h.areaRegion, h.issued, h.metasNodup, h.regionsDisjoint, h.regionsLow,
    h.regionsForeign, h.regionsCtx, h.groupZone, h.staticApart⟩

/-! ## 6. The heap in memory -/

/-- **Memory `m` realises `H`.** -/
structure HeapMem (E : HeapEnv) (m : KernelData) (H : HeapState) : Prop where
  fields : ∀ f ∈ H.fields, f.Holds m
  rw : ∀ r ∈ H.regions, r.kind.isRW = true →
    Readable m r.base r.len ∧ Writable E.code m r.base r.len
  ctxRW : Readable m ctxAddr ctxSize ∧ Writable E.code m ctxAddr ctxSize

/-! ## 6a. The data budget -/

/-- The writable non-stack pages of an address space: the pages Linux's `data_vm` counts against
`RLIMIT_DATA` whatever their sharing (the model's `brk` counts a subset, `DataHeadroom`). -/
def spaceDataPages (sp : AddressSpace) : Nat :=
  sp.regions.foldl (fun n _ r =>
    if r.permissions.write = true ∧ r.growsDown = false then n + r.pageCount else n) 0

/-- The data pages a heap region may hold: a meta area's page, a group's pages, a `brk` guard
page (writable until the guard `mmap` replaces it, which may fail); a reserve and an `mmap`
guard are `PROT_NONE`. -/
def Region.dataPages (r : Region) : Nat :=
  match r.kind, r.prov with
  | .metaArea, _ => 1
  | .group _, _ => (r.len + 4095) / 4096
  | .guard, .brk => 1
  | .guard, .mmap => 0
  | .reserve, _ => 0

/-- The data pages of the heap's regions. -/
def HeapState.dataPages (H : HeapState) : Nat := (H.regions.map Region.dataPages).sum + H.spent

/-- The ranges are nonempty, and every byte of them is on a mapped page (so a fresh range misses
them). -/
def RangesMapped (m : KernelData) (A : List Range) : Prop :=
  ∀ x ∈ A, 0 < x.2 ∧ ∀ i < x.2, (Memory.space m).mappingAt? (x.1.toNat + i) ≠ none

/-- **The heap's pages and the address space around them.**

- `budget`, the data budget: the writable non-stack pages of the address space are at most the
  image's (`dataBase`) and the heap's.
- `noFile`: no byte of a heap region is backed by a file-system page (the heap maps only fresh
  anonymous pages), so making a reserve page writable keeps the boundary invariant's
  `Basic.Space.FilesApart`.
- `regionsAnon`: every byte of a heap region is on a private anonymous mapping with a backing page
  (`PROT_NONE` ones included): a fresh range (a new `mmap`, a `brk` growth, the checkpoint's `mmap`) misses them
  (`HeapInv.regionMapped`), and `mprotect` supports them.
- `foreignMapped`: the launch-fixed foreign ranges are mapped, so a fresh range misses them.
- `brk`: the program break starts past the image (`0x419000`: so `brk(0)` queries, a growth request
  that wraps around 2^64 lands below the start and changes nothing, and a `brk` page misses the
  code, the context and the static tables), the break is not below its start
  and below 2^63 (so `brk(0)`'s answer is the break, and the growth after it does not wrap), it
  is page-aligned (the loader aligns it and every heap growth ends on a page, so `brk(0)`'s answer
  needs no rounding), and once the heap
  has set `ctx.brk` (neither 0 nor -1) it is the break: only the heap calls `brk`. -/
structure HeapData (E : HeapEnv) (m : KernelData) (H : HeapState) : Prop where
  budget : spaceDataPages (Memory.space m) ≤ H.dataBase + H.dataPages
  noFile : ∀ r ∈ H.regions, ∀ x, r.base.toNat ≤ x → x < r.base.toNat + r.len →
    ∀ p off, Memory.location (Memory.space m) x = some (p, off) → p ∉ m.fileSystem.pages
  regionsAnon : ∀ r ∈ H.regions, ∀ x, r.base.toNat ≤ x → x < r.base.toNat + r.len →
    ∃ mp, (Memory.space m).mappingAt? x = some mp ∧ (∃ q, mp.backing = some q) ∧
      mp.kind = .privateAnonymous
  foreignMapped : RangesMapped m E.foreign
  brk : ∀ sp, m.currentSpace? = some sp → 0x419000 ≤ sp.programBreak.start ∧
    sp.programBreak.start ≤ sp.programBreak.current ∧ sp.programBreak.current < 2 ^ 63 ∧
    sp.programBreak.current % 4096 = 0 ∧
    (H.ctx.brk ≠ 0 → H.ctx.brk ≠ BitVec.allOnes 64 → sp.programBreak.current = H.ctx.brk.toNat)

/-- **The heap invariant.** -/
def HeapInv (E : HeapEnv) (m : KernelData) (H : HeapState) : Prop :=
  HeapWF E H ∧ HeapMem E m H ∧ HeapData E m H

/-- **Every heap region has positive length.** -/
theorem HeapInv.regionPos {E : HeapEnv} {m : KernelData} {H : HeapState} (h : HeapInv E m H)
    {r : Region} (hr : r ∈ H.regions) : 0 < r.len := h.1.regionsPos r hr

/-- **Every byte of a heap region is mapped.** -/
theorem HeapInv.regionMapped {E : HeapEnv} {m : KernelData} {H : HeapState} (h : HeapInv E m H)
    {r : Region} (hr : r ∈ H.regions) {x : Nat} (h1 : r.base.toNat ≤ x)
    (h2 : x < r.base.toNat + r.len) : (Memory.space m).mappingAt? x ≠ none := by
  obtain ⟨mp, hmp, -⟩ := h.2.2.regionsAnon r hr x h1 h2
  rw [hmp]; exact Option.some_ne_none _

/-! ## 7. The view `get_meta` reads -/

/-- What `get_meta(p)` (and `__malloc_allzerop(p)`) reads for the pointer `p` of an occupied
slot `idx` of the group of `g`, with `offset` its distance from the storage in units and `hdr`
its `p[-3]`, at the widths the code loads them: the facts that make every `assert` of
`get_meta` hold. `HeapInv` gives it for every occupied slot (`HeapInv.slotView`). -/
structure SlotView (m : KernelData) (secret : BitVec 64) (g : Meta) (p : BitVec 64)
    (idx offset : Nat) (hdr : BitVec 8) : Prop where
  /-- `assert(!((uintptr_t)p & 15))`. -/
  aligned : p.toNat % 16 = 0
  /-- `p[-4] == 0`: the 16-bit offset form (no `aligned_alloc` in this binary). -/
  hdr4 : Readable m (p - 4) 1 ∧ memLoad m (p - 4) 8 = 0
  hdr3 : Readable m (p - 3) 1 ∧ memLoad m (p - 3) 8 = hdr
  hdr2 : Readable m (p - 2) 2 ∧ memLoad m (p - 2) 16 = BitVec.ofNat 16 offset
  idxEq : hdr.toNat % 32 = idx
  offsetLt : offset < 65536
  /-- `base = p - UNIT*offset - UNIT` is the group. -/
  base : p = g.group + 16 + BitVec.ofNat 64 (16 * offset)
  /-- `meta->mem == base`, through `base->meta`. -/
  backPtr : Readable m g.group 8 ∧ memLoad m g.group 64 = g.addr
  memPtr : Readable m (g.addr + 16) 8 ∧ memLoad m (g.addr + 16) 64 = g.group
  availF : Readable m (g.addr + 24) 4 ∧ memLoad m (g.addr + 24) 32 = g.avail
  freedF : Readable m (g.addr + 28) 4 ∧ memLoad m (g.addr + 28) 32 = g.freed
  word64 : Readable m (g.addr + 32) 8 ∧ memLoad m (g.addr + 32) 64 = g.word
  word16 : memLoad m (g.addr + 32) 16 = g.word.setWidth 16
  word8 : memLoad m (g.addr + 32) 8 = g.word.setWidth 8
  /-- `area->check == ctx.secret`. -/
  area : Readable m (g.addr &&& 0xfffffffffffff000) 8 ∧
    memLoad m (g.addr &&& 0xfffffffffffff000) 64 = secret
  ctxSecret : Readable m ctxAddr 8 ∧ memLoad m ctxAddr 64 = secret
  classes : ∀ i < 48, Readable m (sizeClassesAddr + BitVec.ofNat 64 (2 * i)) 2 ∧
    memLoad m (sizeClassesAddr + BitVec.ofNat 64 (2 * i)) 16 = BitVec.ofNat 16 (sizeClass i)
  idxLe : idx ≤ g.lastIdx
  availClear : g.avail.getLsbD idx = false
  freedClear : g.freed.getLsbD idx = false
  scOk : g.sc < 48 ∨ g.sc = 63
  classRange : g.sc < 48 → sizeClass g.sc * idx ≤ offset ∧ offset < sizeClass g.sc * (idx + 1)
  inMap : g.maplen ≠ 0 → offset < g.maplen * 256

/-! ## 8. Small facts -/

/-- `(4096 q + c) &&& ~0xfff = 4096 q` for `c < 4096`. -/
theorem pageMask_nat (q c : Nat) (hc : c < 4096) (hq : q < 2 ^ 52) :
    (4096 * q + c) &&& (2 ^ 64 - 4096) = 4096 * q := by
  have e1 : (4096 : Nat) = 2 ^ 12 := rfl
  have e2 : (2 : Nat) ^ 64 - 4096 = 2 ^ 12 * (2 ^ 52 - 1) := rfl
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, e2, e1, Nat.testBit_two_pow_mul_add _ (by omega : c < 2 ^ 12),
    Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 12
  · have : ¬ 12 ≤ i := by omega
    simp [hi, this]
  · have hi' : 12 ≤ i := by omega
    simp only [hi, ite_false, hi', decide_true, Bool.true_and]
    by_cases h52 : i - 12 < 52
    · simp [h52]
    · simp only [h52, decide_false, Bool.and_false]
      exact (Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hq (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- The address of meta slot `k` of the area `A`. -/
def metaSlot (A : BitVec 64) (k : Nat) : BitVec 64 := A + BitVec.ofNat 64 (areaHeader + metaBytes * k)

theorem metaSlot_lt {k : Nat} (hk : k < areaSlots) : areaHeader + metaBytes * k < 4096 := by
  simp only [areaHeader, metaBytes, areaSlots] at *; omega

theorem metaSlot_toNat {A : BitVec 64} {k : Nat} (hA : A.toNat % 4096 = 0) (hk : k < areaSlots) :
    (metaSlot A k).toNat = A.toNat + (areaHeader + metaBytes * k) := by
  have hlt := metaSlot_lt hk
  have := A.isLt
  rw [metaSlot, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : areaHeader + metaBytes * k < 2 ^ 64)]
  exact Nat.mod_eq_of_lt (by omega)

/-- A meta's area is its page: `area = (uintptr_t)meta & -4096` (`get_meta`). -/
theorem metaSlot_page {A : BitVec 64} {k : Nat} (hA : A.toNat % 4096 = 0) (hk : k < areaSlots) :
    metaSlot A k &&& 0xfffffffffffff000 = A := by
  have hlt := metaSlot_lt hk
  obtain ⟨q, hq⟩ : ∃ q, A.toNat = 4096 * q := ⟨A.toNat / 4096, by omega⟩
  have hqlt : q < 2 ^ 52 := by have := A.isLt; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, metaSlot_toNat hA hk,
    show (0xfffffffffffff000 : BitVec 64).toNat = 2 ^ 64 - 4096 from rfl, hq]
  exact pageMask_nat q _ hlt hqlt

/-- Every meta is 8-byte aligned. -/
theorem metaSlot_mod8 {A : BitVec 64} {k : Nat} (hA : A.toNat % 4096 = 0) (hk : k < areaSlots) :
    (metaSlot A k).toNat % 8 = 0 := by
  rw [metaSlot_toNat hA hk]; simp only [areaHeader, metaBytes]; omega

/-- **The LOCK rule at mallocng's sites.** A 4-byte access at a 4-byte aligned address stays in
one 64-byte line (the Spec's `inCacheLine a 4`). -/
theorem word_inLine {a : BitVec 64} (h : a.toNat % 4 = 0) :
    a.toNat / 64 = (a.toNat + 4 - 1) / 64 := by omega

/-- A meta's `avail_mask` (`+0x18`) and `freed_mask` (`+0x1c`), the operands of `lock cmpxchg`
(`activate_group`, in `alloc_slot` and `nontrivial_free`) and `lock or` (`nontrivial_free`), each
lie in one cache line. -/
theorem metaSlot_masks_inLine {A : BitVec 64} {k : Nat} (hA : A.toNat % 4096 = 0)
    (hk : k < areaSlots) :
    (metaSlot A k + 0x18).toNat / 64 = ((metaSlot A k + 0x18).toNat + 4 - 1) / 64 ∧
      (metaSlot A k + 0x1c).toNat / 64 = ((metaSlot A k + 0x1c).toNat + 4 - 1) / 64 := by
  have h8 := metaSlot_mod8 hA hk
  have hv := metaSlot_toNat hA hk
  have hle : areaHeader + metaBytes * k ≤ 4024 := by
    simp only [areaHeader, metaBytes, areaSlots] at hk ⊢; omega
  have := A.isLt
  have hA4 : A.toNat ≤ 2 ^ 64 - 4096 := by omega
  have e : ∀ c : Nat, c < 64 → (metaSlot A k + BitVec.ofNat 64 c).toNat = (metaSlot A k).toNat + c :=
    fun c hc => by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
      exact Nat.mod_eq_of_lt (by omega)
  refine ⟨word_inLine ?_, word_inLine ?_⟩
  · rw [show (0x18 : BitVec 64) = BitVec.ofNat 64 0x18 from rfl, e _ (by decide)]; omega
  · rw [show (0x1c : BitVec 64) = BitVec.ofNat 64 0x1c from rfl, e _ (by decide)]; omega

end ProvableZdr.Mallocng
