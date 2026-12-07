import ProvableZdr.Llama2c.Img
import ProvableZdr.Mallocng.Budget.Charge
import ProvableZdr.Mallocng.Layout
import ProvableZdr.Mallocng.Reply
import ProvableZdr.Llama2c.Basic.Space
import LinuxUserProofs.VM.CallContract
import LinuxUserProofs.Musl.Calls
import LinuxUserProofs.Musl.Program

/-!
# The heap's entry-point contracts: `malloc`, `calloc`, `free` (statements)

The three contracts every caller of mallocng in `runq` uses, as syscall-game specs
(`LinuxUserProofs.VM.CallsSpec`): each makes `brk`, `mmap`, `munmap` or `mprotect` calls, so a
pure `SatisfiesWithin` contract cannot state it. `SatisfiesCalls img f S` (lean-x86-proofs,
`VM/CallContract.lean`) then gives the run through every reply. The specs keep the default
`exit := False`: no run ends at a `hlt` (`HltThread`), which is the `a_crash` obligation for all
42 live sites at once.

Every call the function makes must satisfy `Rule` (the composer supplies the Spec's
`CallOk`/`argsOk` for `brk`, anonymous `mmap`, `munmap` and `mprotect(PROT_READ|PROT_WRITE)`).

- **`mallocSpec`** (`__libc_malloc_impl`, `malloc` jumps there): success returns `p ≠ 0` with a new
  live allocation `(p, n)` that is writable; failure (`ENOMEM`, or any `mmap`/`brk` refusal)
  returns 0 with the same live allocations. In both cases `HeapInv` holds again for some `H'`,
  every live allocation keeps its bytes, the caller's `keep` ranges are unchanged, and
  `HeapFrame` bounds the rest: mappings change only on heap regions, a byte changes only in a heap
  region or in the allocator's own context, `errno` and stack scratch, the file system is
  unchanged, and every non-current address-space entry retains its original value.
- **`callocSpec`** (`calloc`): the same, for `nmemb * size` bytes, with overflow returning 0. That
  the bytes are zero is not claimed: the confinement theorem does not need it.
- **`freeSpec`** (`__libc_free`, `free` jumps there): `p = 0`, or `p` a live allocation; returns
  with `p` no longer live, every other allocation's bytes kept.

These are statements only; `docs/status/llama2c-heap.md` tracks their proofs.
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c (Call word Range NumDisjoint AllInjective)

/-- The activation of a heap entry point: the call, the environment, the abstract heap at entry,
the thread pointer (FS base; errno is at `tp + 0x34`, `__errno_location`), and the caller's
memory the call must keep. -/
structure HeapCall where
  call : Call
  E : HeapEnv
  H : HeapState
  tp : BitVec 64
  keep : List Range

/-- musl's `errno` for the one thread: `__errno_location` returns `tp + 0x34`. -/
def errnoAddr (tp : BitVec 64) : BitVec 64 := tp + 0x34

/-- What `__errno_location` and `__syscall_ret` need: `fs:0` holds the thread pointer, and
`errno` is readable and writable. -/
def ErrnoOk (E : HeapEnv) (m : KernelData) (tp : BitVec 64) : Prop :=
  Readable m tp 8 ∧ memLoad m tp 64 = tp ∧ Readable m (errnoAddr tp) 4 ∧
    Writable E.code m (errnoAddr tp) 4

/-- Caller-provided stack space for heap operations, including recursive `alloc_slot`
frames and the scratch used by `__malloc_alloc_meta`. -/
def stackScratch : Nat := 1024

/-- The public free frame, the longest recursive nontrivial_free window, and the
deepest call's return word fit within 2176 bytes. -/
def freeScratch : Nat := 2176

theorem freeScratch_covers (sc : Nat) : 48 + (32 * (64 - sc) + 64) + 8 ≤ freeScratch := by
  unfold freeScratch
  omega

/-- Three pushes and the return address place the nested malloc entry 32 bytes below calloc. -/
def callocScratch : Nat := 32 + stackScratch

def scratchBase (c : HeapCall) (depth : Nat := stackScratch) : BitVec 64 :=
  c.call.rsp - BitVec.ofNat 64 depth

/-- The nested malloc uses the bottom 1024 bytes of calloc's 1056-byte window. -/
theorem calloc_malloc_scratchBase {outer inner : HeapCall}
    (sp : inner.call.rsp = outer.call.rsp - 32) :
    scratchBase inner = scratchBase outer callocScratch := by
  simp only [scratchBase, sp, BitVec.sub_sub]
  rfl

/-- The stack scratch is readable and writable. -/
def StackOk (c : HeapCall) (m : KernelData) (depth : Nat := stackScratch) : Prop :=
  depth ≤ c.call.rsp.toNat ∧ Readable m (scratchBase c depth) depth ∧
    Writable c.E.code m (scratchBase c depth) depth

/-- What a heap call may write besides heap memory: `errno` and the stack scratch. -/
def scratch (c : HeapCall) (depth : Nat := stackScratch) : List Range :=
  [(errnoAddr c.tp, 4), (scratchBase c depth, depth)]

/-- `libc.auxv` (`__libc + 8`), which `get_random_secret` reads. -/
def libcAuxvAddr : BitVec 64 := 0x417368

/-- **The kernel facts the heap's syscalls need**, kept by every heap call: the current task quiet,
no KVM object and no signal handler (`Musl.CallsReady`); the current address space present and
valid; every mapped byte and every file-system page on an allocated backing page
(`Basic.Space.Allocated`, so fresh pages are neither); no writable mapping on a file-system page
(`Basic.Space.FilesApart`, the boundary invariant's, which the heap's own stores and new mappings
need and keep). -/
structure HeapSys (m : KernelData) : Prop where
  ready : Musl.CallsReady m
  space : ∃ sp, m.currentSpace? = some sp ∧ ProvableZdr.Llama2c.Basic.Space.RegionsOk sp
  allocated : ProvableZdr.Llama2c.Basic.Space.Allocated m
  files : ProvableZdr.Llama2c.Basic.Space.FilesApart m
  /-- The current task's process is present (`brk` reads its `RLIMIT_DATA`). -/
  process : ∃ proc, m.currentProcess? = some proc

/-- **The auxiliary vector** apart from the stack window `w`: `libc.auxv` readable and apart from
`w`, pointing at a vector (`Musl.AuxvAt`) of at most 64 pairs (lean-x86's loader writes 21), apart
from `w`, whose `AT_RANDOM` (25) values + 8 are 8 readable bytes apart from `w`
(`get_random_secret` copies them into its frame, and re-reads `libc.auxv` and the vector after
each copy; the bound gives the scan a uniform step budget). -/
def AuxvIn (w : Range) (m : KernelData) : Prop :=
  Readable m libcAuxvAddr 8 ∧ NumDisjoint (libcAuxvAddr, 8) w ∧ ∃ aux : List (Nat × Nat),
    aux.length ≤ 64 ∧ Musl.AuxvAt m (memLoad m libcAuxvAddr 64) aux ∧
    NumDisjoint (memLoad m libcAuxvAddr 64, 16 * aux.length + 8) w ∧ ∀ e ∈ aux, e.1 = 25 →
      Readable m (BitVec.ofNat 64 e.2 + 8) 8 ∧ NumDisjoint (BitVec.ofNat 64 e.2 + 8, 8) w

/-- Numeric exclusions for the pointer cell, vector and AT_RANDOM words of one auxiliary vector. -/
def AuxvApart (p : BitVec 64) (aux : List (Nat × Nat)) (w : Range) : Prop :=
  NumDisjoint (libcAuxvAddr,8) w ∧ NumDisjoint (p,16*aux.length+8) w ∧
    ∀ e ∈ aux, e.1 = 25 → NumDisjoint (BitVec.ofNat 64 e.2 + 8,8) w

/-- The same readable vector witnesses separation from every range in the list. -/
def AuxvOutside (ws : List Range) (m : KernelData) : Prop :=
  Readable m libcAuxvAddr 8 ∧ ∃ aux : List (Nat × Nat),
    aux.length ≤ 64 ∧ Musl.AuxvAt m (memLoad m libcAuxvAddr 64) aux ∧
    (∀ e ∈ aux, e.1 = 25 → Readable m (BitVec.ofNat 64 e.2 + 8) 8) ∧
    ∀ w ∈ ws, AuxvApart (memLoad m libcAuxvAddr 64) aux w

def auxvRanges (w : Range) (tp : BitVec 64) (H : HeapState) : List Range :=
  w :: (errnoAddr tp,4) :: (ctxAddr,ctxSize) :: H.regions.map Region.range

theorem AuxvApart.within {p aux w w'} (h : AuxvApart p aux w) (sub : Within w' w) : AuxvApart p aux w' :=
  ⟨NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ sub h.1,
   NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ sub h.2.1,
   fun e he tag => NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ sub (h.2.2 e he tag)⟩

theorem AuxvOutside.single {ws m} (h : AuxvOutside ws m) {w} (mem : w ∈ ws) : AuxvIn w m := by
  obtain ⟨rd,aux,bound,view,random,separate⟩ := h
  have ap := separate w mem
  exact ⟨rd,ap.1,aux,bound,view,ap.2.1,fun e he tag => ⟨random e he tag,ap.2.2 e he tag⟩⟩

theorem AuxvOutside.sub {ws ws' m} (h : AuxvOutside ws m)
    (sub : ∀ w ∈ ws', ∃ old ∈ ws, Within w old) : AuxvOutside ws' m := by
  obtain ⟨rd,aux,bound,view,random,separate⟩ := h
  refine ⟨rd,aux,bound,view,random,?_⟩
  intro w hw
  obtain ⟨old,ho,part⟩ := sub w hw
  exact (separate old ho).within part

theorem AuxvOutside.window {w w' tp H m} (h : AuxvOutside (auxvRanges w tp H) m)
    (sub : Within w' w) : AuxvOutside (auxvRanges w' tp H) m := by
  apply h.sub
  intro v hv
  rcases List.mem_cons.mp hv with rfl | member
  · exact ⟨w,List.mem_cons_self,sub⟩
  · exact ⟨v,List.mem_cons_of_mem _ member,Nat.le_refl _,Nat.le_refl _⟩

/-- While mallocng is uninitialized, its auxv reads lie outside all stack, errno,
context and heap stores. An early return can therefore leave them ready for the next call. -/
def AuxvOk (c : HeapCall) (m : KernelData) (depth : Nat := stackScratch) : Prop :=
  AuxvOutside (auxvRanges (scratchBase c depth, depth+8) c.tp c.H) m

/-- A return with uninitialized mallocng keeps the entry uninitialized and can only discard
entry regions. After the first metadata call the stronger return is already initialized. -/
def ColdReturn (H J : HeapState) : Prop :=
  J.ctx.initDone = 0 → H.ctx.initDone = 0 ∧ ∀ r ∈ J.regions, r ∈ H.regions

theorem ColdReturn.refl (H : HeapState) : ColdReturn H H := fun z => ⟨z,fun _ hr => hr⟩

theorem ColdReturn.trans {H I J} (a : ColdReturn H I) (b : ColdReturn I J) : ColdReturn H J := by
  intro z
  obtain ⟨zi,sub⟩ := b z
  obtain ⟨zh,orig⟩ := a zi
  exact ⟨zh,fun r hr => orig r (sub r hr)⟩

/-- **`RLIMIT_DATA` room** for a call that may add `need` data pages to the heap (R7): the image's
and the heap's data pages and `need` within the current process's soft limit. -/
def DataRoom (m : KernelData) (H : HeapState) (need : Nat) : Prop :=
  ∀ proc limit, m.currentProcess? = some proc → proc.limits[RLIMIT_DATA]? = some limit →
    H.dataBase + H.dataPages + need ≤ limit.soft.toNat / BackingStore.pageSize

/-- The first byte anchors the address of a retained empty range. -/
abbrev keepRange (k : Range) : Range := (k.1, max 1 k.2)

theorem keepRange_apart {k r : Range} (h : NumDisjoint (keepRange k) r) : NumDisjoint k r := by
  unfold NumDisjoint at *
  dsimp only [keepRange] at h
  omega

/-- **The common precondition** of the heap's entry points. -/
structure HeapPre (c : HeapCall) (args : CFG.Values Value Reg.count) (m : KernelData)
    (depth : Nat := stackScratch) (request : Option Nat := some (word c.call.args 7).toNat) : Prop where
  holds : c.call.Holds args m
  ret : c.call.Returnable
  inj : AllInjective m
  inv : HeapInv c.E m c.H
  errno : ErrnoOk c.E m c.tp
  /-- FS's base is the thread pointer (`__errno_location`, behind `__syscall_ret`, reads `fs:0`). -/
  fs : word c.call.args 53 = c.tp
  /-- The direction flag is clear (`alloc_meta`'s `memcpy`; the boundary invariant's `df`). -/
  df : c.call.args[22].get 1 = 0
  stack : StackOk c m depth
  /-- The kept ranges are apart from the heap, the context and the scratch. -/
  keepApartAtLeastOne : ∀ k ∈ c.keep, (∀ r ∈ c.H.regions, NumDisjoint (keepRange k) r.range) ∧
    NumDisjoint k (ctxAddr, ctxSize) ∧ ∀ s ∈ scratch c depth, NumDisjoint k s
  /-- The first byte remains mapped even for an empty retained range. Fresh maps cannot
  grow around its otherwise unconstrained address. -/
  keepMappedAtLeastOne : ∀ k ∈ c.keep, Readable m k.1 (max 1 k.2)
  /-- The thread-pointer word, the outer return word, errno and the stack scratch are apart
  from the context, every heap region and the static fields. -/
  scratchApart : ∀ w ∈ (c.tp, 8) :: (c.call.rsp, 8) :: scratch c depth, NumDisjoint w (ctxAddr, ctxSize) ∧
    (∀ r ∈ c.H.regions, NumDisjoint r.range w) ∧ ∀ f ∈ rodataFields ++ globalFields, NumDisjoint f.range w
  /-- The kernel facts the syscalls need (R7). -/
  sys : HeapSys m
  /-- The auxiliary vector, before the first `alloc_meta` (R7). -/
  auxv : c.H.ctx.initDone = 0 → AuxvOk c m depth
  /-- SysV entry alignment. The return address is on the stack, and mallocng's aligned
  vector accesses use the stack after the function prologue. -/
  rspAlign : c.call.rsp.toNat % 16 = 8
  /-- The FS self pointer and errno are disjoint from the scratch and the return word. -/
  tlsApart : NumDisjoint (c.tp, 8) (scratchBase c depth, depth + 8) ∧
    NumDisjoint (errnoAddr c.tp, 4) (scratchBase c depth, depth + 8)
  /-- The writable code exclusions refer to the lifted executable. -/
  code : c.E.code = ProvableZdr.Llama2c.Img.image.code
  /-- A request admitted by malloc's size check has room for its payload and metadata.
  Free supplies `none`. Calloc supplies the full product of its two size arguments. -/
  room : ∀ n, request = some n → n ≤ 9223372036854771710 → DataRoom m c.H (Budget.need n)

/-- The retained range is separated at its requested length. -/
theorem HeapPre.keepApart {c args m depth request} (pre : HeapPre c args m depth request) (k : Range) (hk : k ∈ c.keep) :
    (∀ r ∈ c.H.regions, NumDisjoint k r.range) ∧
    NumDisjoint k (ctxAddr, ctxSize) ∧ ∀ s ∈ scratch c depth, NumDisjoint k s :=
  ⟨fun r hr => keepRange_apart ((pre.keepApartAtLeastOne k hk).1 r hr), (pre.keepApartAtLeastOne k hk).2⟩

/-- The retained bytes are readable at entry. -/
theorem HeapPre.keepMapped {c args m depth request} (pre : HeapPre c args m depth request) (k : Range) (hk : k ∈ c.keep) :
    Readable m k.1 k.2 := (pre.keepMappedAtLeastOne k hk).sub (Nat.le_refl _) (by omega)

/-- The bytes of the ranges `A` are unchanged from `m` to `m'`. -/
def BytesKept (m m' : KernelData) (A : List Range) : Prop :=
  ∀ a ∈ A, ∀ i < a.2, memByte m' (a.1 + BitVec.ofNat 64 i) = memByte m (a.1 + BitVec.ofNat 64 i)

/-- Addresses outside every region of `H` and `H'`: the address space keeps them. -/
def OffHeap (H H' : HeapState) (x : Nat) : Prop :=
  ∀ r ∈ H.regions ++ H'.regions, ¬ (r.base.toNat ≤ x ∧ x < r.base.toNat + r.len)

/-- The bytes a heap call writes outside its regions: the context (`.bss`), `errno` and the stack
scratch. Heap metadata inside the regions (meta areas, group headers) is not listed: the byte
frame below does not cover heap regions at all; live allocations are kept by `BytesKept`. -/
def ownWrites (c : HeapCall) (depth : Nat := stackScratch) : List Range :=
  (ctxAddr, ctxSize) :: scratch c depth

/-- The address is in none of the ranges. -/
def OutsideAll (A : List Range) (x : Nat) : Prop :=
  ∀ w ∈ A, ¬ (w.1.toNat ≤ x ∧ x < w.1.toNat + w.2)

/-- Every file page visible at an output address was mapped at that same address
on entry. Permissions and private-page state may differ. -/
def FileMappingsKept (m m' : KernelData) : Prop :=
  ∀ x mp pg, (Memory.space m').mappingAt? x = some mp → mp.kind.filePage? = some pg →
    ∃ old, (Memory.space m).mappingAt? x = some old ∧ old.kind.filePage? = some pg

theorem FileMappingsKept.of_mappings {m m' : KernelData}
    (same : ∀ x, (Memory.space m').mappingAt? x = (Memory.space m).mappingAt? x) :
    FileMappingsKept m m' := fun x mp _ mapped file => ⟨mp, (same x).symm.trans mapped, file⟩

theorem FileMappingsKept.trans {a b c : KernelData} (ab : FileMappingsKept a b)
    (bc : FileMappingsKept b c) : FileMappingsKept a c := by
  intro x mp pg mapped file
  obtain ⟨mid, hm, hp⟩ := bc x mp pg mapped file
  exact ab x mid pg hm hp

/-- The two observable properties of a mapping that an allocator can only inherit. -/
def mappingOrigin (mp : AddressSpace.Mapping) : Option AddressSpace.FilePage × Bool :=
  (mp.kind.filePage?,mp.growsDown)

/-- A file mapping or downward-growing mapping at an output address has the same origin at entry. -/
def MappingOrigins (m z : KernelData) : Prop :=
  ∀ x mp, (Memory.space z).mappingAt? x = some mp → mappingOrigin mp ≠ (none,false) →
    ∃ old, (Memory.space m).mappingAt? x = some old ∧ mappingOrigin old = mappingOrigin mp

theorem MappingOrigins.of_mappings {m z : KernelData}
    (same : ∀ x, (Memory.space z).mappingAt? x = (Memory.space m).mappingAt? x) :
    MappingOrigins m z := fun x mp mapped _ => ⟨mp,(same x).symm.trans mapped,rfl⟩

theorem MappingOrigins.trans {a b c} (ab : MappingOrigins a b) (bc : MappingOrigins b c) :
    MappingOrigins a c := by
  intro x mp found tracked
  obtain ⟨mid,hm,same⟩ := bc x mp found tracked
  obtain ⟨old,ho,origin⟩ := ab x mid hm (fun e => tracked (same.symm.trans e))
  exact ⟨old,ho,origin.trans same⟩

/-- A heap call may change the current task's address space and the backing store.
Every other address-space entry keeps its value. The remaining kernel fields are
those of the entry after changing the current task's phase and expiring timers. -/
def KernelKept (m m' : KernelData) : Prop :=
  ∃ t task phase k, m.current = some t ∧ m.task? t = some task ∧
    TimersExpired (m.setTask t { task with phase }) k ∧
    { m' with spaces := k.spaces, backing := k.backing } = k ∧
    (∀ sid, sid ≠ task.space → m'.space? sid = m.space? sid) ∧ MappingOrigins m m'

/-- **The frame of a heap call** from `m` to `m'`, with `H'` the heap after it.

- `mappings`: the page tables change only on heap regions (before or after: `brk` growth, a new
  `mmap`, an `munmap`, an `mprotect` of the reserve).
- `bytes`: a byte outside the heap regions changes only in the allocator's own writes
  (`ownWrites`). Inside the regions, live allocations are kept by the specs' `BytesKept`; the
  rest there is the allocator's (metadata, free slots).
- `files`: the file-system tree and every byte of its backing pages are unchanged (the allocator
  writes only anonymous memory).
- `kernel`: every kernel field other than the address spaces and the backing store is the entry's
  after timer expiries (`TimersExpired`): tasks and the current task, processes, file tables
  (descriptors), ttys, pipes, settings; an expiry changes only timerfd and epoll descriptions and
  the clock (`timers_rest`), so every description on a file, a tty or the outside is the entry's
  (`openFile_static`). The specs' postconditions must survive an expiry at the return (a game may
  expire an armed timer at any point), hence the expiries. Every non-current address-space entry
  keeps its value, including an absent entry. `brk`, `mmap`, `munmap` and `mprotect`
  change only the caller's address space; first touches of fresh pages allocate backing; each
  call's task goes back to its entry phase. -/
structure HeapFrame (c : HeapCall) (m m' : KernelData) (H' : HeapState)
    (depth : Nat := stackScratch) : Prop where
  mappings : ∀ x, OffHeap c.H H' x → (Memory.space m').mappingAt? x = (Memory.space m).mappingAt? x
  bytes : ∀ x : BitVec 64, x.toNat < Memory.userLimit → OffHeap c.H H' x.toNat →
    OutsideAll (ownWrites c depth) x.toNat → memByte m' x = memByte m x
  files : m'.fileSystem = m.fileSystem ∧ ∀ p ∈ m.fileSystem.pages, ∀ off,
    off < BackingStore.pageSize → m'.backing.read p off = m.backing.read p off
  kernel : KernelKept m m'

/-- **Timer expiries change only the open-file descriptions and the clock.** -/
theorem timers_rest {a b : KernelData} (h : TimersExpired a b) :
    { b with openFiles := a.openFiles, time := a.time } = a := by
  induction h with
  | refl => rfl
  | @expire k k' file opened state deadline time hf ht hs rest ih =>
    have := congrArg (fun x : KernelData => { x with openFiles := k.openFiles, time := k.time }) ih
    exact this

/-- An open-file description on a file, a tty or the outside survives timer expiries. -/
def StaticTarget (t : OpenTarget) : Prop :=
  (∃ inode, t = .file inode) ∨ (∃ tty, t = .tty tty) ∨ t = .external

theorem timers_static_lookup {a b : KernelData} (h : TimersExpired a b) {id : OpenFileId}
    {opened : OpenFile} (found : a.openFiles.openFiles.get? id = some opened)
    (static : StaticTarget opened.target) : b.openFiles.openFiles.get? id = some opened := by
  induction h with
  | refl => exact found
  | expire time hf ht hs rest ih =>
    exact ih (expiredKernel_static _ id opened found static _ _ _ _ time hf ht)

namespace KernelKept

variable {m m' : KernelData}

/-- A kernel field that neither the address spaces and backing store, nor the open files and
clock, nor a task's update determines is the entry's. -/
theorem field_eq {β : Type} (f : KernelData → β)
    (hf1 : ∀ (x : KernelData) s b, f { x with spaces := s, backing := b } = f x)
    (hf2 : ∀ (x : KernelData) o t, f { x with openFiles := o, time := t } = f x)
    (hf3 : ∀ (x : KernelData) t task, f (x.setTask t task) = f x)
    (h : KernelKept m m') : f m' = f m := by
  obtain ⟨t, task, ph, k, -, -, times, eq, _⟩ := h
  rw [← hf1 m' k.spaces k.backing, eq, ← hf2 k (m.setTask t { task with phase := ph }).openFiles
    (m.setTask t { task with phase := ph }).time, timers_rest times, hf3]

theorem current (h : KernelKept m m') : m'.current = m.current :=
  field_eq KernelData.current (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) h
theorem processes (h : KernelKept m m') : m'.processes = m.processes :=
  field_eq KernelData.processes (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) h
theorem fileTables (h : KernelKept m m') : m'.fileTables = m.fileTables :=
  field_eq KernelData.fileTables (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) h
theorem ttys (h : KernelKept m m') : m'.ttys = m.ttys :=
  field_eq KernelData.ttys (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) h
theorem pipes (h : KernelKept m m') : m'.pipes = m.pipes :=
  field_eq KernelData.pipes (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) h

/-- The tasks are the entry's with the current task in some phase. -/
theorem tasks (h : KernelKept m m') : ∃ t task phase, m.current = some t ∧ m.task? t = some task ∧
    m'.tasks = (m.setTask t { task with phase }).tasks := by
  obtain ⟨t, task, ph, k, cur, found, times, eq, _⟩ := h
  refine ⟨t, task, ph, cur, found, ?_⟩
  rw [← (TimersExpired.memory times).2.2.2]
  have e := congrArg KernelData.tasks eq
  exact e

/-- The current task is the entry's in some phase. -/
theorem currentTask (h : KernelKept m m') : ∃ task phase, m.currentTask? = some task ∧
    m'.currentTask? = some { task with phase } := by
  obtain ⟨t, task, ph, cur, found, tk⟩ := h.tasks
  refine ⟨task, ph, by simp only [KernelData.currentTask?, cur, Option.bind_some, found], ?_⟩
  simp only [KernelData.currentTask?, h.current, cur, Option.bind_some]
  change m'.tasks.get? t = _
  rw [tk]
  change (m.setTask t _).task? t = _
  rw [task?_setTask, ite_eq_left rfl]

theorem currentSpaceId (h : KernelKept m m') {before after : Task}
    (old : m.currentTask? = some before) (now : m'.currentTask? = some after) : after.space = before.space := by
  obtain ⟨t, phase, c, c'⟩ := h.currentTask
  obtain rfl := Option.some.inj (c.symm.trans old)
  obtain rfl := Option.some.inj (c'.symm.trans now)
  rfl

/-- Every non-current address-space entry is preserved, including absent entries. -/
theorem otherSpaces (h : KernelKept m m') {task : Task} (cur : m.currentTask? = some task)
    (sid : AddressSpaceId) (other : sid ≠ task.space) : m'.space? sid = m.space? sid := by
  obtain ⟨tid, t, _, _, sel, found, _, _, keep, _⟩ := h
  have e : m.currentTask? = some t := by simp [KernelData.currentTask?, sel, found]
  obtain rfl := Option.some.inj (e.symm.trans cur)
  exact keep sid other

theorem mappingOrigins (h : KernelKept m m') : MappingOrigins m m' := by
  obtain ⟨_,_,_,_,_,_,_,_,_,origin⟩ := h
  exact origin

theorem fileMappings (h : KernelKept m m') : FileMappingsKept m m' := by
  intro x mp pg found file
  obtain ⟨old,entry,origin⟩ := h.mappingOrigins x mp found (fun eq =>
    by have impossible : some pg = none := file.symm.trans (congrArg Prod.fst eq); cases impossible)
  exact ⟨old,entry,(congrArg Prod.fst origin).trans file⟩

/-- The current task's process is the entry's. -/
theorem currentProcess (h : KernelKept m m') : m'.currentProcess? = m.currentProcess? := by
  obtain ⟨task, ph, ht, ht'⟩ := h.currentTask
  unfold KernelData.currentProcess? KernelData.process?
  rw [ht, ht', h.processes]
  rfl

/-- The current task's file table is the entry's. -/
theorem currentFileTable (h : KernelKept m m') : m'.currentFileTable? = m.currentFileTable? := by
  obtain ⟨task, ph, ht, ht'⟩ := h.currentTask
  unfold KernelData.currentFileTable? KernelData.fileTable?
  rw [ht, ht', h.fileTables]
  rfl

/-- A task alone stays alone. -/
theorem taskAlone (h : KernelKept m m') {tid : Tid} (alone : TaskAlone m tid) : TaskAlone m' tid := by
  obtain ⟨t, task, ph, -, found, tk⟩ := h.tasks
  intro t' task' f'
  change m'.tasks.get? t' = some task' at f'
  rw [tk] at f'
  change (m.setTask t _).task? t' = some task' at f'
  rw [task?_setTask] at f'
  split at f'
  · rename_i e; subst e; exact alone _ _ found
  · exact alone t' task' f'

/-- Every description on a file, a tty or the outside is the entry's. -/
theorem openFile_static (h : KernelKept m m') {id : OpenFileId} {opened : OpenFile}
    (found : m.openFiles.openFiles.get? id = some opened) (static : StaticTarget opened.target) :
    m'.openFiles.openFiles.get? id = some opened := by
  obtain ⟨t, task, ph, k, -, -, times, eq, _⟩ := h
  have := congrArg KernelData.openFiles eq
  simp only at this
  rw [this]
  exact timers_static_lookup times found static

/-- No change, for kernel data with a current task. -/
theorem refl {t : Tid} {task : Task} (cur : m.current = some t) (found : m.task? t = some task) :
    KernelKept m m := by
  refine ⟨t, task, task.phase, m, cur, found, ?_, by cases m; rfl, fun _ _ => rfl, .of_mappings (fun _ => rfl)⟩
  change TimersExpired (m.setTask t task) m
  rw [setTask_of_found found]
  exact .refl _

/-- Kernel data whose current address space is present has a current task. -/
theorem refl_of_space (h : ∃ sp, m.currentSpace? = some sp) : KernelKept m m := by
  obtain ⟨sp, hsp⟩ := h
  unfold KernelData.currentSpace? KernelData.currentTask? at hsp
  cases hc : m.current with
  | none => rw [hc] at hsp; cases hsp
  | some t =>
    cases ht : m.task? t with
    | none => rw [hc, Option.bind_some, ht] at hsp; cases hsp
    | some task => exact refl hc ht

/-- A store (any change of the backing store) after keeps the fields. -/
theorem backing (h : KernelKept m m') (b : BackingStore) : KernelKept m { m' with backing := b } := by
  obtain ⟨t, task, ph, k, cur, found, times, eq, other⟩ := h
  exact ⟨t, task, ph, k, cur, found, times, by rw [← eq], other⟩

/-- An armed timer's expiry after keeps the fields. -/
theorem expiredKernel (h : KernelKept m m') {file : OpenFileId} {opened : OpenFile}
    {state : Timerfd.State} {deadline : Deadline} (time : TimeState)
    (hf : m'.openFiles.openFiles.get? file = some opened) (ht : opened.target = .timerfd state)
    (hd : state.timer = .armed deadline) :
    KernelKept m (LinuxUserProofs.VM.expiredKernel m' file state deadline time) := by
  obtain ⟨t, task, ph, k, cur, found, times, back, other⟩ := h
  have appendExpiry {a b : KernelData} (exp : TimersExpired a b)
      (hb : b.openFiles.openFiles.get? file = some opened) :
      TimersExpired a (LinuxUserProofs.VM.expiredKernel b file state deadline time) := by
    induction exp with
    | refl => exact .expire time hb ht hd (.refl _)
    | expire tm found target armed _ ih => exact .expire tm found target armed (ih hb)
  have eq := congrArg (fun k : KernelData => k.openFiles.openFiles.get? file) back
  refine ⟨t, task, ph, _, cur, found, appendExpiry times (eq.symm.trans hf), ?_, other⟩
  rw [← back]
  rfl

/-- Calls of the current task (`Musl.CallsKeptApart`) keep the fields. -/
theorem of_callsKeptApart {t : Tid} {w : List Range} (cur : m.current = some t)
    (h : Musl.CallsKeptApart m m' t id w) : KernelKept m m' := by
  have copy := h
  obtain ⟨⟨task, ph, k, found, times, back⟩, -⟩ := copy
  refine ⟨t, task, ph, k, cur, found, times, by rw [back], ?_,
    .of_mappings (fun x => by rw [h.space (fun _ => rfl)])⟩
  intro sid _
  have eq := congrArg (fun x : KernelData => x.space? sid) (timers_rest times)
  rw [back]; exact eq

end KernelKept

namespace HeapFrame

variable {c : HeapCall} {m m' : KernelData} {H' : HeapState} {depth : Nat}

theorem current (h : HeapFrame c m m' H' depth) : m'.current = m.current := h.kernel.current
theorem processes (h : HeapFrame c m m' H' depth) : m'.processes = m.processes := h.kernel.processes
theorem fileTables (h : HeapFrame c m m' H' depth) : m'.fileTables = m.fileTables := h.kernel.fileTables
theorem ttys (h : HeapFrame c m m' H' depth) : m'.ttys = m.ttys := h.kernel.ttys
theorem pipes (h : HeapFrame c m m' H' depth) : m'.pipes = m.pipes := h.kernel.pipes
theorem fileSystem (h : HeapFrame c m m' H' depth) : m'.fileSystem = m.fileSystem := h.files.1

/-- Every description on a file, a tty or the outside is the entry's. -/
theorem openFile_static (h : HeapFrame c m m' H' depth) {id : OpenFileId} {opened : OpenFile}
    (found : m.openFiles.openFiles.get? id = some opened) (static : StaticTarget opened.target) :
    m'.openFiles.openFiles.get? id = some opened := h.kernel.openFile_static found static

/-- The current task's file table is the entry's. -/
theorem currentFileTable (h : HeapFrame c m m' H' depth) : m'.currentFileTable? = m.currentFileTable? :=
  h.kernel.currentFileTable

/-- The current task is the entry's, in some phase. -/
theorem currentTask (h : HeapFrame c m m' H' depth) : ∃ task phase, m.currentTask? = some task ∧
    m'.currentTask? = some { task with phase } := h.kernel.currentTask

/-- A task alone stays alone. -/
theorem taskAlone (h : HeapFrame c m m' H' depth) {tid : Tid} (alone : TaskAlone m tid) : TaskAlone m' tid :=
  h.kernel.taskAlone alone

end HeapFrame

/-- **The common postcondition** at a return, for the new abstract heap `H'`. -/
structure HeapPost (c : HeapCall) (o : CFG.Output Value KernelData Reg.count) (H' : HeapState)
    (depth : Nat := stackScratch) (request : Option Nat := some (word c.call.args 7).toNat) : Prop where
  returns : c.call.Returns o
  inv : HeapInv c.E o.store H'
  inj : AllInjective o.store
  errno : ErrnoOk c.E o.store c.tp
  keep : BytesKept c.call.mem o.store c.keep
  frame : HeapFrame c c.call.mem o.store H' depth
  /-- The kernel facts are kept (R7). -/
  sys : HeapSys o.store
  /-- The image's data pages are the entry's (R7). -/
  dataBase : H'.dataBase = c.H.dataBase
  /-- The kept ranges (the checkpoint's mapping, the caller's buffers) are apart from the new
  heap's regions and still mapped, so the caller chains the next call's `keepApart` and
  `keepMapped` without re-deriving them from the frame. -/
  keepAfterAtLeastOne : ∀ k ∈ c.keep, (∀ r ∈ H'.regions, NumDisjoint (keepRange k) r.range) ∧ Readable o.store k.1 (max 1 k.2)
  /-- The direction flag is clear at the return (requested by B: `fopen`/`__fdopen`). -/
  df : o.values[22].get 1 = 0
  /-- Per-call page growth, including spent pages and the reusable slots of the two
  tokenizer classes. The caller can sum this field across successive allocations. -/
  charge : Budget.CallCharge request (word o.values 0) c.H H'
  /-- A zero-init return preserves the region inclusion needed to frame auxv for the next call. -/
  cold : ColdReturn c.H H'

/-- The numeric frame and read permission for the retained length. -/
theorem HeapPost.keepAfter {c o H' depth request} (post : HeapPost c o H' depth request) (k : Range) (hk : k ∈ c.keep) :
    (∀ r ∈ H'.regions, NumDisjoint k r.range) ∧ Readable o.store k.1 k.2 :=
  ⟨fun r hr => keepRange_apart ((post.keepAfterAtLeastOne k hk).1 r hr), (post.keepAfterAtLeastOne k hk).2.sub (Nat.le_refl _) (by omega)⟩

/-- A public heap call preserves each mapping outside its entry and return regions. -/
theorem HeapPost.mappingAt_of_offHeap {c o H' depth request} (post : HeapPost c o H' depth request)
    {x : Nat} (off : OffHeap c.H H' x) :
    (Memory.space o.store).mappingAt? x = (Memory.space c.call.mem).mappingAt? x :=
  post.frame.mappings x off

/-- The mapping at every address on page zero survives a public heap call. -/
theorem HeapPost.mappingAt_pageZero {c o H' depth request} (post : HeapPost c o H' depth request)
    (entry : HeapWF c.E c.H) {x : Nat} (low : x < BackingStore.pageSize) :
    (Memory.space o.store).mappingAt? x = (Memory.space c.call.mem).mappingAt? x := by
  apply post.mappingAt_of_offHeap
  intro r hr inside
  have floor := (List.mem_append.mp hr).elim (entry.regionsAboveZero r) (post.inv.1.regionsAboveZero r)
  exact (Nat.not_le_of_gt low) (Nat.le_trans floor inside.1)

/-- Public heap calls modify at most the selected task's address-space entry. -/
theorem HeapPost.otherSpaces {c o H' depth request} (post : HeapPost c o H' depth request) {task : Task}
    (cur : c.call.mem.currentTask? = some task) (sid : AddressSpaceId) (other : sid ≠ task.space) :
    o.store.space? sid = c.call.mem.space? sid := post.frame.kernel.otherSpaces cur sid other

/-- A loader state with only the current space ID retains that singleton domain. -/
theorem HeapPost.spaceDomain {c o H' depth request} (post : HeapPost c o H' depth request) {task : Task}
    (cur : c.call.mem.currentTask? = some task)
    (single : ∀ sid sp, c.call.mem.space? sid = some sp → sid = task.space)
    {sid sp} (found : o.store.space? sid = some sp) : sid = task.space := by
  apply Classical.byContradiction
  intro ne
  exact ne (single sid sp ((post.otherSpaces cur sid ne).symm.trans found))

/-- Every address space visible to the code-apart check is the returning task's space. -/
theorem HeapPost.currentSpace_of_lookup {c o H' depth request} (post : HeapPost c o H' depth request) {task : Task}
    (cur : c.call.mem.currentTask? = some task)
    (single : ∀ sid sp, c.call.mem.space? sid = some sp → sid = task.space)
    {sid sp} (found : o.store.space? sid = some sp) : o.store.currentSpace? = some sp := by
  obtain rfl := post.spaceDomain cur single found
  obtain ⟨t, phase, old, now⟩ := post.frame.kernel.currentTask
  obtain rfl := Option.some.inj (old.symm.trans cur)
  simpa only [KernelData.currentSpace?, now, Option.bind_some] using found

/-- The backing cells of a writable destination miss the code in every address
space after a heap call from a singleton domain. This is the VM predicate used by readv. -/
theorem HeapPost.codeApart {c o H' depth request} (post : HeapPost c o H' depth request) {task : Task}
    (cur : c.call.mem.currentTask? = some task)
    (single : ∀ sid sp, c.call.mem.space? sid = some sp → sid = task.space) {sp cm a n}
    (selected : o.store.currentSpace? = some sp) (write : Writable cm o.store a n) :
    CodeApart o.store cm sp a.toNat n := by
  intro sid other found byte member i hi cell dst
  have all := post.currentSpace_of_lookup cur single found
  obtain rfl := Option.some.inj (selected.symm.trans all)
  have view : Memory.space o.store = sp := by simp [Memory.space, selected]
  have dis := (write.2.2 byte member).symm i hi 0 (by decide) cell
  have same := dis (by simpa only [view, toNat_add_ofNat write.1 hi] using dst)
  have atByte : byte.1 + BitVec.ofNat 64 0 = byte.1 := BitVec.add_zero _
  rwa [view, atByte] at same

/-- Heap calls preserve the origin of each file mapping, including in released regions. -/
theorem HeapPost.fileMappings {c o H' depth request} (post : HeapPost c o H' depth request) :
    FileMappingsKept c.call.mem o.store := post.frame.kernel.fileMappings

/-- The output cannot introduce downward growth at any virtual address. -/
theorem HeapPost.growsDown {c o H' depth request} (post : HeapPost c o H' depth request)
    {x mp} (mapped : (Memory.space o.store).mappingAt? x = some mp) (grows : mp.growsDown=true) :
    ∃ old, (Memory.space c.call.mem).mappingAt? x = some old ∧ old.growsDown=true := by
  obtain ⟨old,entry,same⟩ := post.frame.kernel.mappingOrigins x mp mapped (fun eq =>
    Bool.noConfusion (grows.symm.trans (congrArg Prod.snd eq)))
  exact ⟨old,entry,(congrArg Prod.snd same).trans grows⟩

/-- A physical page backing a byte of an allocator region in this store. -/
def HeapPage (m : KernelData) (H : HeapState) (p : BackingStore.PageId) : Prop :=
  ∃ r ∈ H.regions, ∃ x, r.base.toNat ≤ x ∧ x < r.base.toNat+r.len ∧
    ∃ off, Memory.location (Memory.space m) x = some (p,off)

/-- Entry and return inode pages are disjoint from all old and new heap pages, including
a page whose mapping has been removed by free. -/
theorem HeapPost.filePageApart {c o H' depth request} (post : HeapPost c o H' depth request)
    (entry : HeapInv c.E c.call.mem c.H) {p}
    (heap : HeapPage c.call.mem c.H p ∨ HeapPage o.store H' p) :
    p ∉ c.call.mem.fileSystem.pages ∧ p ∉ o.store.fileSystem.pages := by
  have files := post.frame.files.1
  rw [files]
  suffices off : p ∉ c.call.mem.fileSystem.pages from ⟨off,off⟩
  rcases heap with ⟨r,hr,x,lo,hi,j,cell⟩ | ⟨r,hr,x,lo,hi,j,cell⟩
  · exact entry.2.2.noFile r hr x lo hi p j cell
  · rw [←files]; exact post.inv.2.2.noFile r hr x lo hi p j cell

/-- Freeing the last live allocation keeps a previously initialized allocator initialized. -/
theorem HeapPost.free_initDone {c o H'} (post : HeapPost c o H' freeScratch none)
    (init : c.H.ctx.initDone ≠ 0) : H'.ctx.initDone ≠ 0 := fun z => init (post.cold z).1

/-- A checkpoint with no mappings on entry still has none when the heap call returns. -/
theorem HeapPost.fileFresh {c o H' depth request} (post : HeapPost c o H' depth request) {file : FileId}
    (fresh : ∀ x mp pg, (Memory.space c.call.mem).mappingAt? x = some mp →
      mp.kind.filePage? = some pg → pg.file ≠ file) :
    ∀ x mp pg, (Memory.space o.store).mappingAt? x = some mp →
      mp.kind.filePage? = some pg → pg.file ≠ file := by
  intro x mp pg mapped page
  obtain ⟨old, entry, atPage⟩ := post.fileMappings x mp pg mapped page
  exact fresh x old pg entry atPage

/-- A new live allocation `(p, n)`: nonzero, writable and readable. -/
def NewAlloc (E : HeapEnv) (m : KernelData) (H H' : HeapState) (p : BitVec 64) (n : Nat) : Prop :=
  p ≠ 0 ∧ H'.allocs = (p, n) :: H.allocs ∧ Readable m p n ∧ Writable E.code m p n

/-- **`malloc(n)`** (`__libc_malloc_impl`, RDI = `n`). -/
def mallocSpec (Rule : KernelState × Decision → Prop) : CallsSpec where
  Ctx := HeapCall
  pre c args m := HeapPre c args m ∧ HeapRuleAt c.call.mem.current Rule
  post c o rs := HeapTrace c.call.mem.current Rule rs ∧ ∃ H', HeapPost c o H' ∧
    BytesKept c.call.mem o.store c.H.allocs ∧
    ((word o.values 0 = 0 ∧ H'.allocs = c.H.allocs) ∨
      NewAlloc c.E o.store c.H H' (word o.values 0) (word c.call.args 7).toNat)

/-- **`calloc(nmemb, size)`** (RDI = `nmemb`, RSI = `size`): `malloc(nmemb * size)` after the
overflow check. -/
def callocSpec (Rule : KernelState × Decision → Prop) : CallsSpec where
  Ctx := HeapCall
  pre c args m := HeapPre c args m callocScratch
      (some ((word c.call.args 7).toNat * (word c.call.args 6).toNat)) ∧ HeapRuleAt c.call.mem.current Rule
  post c o rs := HeapTrace c.call.mem.current Rule rs ∧ ∃ H',
    HeapPost c o H' callocScratch (some ((word c.call.args 7).toNat * (word c.call.args 6).toNat)) ∧
    BytesKept c.call.mem o.store c.H.allocs ∧
    ((word o.values 0 = 0 ∧ H'.allocs = c.H.allocs) ∨
      ((word c.call.args 7).toNat * (word c.call.args 6).toNat < 2 ^ 64 ∧
        NewAlloc c.E o.store c.H H' (word o.values 0)
          ((word c.call.args 7).toNat * (word c.call.args 6).toNat)))

/-- **`free(p)`** (`__libc_free`, RDI = `p`): `p` is 0 or a live allocation. -/
def freeSpec (Rule : KernelState × Decision → Prop) : CallsSpec where
  Ctx := HeapCall
  pre c args m := HeapPre c args m freeScratch none ∧
    (word args 7 = 0 ∨ ∃ n, (word args 7, n) ∈ c.H.allocs) ∧ HeapRuleAt c.call.mem.current Rule
  post c o rs := HeapTrace c.call.mem.current Rule rs ∧ ∃ H', HeapPost c o H' freeScratch none ∧
    H'.allocs = c.H.allocs.filter (·.1 != word c.call.args 7) ∧
    BytesKept c.call.mem o.store H'.allocs

/-- The release obligations of  for an image `img` holding the heap functions. -/
structure HeapContracts (img : Image KernelData) (Rule : KernelState × Decision → Prop) : Prop where
  malloc : SatisfiesCalls img "__libc_malloc_impl" (mallocSpec Rule)
  calloc : SatisfiesCalls img "calloc" (callocSpec Rule)
  free : SatisfiesCalls img "__libc_free" (freeSpec Rule)

end ProvableZdr.Mallocng
