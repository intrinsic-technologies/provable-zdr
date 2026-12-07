import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointClosure
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHistory
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFileMalloc
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointMapExit
import ProvableZdr.Llama2c.ReadCheckpoint.Frame.Basic
import ProvableZdr.Llama2c.Musl.Stdio.FopenFcloseHandoff
import ProvableZdr.Llama2c.Main.Exit.FatalFileTable
import ProvableZdr.Llama2c.Calls.Window
import ProvableZdr.Llama2c.Musl.Stdio.ExitFileWindows
import ProvableZdr.Llama2c.Musl.Stdio.PipeInv
import ProvableZdr.Llama2c.ReadCheckpoint.ReopenDescriptor
import ProvableZdr.Mallocng.ScratchDepth.FreePost
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFileOwner

/-! # Checkpoint-read row: reader frame and per-call obligations

This module fixes the interface between the `read_checkpoint` chain
(`CheckpointReadInputs`, which plays every block and call from `b0` to
`memory_map_weights`) and the facts that the chain cannot produce by itself.
It replaces two kinds of field of `CheckpointReadHandoffs`:

* `fopenHandoff`, `fcloseHandoff`, `noHeap`: a whole `ScopedFileCallHandoff`
  contains a `quiet` clause asking for an `ExpiryContinuation` to the `.weights`
  cut, i.e. the rest of the row. That clause can only be built inside the chain,
  from the walk rank and the chain's own resume, as `playNoHeapCall` already does.
  `NoHeapObligations` also quantifies over every walk of the 25-function closure
  without the call's precondition, so it cannot be proved locally. The chain now
  asks, for each of its seven calls, only the per-call physical obligations
  `CallObligations`, stated at that call's entry and under its `S.pre`.
* `mapperCut`: building `Here carry l .weights` needs the `.checkpoint` cut state,
  main's frame, the heap and the stdio state, none of which the chain carried.
  `ReaderFrame` carries exactly those facts from the `fopen` entry to the mapper
  entry; `checkpointMapperCut` builds the `.weights` cut from it.

The obligation types below parameterize the reader chain. Their proofs are in
`ProvableZdr.Llama2c.Parts.Checkpoint`.
-/

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.Musl.Stdio
open ProvableZdr.Llama2c.Musl.Stdio.Interior
open ProvableZdr.Llama2c.Calls
open ProvableZdr.Llama2c.ReadCheckpoint
open ProvableZdr.Llama2c.ReadCheckpoint.FileReader
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointClosure

/-! ## 1. Definitions -/

/-- The physical invariant threaded by the chain. Definitionally equal to
    `CheckpointReadInputs.CheckpointPhysical`. -/
abbrev ReaderPhysical (l : Launch) : KernelState → Prop :=
  fun s => Spec.Llama2c.Safe l.initial s l.tid l.ports ∧ PipeFrame l s

/-- `read_checkpoint`'s entry RSP at the `.checkpoint` cut (`base - 24` in main's
    coordinates; the builder's return word `0x4021c8` sits here). -/
def readerSp (l : Launch) (ds0 : List Decision) : BitVec 64 :=
  reg (atPrefix l ds0) .rsp

/-- The store at the `fopen` entry: the six pushes, the RDX spill and the
    return word (`Plan.entryStore` of the reader's entry call). -/
def readerEntryStore (l : Launch) (ds0 : List Decision) : KernelData :=
  entryStore (checkpointReaderCall (atPrefix l ds0))

/-- The top of the launch stack, as in `heapEnv`'s last foreign range. -/
noncomputable def readerStackTop (l : Launch) : Nat :=
  (Loader.layout l.ok.loaded.choose input l.launch l.ok.loaded.choose_spec.choose).top

/-- Addresses the reader never writes after its prologue: the six saved
    registers and everything above them up to the stack top (the builder's
    frame, main's frame, argv and the environment), except the transformer
    struct `[sp0 + 104, sp0 + 392)` that `read_checkpoint` fills in. -/
def ReaderProtected (l : Launch) (ds0 : List Decision) (a : BitVec 64) : Prop :=
  (readerSp l ds0 - 48).toNat ≤ a.toNat ∧ a.toNat < readerStackTop l ∧
    ¬ ((readerSp l ds0 + 104).toNat ≤ a.toNat ∧ a.toNat < (readerSp l ds0 + 392).toNat)

/-- Every protected byte mapped at the `fopen` entry keeps its mapping and value. -/
def ReaderKept (l : Launch) (ds0 : List Decision) (k : KernelData) : Prop :=
  ∀ a : BitVec 64, ReaderProtected l ds0 a →
    (Memory.space (readerEntryStore l ds0)).mappingAt? a.toNat ≠ none →
    (Memory.space k).mappingAt? a.toNat = (Memory.space (readerEntryStore l ds0)).mappingAt? a.toNat ∧
      memByte k a = memByte (readerEntryStore l ds0) a

/-- Where the reader is between its calls. -/
inductive ReaderPhase where
  /-- From the `fopen` entry until `fopen` returns. -/
  | start
  /-- The checkpoint FILE `fp` with heap `H` is open: from the `fopen` return to
      the `fclose` entry. -/
  | fileOpen (fp : BitVec 64) (H : Mallocng.HeapState)
  /-- `fopen` returned NULL (the `b25` diagnostic): no FILE is open. -/
  | failedOpen
  /-- After `fclose`, before the raw `open` returns. -/
  | closed
  /-- The raw model descriptor 3 is open, before `__mmap`. -/
  | reopened
  /-- After `__mmap`, to the mapper entry (or the `b27` diagnostic). -/
  | mapped

/-- Heap, stdio, descriptor and exit-table facts of each phase. While the
    checkpoint FILE is open it is the only FILE on musl's list; its own read
    window is not consumed after a full `fread`, so that phase carries the
    stdio invariant and the static windows instead of `ExitFileTable`. -/
def ReaderFiles (l : Launch) (H0 : Mallocng.HeapState) : ReaderPhase → List Decision → KernelState → Prop
  | .start, ds, s => HeapAt l ds H0 ∧ Concrete.StdioInv l s H0 ∧
      Llama2c.Main.Exit.ExitFileTable [] s.external ∧
      CallLegs.OrdinaryTravel.NoEntry l [] ds ∧
      ∃ t, s.external.currentFileTable? = some t ∧ ∀ fd, 3 ≤ fd → t.descriptors.get? fd = none
  | .fileOpen fp H, ds, s => ∃ p : FileMalloc l, p.J = H ∧ B16CloseSite l p ∧ HeapAt l ds H ∧
      BudgetAt l .weights H ∧
      word p.mid.values 0 = fp ∧ fp ≠ 0 ∧ Musl.Stdio.DescriptorIs s.external 3 (.file l.ports.model) ∧
      Musl.Stdio.PipeStdioInv l (Musl.Stdio.FileHeap.owns H) [⟨fp, .checkpoint⟩] s ∧
      Musl.Stdio.ExitFile.consumed s.external Musl.Stdio.stdin ∧
      Musl.Stdio.ExitFile.drained s.external Musl.Stdio.stdout ∧
      ((field s.external Musl.Stdio.stdin 0 32 &&& 16) ≠ 0 → Spec.Llama2c.pipeBytes s l.ports.source = []) ∧
      memLoad s.external 0x416fd8 64 = 0x40ef2c ∧
      ∃ t, s.external.currentFileTable? = some t ∧ ∀ fd, 4 ≤ fd → t.descriptors.get? fd = none
  | .failedOpen, _, s => Llama2c.Main.Exit.ExitFileTable [] s.external
  | .closed, ds, s => ∃ H, HeapAt l ds H ∧ (BudgetAt l .weights H ∧ H.ctx.initDone ≠ 0) ∧ Concrete.StdioInv l s H ∧
      Llama2c.Main.Exit.ExitFileTable [] s.external ∧
      ∃ t, s.external.currentFileTable? = some t ∧ ∀ fd, 3 ≤ fd → t.descriptors.get? fd = none
  | .reopened, ds, s => ∃ H, HeapAt l ds H ∧ (BudgetAt l .weights H ∧ H.ctx.initDone ≠ 0) ∧ Concrete.StdioInv l s H ∧
      Llama2c.Main.Exit.ExitFileTable [] s.external ∧
      Musl.Stdio.DescriptorIs s.external 3 (.file l.ports.model) ∧ InodesUnmapped s.external ∧
      ∃ t, s.external.currentFileTable? = some t ∧ ∀ fd, 4 ≤ fd → t.descriptors.get? fd = none
  | .mapped, ds, s => ∃ H, HeapAt l ds H ∧ (BudgetAt l .weights H ∧ H.ctx.initDone ≠ 0) ∧ Concrete.StdioInv l s H ∧
      Llama2c.Main.Exit.ExitFileTable [] s.external ∧
      Musl.Stdio.DescriptorIs s.external 3 (.file l.ports.model) ∧
      ∃ t, s.external.currentFileTable? = some t ∧ ∀ fd, 4 ≤ fd → t.descriptors.get? fd = none

/-- Static and stack facts every diagnostic exit (`b24`, `b25`, `b27`, `b29`)
    needs, in terms of the reader's entry RSP `sp0`: inside a block the RSP is
    `sp0 - 88`, so the push slot of a call is `sp0 - 96`. -/
structure ReaderStatics (l : Launch) (ds0 : List Decision) (s : KernelState) : Prop where
  stderrPtr : Readable s.external 0x416fc0 8 ∧ memLoad s.external 0x416fc0 64 = Musl.Stdio.stderr
  errnoWrite : Writable Llama2c.Img.code s.external 0x4180ac 4
  tls : Readable s.external 0x418078 8 ∧ memLoad s.external 0x418078 64 = 0x418078
  noOutput : NoOutputYet l s
  rodata : Mallocng.RodataAtLaunch s.external
  zero : (Memory.space s.external).mappingAt? 0 = none
  mainWindow : Llama2c.Calls.Window s.external (readerSp l ds0 + 24 + 968) 32712 56
  floor : 0x419000 + 2304 ≤ (readerSp l ds0).toNat
  align : (readerSp l ds0).toNat % 16 = 8
  top : (readerSp l ds0).toNat ≤ LinuxUser.AddressSpace.userAddressLimit

/-- The reader's call window sits 1088 bytes below the top of main's window. -/
theorem ReaderStatics.window {l ds0 s} (st : ReaderStatics l ds0 s) :
    ∃ above, Llama2c.Calls.Window s.external (readerSp l ds0 - 96) 2208 above ∧ 8 ≤ above := by
  have lower := st.mainWindow.lower (d := 1088) (by decide)
  rw [show readerSp l ds0 + 24 + 968 - BitVec.ofNat 64 1088 = readerSp l ds0 - 96 by bv_omega] at lower
  exact ⟨1144, lower.shrink (by decide) (by decide), by decide⟩

/-- After a successful fopen, all allocating receipts on the prefix cover the
    same FILE malloc decision. The start phase already records the absence of
    heap entries, and a failed fopen proceeds directly to a diagnostic. -/
def ReaderAllocations (l : Launch) (ds : List Decision) : ReaderPhase → Prop
  | .start | .failedOpen => True
  | .fileOpen .. | .closed | .reopened | .mapped => ∃ issued, CheckpointAllocations l ds issued

/-- The reader frame: the `.checkpoint` cut it started from, the protected
    stack, the heap/stdio/descriptor phase, and the six saved registers. It holds
    at every chain point of `read_checkpoint` (block starts and call entries and
    returns) from the `fopen` entry on. -/
structure ReaderFrame (l : Launch) (ds0 : List Decision) (H0 : Mallocng.HeapState)
    (ph : ReaderPhase) (ds : List Decision) (s : KernelState) : Prop where
  ex0 : (Ladder.trace P l.initial ds0).ending = .exhausted
  cut0 : CutState l .checkpoint ds0 H0
  here0 : Here Concrete.carry l .checkpoint (atPrefix l ds0)
  prefix_ : ds0 <+: ds
  ex : (Ladder.trace P l.initial ds).ending = .exhausted
  at_ : atPrefix l ds = s
  outside : CallLegs.OrdinaryTravel.OutsideHeap l ds
  kept : ReaderKept l ds0 s.external
  files : ReaderFiles l H0 ph ds s
  statics : ReaderStatics l ds0 s
  kernel : KernelFacts l s
  physical : ReaderPhysical l s
  allocations : ReaderAllocations l ds ph

/-- The six launch ranges still occupy their pages immediately before the file mmap. -/
theorem ReaderFrame.checkpointMmapForeign {l ds0 H0 ds s} (frame : ReaderFrame l ds0 H0 .reopened ds s) :
    Mallocng.RangesMapped s.external (heapEnv l).foreign := by
  obtain ⟨H, heap, _⟩ := frame.files
  exact frame.at_ ▸ heap.inv.2.2.foreignMapped

/-- Main's original read/write permissions at a reached reader state, in mapper coordinates. -/
theorem ReaderFrame.checkpointMainWindow {l ds0 H0 ph ds s} (frame : ReaderFrame l ds0 H0 ph ds s) :
    Llama2c.Calls.Window s.external (readerSp l ds0 + 992) 32712 56 := by
  rw [show readerSp l ds0 + 992 = readerSp l ds0 + 24 + 968 by bv_omega]
  exact frame.statics.mainWindow

theorem ReaderFrame.allocationsAfterNoEntry {l ds0 H0 ph ds s ds'}
    (frame : ReaderFrame l ds0 H0 ph ds s) (span : ds <+: ds')
    (none : OrdinaryTravel.NoEntry l ds ds') : ReaderAllocations l ds' ph := by
  obtain ⟨turns, rfl⟩ := span
  have gap := OrdinaryTravel.noReturn none frame.outside.noCrossing
  cases ph <;> first
    | exact True.intro
    | obtain ⟨issued, paid⟩ := frame.allocations
      exact ⟨issued, paid.travel gap⟩

/-- The universal premise of the mapper cut, at the very prefix of its frame. -/
theorem ReaderFrame.mapperReceipts {l ds0 H0 ds s} (frame : ReaderFrame l ds0 H0 .mapped ds s) :
    Llama2c.Main.BuildTokenizerSampler.ReceiptPagesAt l ds (Mallocng.Budget.need 1264) :=
  let ⟨_, paid⟩ := frame.allocations
  checkpointReceiptBound paid

/-- Reader facts carried beside `ReaderFrame` from the `fopen` entry to the raw
    `open` at `b17` (and the `b25` diagnostic). They are a separate structure, so
    `ReaderFrame`, `ReaderFiles`, `ReaderProtected` and `ReaderKept`, and the
    proofs built on them, stay unchanged.
    * The checkpoint path word at the reader's entry `rdi` (`"/m\0"`): still
      readable and unchanged since `ds0`, with its pathname bytes.
      `ReaderProtected` stops at `readerStackTop`, and `CheckpointSlot.modelPath`
      only places the path between main's frame top `sp0 + 992` and
      `userAddressLimit`, so `ReaderKept` does not cover it.
    * No file page is mapped (`InodesUnmapped`, `CheckpointSlot.inodesUnmapped`
      at the cut), which `.reopened` requires after the raw `open`. -/
structure ReaderExtra (l : Launch) (ds0 : List Decision) (k : KernelData) : Prop where
  pathRead : Readable k (reg (atPrefix l ds0) .rdi) 8
  pathLoad : memLoad k (reg (atPrefix l ds0) .rdi) 64 =
    memLoad (atPrefix l ds0).external (reg (atPrefix l ds0) .rdi) 64
  pathBytes : PathBytes (Memory.space k) k.backing (reg (atPrefix l ds0) .rdi) false
  unmapped : InodesUnmapped k

/-- The checkpoint path word is apart from every heap region of `H`, as
    `CheckpointSlot.modelPath` (`ParsedPath`) has it for the heap at the cut. While
    the FILE is open (`.fileOpen fp H`) the heap is the one after the FILE malloc,
    whose regions `ParsedPath` does not cover. It is carried beside `ReaderFrame`
    for that phase, from the `fopen` return (`afterFopenPathApartType`) to the
    `fclose` entry, for `ReaderExtra` across `fread`, `fseek` and `fclose`. -/
def ReaderPathApart (l : Launch) (ds0 : List Decision) (H : Mallocng.HeapState) : Prop :=
  ∀ r ∈ H.regions.map Mallocng.Region.range, Llama2c.NumDisjoint (reg (atPrefix l ds0) .rdi, 8) r

/-- Main's two prompt sentinel bytes (`MainLocalsMem.sentinels` with main's
    base `sp0 + 24`, i.e. `sp0 - 1705` and `sp0 - 1193`) are still zero. They lie
    below `ReaderKept`'s lower bound `sp0 - 48`, inside the callees' stack
    window, so they are carried separately from the `fopen` entry
    (`CheckpointSlot.locals`) to the mapper entry (`WeightsSlot`). -/
structure ReaderSentinels (l : Launch) (ds0 : List Decision) (k : KernelData) : Prop where
  first : memLoad k ((readerSp l ds0 + 24) - 1729) 8 = 0
  second : memLoad k ((readerSp l ds0 + 24) - 1217) 8 = 0

/-- The per-call physical obligations the chain needs to play one library call
    `S` entered at `x` (prefix `ds`, return stack `outer`). The chain threads the
    walk rank, so `stepInv`, `pipes` and `observeOther` may use it. The `quiet`
    clause and the handoff itself are built by the chain from the rank and its
    resume, as in `playNoHeapCall`. -/
structure CallObligations (l : Launch) (S : CallsSpec false) (c : S.Ctx)
    (ds : List Decision) (x : LinuxUserProofs.VM.State image)
    (outer : List (Frame KernelData)) : Prop where
  stepInv : ∀ {p y z d k acc},
    AllocatorInterior l instrs ds x outer (ds ++ p) y →
    NativeReplies l ds (ds ++ p) acc → ScopedRank l S c outer k acc y →
    ReaderPhysical l y.machine → KernelFacts l y.machine →
    -- At the callee's final `RET` the return into `outer` succeeds (the chain
    -- has this from its resume, `Thread.ret image outer out = .next _`).
    (∀ {t out}, Running y l.tid t → ReturnThread image outer out t →
      ∃ v, Thread.ret image outer out = .next v) →
    (linuxUserVM image instrs.knows).step y d = .next z [] →
    ReaderPhysical l z.machine ∧ KernelFacts l z.machine
  pipes : ∀ {p y k acc},
    AllocatorInterior l instrs ds x outer (ds ++ p) y →
    NativeReplies l ds (ds ++ p) acc → ScopedRank l S c outer k acc y →
    ReaderPhysical l y.machine → KernelFacts l y.machine →
    PipeRow l y.machine
  observeOther : ∀ {p y z d k acc},
    AllocatorInterior l instrs ds x outer (ds ++ p) y →
    NativeReplies l ds (ds ++ p) acc → ScopedRank l S c outer k acc y →
    ReaderPhysical l y.machine → KernelFacts l y.machine →
    ¬ PipeReplyAt l y.machine d →
    (linuxUserVM image instrs.knows).step y d = .next z [] →
    Observed l y.machine d
  replyArmed : ∀ {p y z a k acc},
    AllocatorInterior l instrs ds x outer (ds ++ p) y →
    NativeReplies l ds (ds ++ p) acc → ScopedRank l S c outer k acc y →
    ReaderPhysical l y.machine → KernelFacts l y.machine →
    (linuxUserVM image instrs.knows).step y (.reply a) = .next z [] →
    Observed l y.machine (.reply a) →
    armedCount z.machine.external ≤ armedCount y.machine.external
  notStop : ∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y →
    ¬ Here Concrete.carry l .weights y.machine
  interior : ∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y →
    SiteFacts l (ds ++ p)
  retOutside : ∀ {p z u out}, AllocatorInterior l instrs ds x outer (ds ++ p) z →
    Running z l.tid u → ReturnThread image outer out u →
    CallLegs.OrdinaryTravel.OutsideHeap l (ds ++ p) ∧ ¬ CallLegs.OrdinaryTravel.HeapEntry l (ds ++ p)
  /-- A pending `read`/`readv` inside the call names an open descriptor. -/
  reads : ∀ {p y k acc},
    AllocatorInterior l instrs ds x outer (ds ++ p) y →
    NativeReplies l ds (ds ++ p) acc → ScopedRank l S c outer k acc y →
    ReaderPhysical l y.machine → KernelFacts l y.machine →
    PendingReadOpen y.machine l.tid
  /-- A pending call inside the call meets the completed-call rules. -/
  calls : ∀ {p y k acc},
    AllocatorInterior l instrs ds x outer (ds ++ p) y →
    NativeReplies l ds (ds ++ p) acc → ScopedRank l S c outer k acc y →
    ReaderPhysical l y.machine → KernelFacts l y.machine →
    PendingCallAllowed y.machine l.tid

/-- The entry facts shared by every call obligation: the chain has all of
    them at each call. -/
structure CallEntry (l : Launch) (f : Sym) (v : Regs) (ds : List Decision)
    (x : LinuxUserProofs.VM.State image) (t : Thread KernelData)
    (outer : List (Frame KernelData)) : Prop where
  enter : Thread.enterFn image f v x.machine.external outer = some t
  ex : (Ladder.trace P l.initial ds).ending = .exhausted
  at_ : atPrefix l ds = x.machine
  agrees : Agrees instrs.lifting x
  running : Running x l.tid t
  only : OnlyTask x.machine l.tid
  physical : ReaderPhysical l x.machine
  kernel : KernelFacts l x.machine

/-- The callee-entry registers at every reader call site: the caller's RSP in a
    `read_checkpoint` block is `sp0 - 88`, so the callee is entered at `sp0 - 96`,
    and the FS base is the static TLS block. -/
structure ReaderCallEntry (l : Launch) (ds0 : List Decision) (v : Regs) : Prop where
  rsp : word v 4 = readerSp l ds0 - 96
  fs : word v 53 = 0x418078

/-- The registers at the start of a `read_checkpoint` diagnostic block
    (`b24`, `b25`, `b27`, `b29`): RSP is `sp0 - 88` inside every block, and the FS
    base is the static TLS block. -/
structure ReaderBlockEntry (l : Launch) (ds0 : List Decision) (v : Regs) : Prop where
  rsp : word v 4 = readerSp l ds0 - 88
  fs : word v 53 = 0x418078

/-- The `fclose` context the reader passes at `b16` (`checkpointFileContextWith`). -/
structure ReaderFcloseContext (l : Launch) (ds0 : List Decision) (fp : BitVec 64)
    (H : Mallocng.HeapState) (a : Fclose.Context) : Prop where
  rsp : a.caller.rsp = readerSp l ds0 - 96
  kind : a.kind = .checkpoint
  inode : a.inode = l.ports.model
  file : Fclose.fp a.caller = fp
  env : a.E = heapEnv l
  heap : a.H = H
  tp : a.tp = 0x418078
  previous : a.previous = 0
  next : a.next = 0
  head : a.head = fp

/-- The `fopen` context the reader passes at `b0`, up to expired timers. -/
def ReaderFopenContext (l : Launch) (ds0 : List Decision) (H0 : Mallocng.HeapState)
    (a : Fopen.Context) : Prop :=
  ∃ k0, TimersExpired (atPrefix l ds0).external k0 ∧
    a = checkpointFopenContext l H0 { checkpointReaderCall (atPrefix l ds0) with mem := k0 }
      (reg (atPrefix l ds0) .rdi)

/-- The final `RET` of a call, as the chain's resume sees it: the interior
    state `z` before it, its log, and the post-RET state `y` at `ds'`. -/
def ReaderRet (l : Launch) (ds : List Decision) (x : LinuxUserProofs.VM.State image)
    (outer : List (Frame KernelData)) (o : Fdopen.Out) (ds' : List Decision)
    (y : LinuxUserProofs.VM.State image) : Prop :=
  ∃ (pd : List Decision) (z : LinuxUserProofs.VM.State image) (u : Thread KernelData)
    (i : StepInputs) (rs : List (KernelState × Decision)),
    AllocatorInterior l instrs ds x outer (ds ++ pd) z ∧
    NativeReplies l ds (ds ++ pd) rs ∧
    Running z l.tid u ∧ ReturnThread image outer o u ∧
    (linuxUserVM image instrs.knows).step z (.run i) = .next y [] ∧
    ds' = (ds ++ pd) ++ [.run i]

/-- The actual contract precondition of a FILE call on the reader's FILE (`rdi`):
    `fseek`, `ftell` or `fclose`. It pins the FILE's validity, its callbacks
    and the call's stack Interior.layout, so a write through a FILE callback (e.g.
    `sn_write`'s memcpy in `__fseeko_unlocked`) cannot reach the saved unlock
    flag. -/
inductive FileCallPre (l : Launch) : Sym → Regs → KernelData → Prop where
  | fseek {a : Fseek.Activation} {v : Regs} {k : KernelData}
      (args : a.caller.args = v) (pre : fseekSpec.pre a v k) : FileCallPre l "fseek" v k
  | ftell {a : Ftell.Activation} {v : Regs} {k : KernelData}
      (args : a.caller.args = v) (pre : ftellSpec.pre a v k) : FileCallPre l "ftell" v k
  | fclose {a : Fclose.Context} {v : Regs} {k : KernelData}
      (pre : (Fclose.Timer.spec l.tid).pre a v k) : FileCallPre l "fclose" v k

/-- No interior state of the reader's `fseek`, `ftell` or `fclose` call runs
    `__lockfile` or `__unlockfile`: the FILE (`rdi`) has lock word `-1`, so
    `FLOCK` skips the call, and the call's own precondition (`FileCallPre`)
    keeps the saved unlock flag from being overwritten.

    `fread` is not covered: its FILE is `rcx`, and whether it unlocks depends on
    a flag in its own stack window that `memcpy` and `__stdio_read` must not
    overwrite. Those facts are part of `freadSpec.pre` (`Entry.lock`,
    `Layout.distinct`, `RefillRoom.apart` and the `__stdio_read` footprint), so
    `checkpointFreadObligationsType` proves its lock skip from `pre`. `fopen`
    (`rdi` is the pathname) is `checkpointFopenNoLockfileType`. -/
abbrev checkpointNoLockfileType (l : Launch) : Prop :=
  ∀ {f : Sym} {v : Regs} {ds : List Decision} {x : LinuxUserProofs.VM.State image}
    {t : Thread KernelData} {outer : List (Frame KernelData)} {fp : BitVec 64},
    f ∈ (["fseek", "ftell", "fclose"] : List Sym) →
    word v 7 = fp →
    field x.machine.external fp 140 32 = -1 →
    Llama2c.NumDisjoint (fp, Musl.Stdio.fileBytes) (word v 4 - 256, 256) →
    CallEntry l f v ds x t outer →
    FileCallPre l f v x.machine.external →
    ∀ {p y u}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Running y l.tid u →
      u.fn ≠ "__lockfile" ∧ u.fn ≠ "__unlockfile"

/-- No interior state of the reader's `fopen` (its direct-call closure: `open`,
    `__fdopen`, the FILE `malloc`, `__ofl_add`) runs `__lockfile` or
    `__unlockfile`. -/
abbrev checkpointFopenNoLockfileType (l : Launch) : Prop :=
  ∀ {a : Fopen.Context} {v : Regs} {ds : List Decision} {x : LinuxUserProofs.VM.State image}
    {t : Thread KernelData} {outer : List (Frame KernelData)},
    (Fopen.timerSpec l.tid).pre a v x.machine.external →
    CallEntry l "fopen" v ds x t outer →
    ∀ {p y u}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Running y l.tid u →
      u.fn ≠ "__lockfile" ∧ u.fn ≠ "__unlockfile"

/-! ## 2. Per-call obligations (one task each) -/

/-- `fopen` at `b0`: the FILE malloc interior is the only heap call so far. -/
abbrev checkpointFopenObligationsType (l : Launch) : Prop :=
  ∀ {ds0 H0} {a : Fopen.Context} {v : Regs} {ds : List Decision}
    {x : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    (frame : ReaderFrame l ds0 H0 .start ds x.machine)
    (pre : (Fopen.timerSpec l.tid).pre a v x.machine.external)
    (context : ReaderFopenContext l ds0 H0 a)
    (regs : ReaderCallEntry l ds0 v)
    (noLock : checkpointFopenNoLockfileType l)
    (entry : CallEntry l "fopen" v ds x t outer),
    CallObligations l (Fopen.timerSpec l.tid) a ds x outer

/-- `fclose` at `b16`: frees the checkpoint FILE. -/
abbrev checkpointFcloseObligationsType (l : Launch) : Prop :=
  ∀ {ds0 H0} {fp : BitVec 64} {H : Mallocng.HeapState} {a : Fclose.Context} {v : Regs}
    {ds : List Decision}
    {x : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    (frame : ReaderFrame l ds0 H0 (.fileOpen fp H) ds x.machine)
    (pre : (Fclose.Timer.spec l.tid).pre a v x.machine.external)
    (context : ReaderFcloseContext l ds0 fp H a)
    (hE : a.E = heapEnv l)
    (regs : ReaderCallEntry l ds0 v)
    (noLock : checkpointNoLockfileType l)
    (entry : CallEntry l "fclose" v ds x t outer),
    CallObligations l (Fclose.Timer.spec l.tid) a ds x outer

/-- Each `fread` (`b2`, `b5`, `b8`, `b10`, `b12`) on the open checkpoint FILE.
    It does not take `checkpointNoLockfileType`, which excludes `fread`: `pre`
    holds the lock word `-1` of `Fread.fp c` (`rcx`), the separation of the
    unlock flag `Fread.flag c` from the destination and the FILE fields, and the
    `__stdio_read` footprint apart from it, which give the lock skip. -/
abbrev checkpointFreadObligationsType (l : Launch) : Prop :=
  ∀ {ds0 H0} {fp : BitVec 64} {H : Mallocng.HeapState} {c : Call} {v : Regs} {ds : List Decision}
    {x : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    (frame : ReaderFrame l ds0 H0 (.fileOpen fp H) ds x.machine)
    (pre : freadSpec.pre c v x.machine.external)
    (file : Fread.fp c = fp)
    (args : c.args = v)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "fread" v ds x t outer),
    CallObligations l freadSpec c ds x outer

/-- `fseek` at `b13`. -/
abbrev checkpointFseekObligationsType (l : Launch) : Prop :=
  ∀ {ds0 H0} {fp : BitVec 64} {H : Mallocng.HeapState} {a : Fseek.Activation} {v : Regs}
    {ds : List Decision}
    {x : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    (frame : ReaderFrame l ds0 H0 (.fileOpen fp H) ds x.machine)
    (pre : fseekSpec.pre a v x.machine.external)
    (file : Fseek.fp a.caller = fp)
    (args : a.caller.args = v)
    (regs : ReaderCallEntry l ds0 v)
    (noLock : checkpointNoLockfileType l)
    (entry : CallEntry l "fseek" v ds x t outer),
    CallObligations l fseekSpec a ds x outer

/-- `ftell` at `b15`. -/
abbrev checkpointFtellObligationsType (l : Launch) : Prop :=
  ∀ {ds0 H0} {fp : BitVec 64} {H : Mallocng.HeapState} {a : Ftell.Activation} {v : Regs}
    {ds : List Decision}
    {x : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    (frame : ReaderFrame l ds0 H0 (.fileOpen fp H) ds x.machine)
    (pre : ftellSpec.pre a v x.machine.external)
    (file : Ftell.fp a.caller = fp)
    (args : a.caller.args = v)
    (regs : ReaderCallEntry l ds0 v)
    (noLock : checkpointNoLockfileType l)
    (entry : CallEntry l "ftell" v ds x t outer),
    CallObligations l ftellSpec a ds x outer

/-- The raw read-only `open` at `b17`. -/
abbrev checkpointOpenObligationsType (l : Launch) : Prop :=
  ∀ {ds0 H0} {c : Regs × KernelData} {v : Regs} {ds : List Decision}
    {x : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    (frame : ReaderFrame l ds0 H0 .closed ds x.machine)
    (pre : openSpec.pre c v x.machine.external)
    (flags : word v 6 = 0)
    (path : word v 7 = reg (atPrefix l ds0) .rdi)
    (regs : ReaderCallEntry l ds0 v)
    (extra : ReaderExtra l ds0 x.machine.external)
    (entry : CallEntry l "open" v ds x t outer),
    CallObligations l openSpec c ds x outer

/-- `__mmap` at `b19`. -/
abbrev checkpointMmapObligationsType (l : Launch) : Prop :=
  ∀ {ds0 H0} {a : Mmap.MmapFile.Activation} {v : Regs} {ds : List Decision}
    {x : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    (frame : ReaderFrame l ds0 H0 .reopened ds x.machine)
    (pre : mmapSpec.pre a v x.machine.external)
    (args : a.caller.args = v)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "__mmap" v ds x t outer),
    CallObligations l mmapSpec a ds x outer

/-! ## 3. `ReaderFrame` along the chain (one task each) -/

/-- Establish the frame at the `fopen` entry from the `.checkpoint` cut, with the
    facts `checkpointPrologueFramedToCut` hands to its `atFopenEntry` callback. -/
abbrev atFopenType (l : Launch) : Prop :=
  ∀ {ds0 H0} {ds : List Decision} {y : LinuxUserProofs.VM.State image}
    (cut : CutState l .checkpoint ds0 H0)
    (here : Here Concrete.carry l .checkpoint (atPrefix l ds0))
    (ex0 : (Ladder.trace P l.initial ds0).ending = .exhausted)
    (pre : ds0 <+: ds)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (atY : atPrefix l ds = y.machine)
    (noEntry : CallLegs.OrdinaryTravel.NoEntry l ds0 ds)
    (timers : TimersExpired (readerEntryStore l ds0) y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ReaderFrame l ds0 H0 .start ds y.machine

/-- A stretch of pure `read_checkpoint` code (one block, as `stepPureBlock`
    plays it) keeps the frame: its stores stay in the reader's locals and push
    slot or the transformer struct, after which only timers expire. With
    `W = []` this also covers the timer gaps between calls. -/
abbrev ofKeptBytesType (l : Launch) : Prop :=
  ∀ {ds0 H0 ph} {ds ds' : List Decision} {s s' : KernelState}
    {kMid : KernelData} {W : List Llama2c.Range}
    (frame : ReaderFrame l ds0 H0 ph ds s)
    (kept : KeptBytes s.external kMid W)
    (within : ∀ r ∈ W,
      ((readerSp l ds0 - 4096).toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (readerSp l ds0 - 48).toNat) ∨
      ((readerSp l ds0 + 104).toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (readerSp l ds0 + 392).toNat))
    (timers : TimersExpired kMid s'.external)
    (pre : ds <+: ds')
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atS : atPrefix l ds' = s')
    (noEntry : CallLegs.OrdinaryTravel.NoEntry l ds ds')
    (physical : ReaderPhysical l s') (kernel : KernelFacts l s'),
    ReaderFrame l ds0 H0 ph ds' s'

/-- Companion of `ofKeptBytesType` for a pure stretch that also stores the
    libc global word `(0x417324, 4)` (block 14's `seekFrame`:
    `W = [(0x417324, 4), (slot w, 8)]`), which `ReaderStatics.floor` puts below
    every stack interval. Stack stores are pinned to the reader's locals and push
    slot `[sp0 - 96, sp0 - 48)` (as in `ofKeptBytesSentinelsType`). It keeps the
    frame and, when they held before, `ReaderExtra` and `ReaderSentinels`. -/
abbrev ofKeptBytesGlobalType (l : Launch) : Prop :=
  ∀ {ds0 H0 ph} {ds ds' : List Decision} {s s' : KernelState}
    {kMid : KernelData} {W : List Llama2c.Range}
    (frame : ReaderFrame l ds0 H0 ph ds s)
    (kept : KeptBytes s.external kMid W)
    (within : ∀ r ∈ W, r = ((0x417324 : BitVec 64), 4) ∨
      ((readerSp l ds0 - 96).toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (readerSp l ds0 - 48).toNat) ∨
      ((readerSp l ds0 + 104).toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (readerSp l ds0 + 392).toNat))
    (timers : TimersExpired kMid s'.external)
    (pre : ds <+: ds')
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atS : atPrefix l ds' = s')
    (noEntry : CallLegs.OrdinaryTravel.NoEntry l ds ds')
    (physical : ReaderPhysical l s') (kernel : KernelFacts l s'),
    ReaderFrame l ds0 H0 ph ds' s' ∧
      (ReaderExtra l ds0 s.external → ReaderExtra l ds0 s'.external) ∧
      (ReaderSentinels l ds0 s.external → ReaderSentinels l ds0 s'.external)

/-- After `fopen` returns a non-null FILE (`b1`'s successor of the RET). -/
abbrev afterFopenType (l : Launch) : Prop :=
  ∀ {ds0 H0} {a : Fopen.Context} {v : Regs} {ds ds' : List Decision}
    {x y : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    {o : Fdopen.Out} {rs : List Fopen.Event}
    (frame : ReaderFrame l ds0 H0 .start ds x.machine)
    (pre : (Fopen.timerSpec l.tid).pre a v x.machine.external)
    (context : ReaderFopenContext l ds0 H0 a)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "fopen" v ds x t outer)
    (post : (Fopen.timerSpec l.tid).post a o rs)
    (nonNull : word o.values 0 ≠ 0)
    (ret : ReaderRet l ds x outer o ds' y)
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atY : atPrefix l ds' = y.machine)
    (outside : CallLegs.OrdinaryTravel.OutsideHeap l ds')
    (store : o.store = y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ∃ H, ReaderFrame l ds0 H0 (.fileOpen (word o.values 0) H) ds' y.machine

/-- Companion of `afterFopenType` with the actual FILE malloc: at the same
    return and output, the `.fileOpen` frame holds for the heap of a
    `FileMalloc p` of this very call (`p.a = a`, `p.openResult nominal o log` for its own log),
    whose `p.heap` is the tight (depth 720) malloc post, and the FILE is a mapped
    slot of `p.J` (`FileOwner p`). `afterFopenType` only names the heap. This
    replays the nested FILE malloc inside the `fopen` interior of `ret`
    (`checkpointMallocReceiptAtRet`, `checkpointFdopenFirstRet`). -/
abbrev afterFopenMallocType (l : Launch) : Prop :=
  ∀ {ds0 H0} {a : Fopen.Context} {v : Regs} {ds ds' : List Decision}
    {x y : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    {o : Fdopen.Out} {rs : List Fopen.Event}
    (frame : ReaderFrame l ds0 H0 .start ds x.machine)
    (pre : (Fopen.timerSpec l.tid).pre a v x.machine.external)
    (context : ReaderFopenContext l ds0 H0 a)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "fopen" v ds x t outer)
    (post : (Fopen.timerSpec l.tid).post a o rs)
    (nonNull : word o.values 0 ≠ 0)
    (ret : ReaderRet l ds x outer o ds' y)
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atY : atPrefix l ds' = y.machine)
    (outside : CallLegs.OrdinaryTravel.OutsideHeap l ds')
    (store : o.store = y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ∃ (p : FileMalloc l) (nominal : Fdopen.Out) (log : List Fopen.Event),
      p.a = a ∧ p.openResult nominal o log ∧
      FileOwner p ∧ ReaderFrame l ds0 H0 (.fileOpen (word o.values 0) p.J) ds' y.machine

/-- After `fopen` returns NULL (the `b25` diagnostic): no FILE is open; the
    heap may have changed (a NULL from `malloc`), so only the exit table is kept. -/
abbrev afterFopenNullType (l : Launch) : Prop :=
  ∀ {ds0 H0} {a : Fopen.Context} {v : Regs} {ds ds' : List Decision}
    {x y : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    {o : Fdopen.Out} {rs : List Fopen.Event}
    (frame : ReaderFrame l ds0 H0 .start ds x.machine)
    (pre : (Fopen.timerSpec l.tid).pre a v x.machine.external)
    (context : ReaderFopenContext l ds0 H0 a)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "fopen" v ds x t outer)
    (post : (Fopen.timerSpec l.tid).post a o rs)
    (null : word o.values 0 = 0)
    (ret : ReaderRet l ds x outer o ds' y)
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atY : atPrefix l ds' = y.machine)
    (outside : CallLegs.OrdinaryTravel.OutsideHeap l ds')
    (store : o.store = y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ReaderFrame l ds0 H0 .failedOpen ds' y.machine

/-- After a non-heap call (`fread`, `fseek`, `ftell`) the frame keeps its
    phase: the call's footprint avoids every protected byte. -/
abbrev afterFreadType (l : Launch) : Prop :=
  ∀ {ds0 H0} {fp : BitVec 64} {H : Mallocng.HeapState} {c : Call} {v : Regs} {ds ds' : List Decision}
    {x y : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    {o : Fdopen.Out} {rs : List (KernelState × Decision)}
    (frame : ReaderFrame l ds0 H0 (.fileOpen fp H) ds x.machine)
    (pre : freadSpec.pre c v x.machine.external)
    (file : Fread.fp c = fp)
    (args : c.args = v)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "fread" v ds x t outer)
    (post : freadSpec.post c o rs)
    (dest :
      ((readerSp l ds0 - 4096).toNat ≤ (Fread.dst c).toNat ∧
        (Fread.dst c).toNat + (Fread.size c).toNat ≤ (readerSp l ds0 - 48).toNat) ∨
      ((readerSp l ds0 + 104).toNat ≤ (Fread.dst c).toNat ∧
        (Fread.dst c).toNat + (Fread.size c).toNat ≤ (readerSp l ds0 + 392).toNat))
    (pre' : ds <+: ds')
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atY : atPrefix l ds' = y.machine)
    (noEntry : CallLegs.OrdinaryTravel.NoEntry l ds ds')
    (store : o.store = y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ReaderFrame l ds0 H0 (.fileOpen fp H) ds' y.machine

abbrev afterFseekType (l : Launch) : Prop :=
  ∀ {ds0 H0} {fp : BitVec 64} {H : Mallocng.HeapState} {a : Fseek.Activation} {v : Regs}
    {ds ds' : List Decision}
    {x y : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    {o : Fdopen.Out} {rs : List (KernelState × Decision)}
    (frame : ReaderFrame l ds0 H0 (.fileOpen fp H) ds x.machine)
    (pre : fseekSpec.pre a v x.machine.external)
    (file : Fseek.fp a.caller = fp)
    (args : a.caller.args = v)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "fseek" v ds x t outer)
    (post : fseekSpec.post a o rs)
    (pre' : ds <+: ds')
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atY : atPrefix l ds' = y.machine)
    (noEntry : CallLegs.OrdinaryTravel.NoEntry l ds ds')
    (store : o.store = y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ReaderFrame l ds0 H0 (.fileOpen fp H) ds' y.machine

abbrev afterFtellType (l : Launch) : Prop :=
  ∀ {ds0 H0} {fp : BitVec 64} {H : Mallocng.HeapState} {a : Ftell.Activation} {v : Regs}
    {ds ds' : List Decision}
    {x y : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    {o : Fdopen.Out} {rs : List (KernelState × Decision)}
    (frame : ReaderFrame l ds0 H0 (.fileOpen fp H) ds x.machine)
    (pre : ftellSpec.pre a v x.machine.external)
    (file : Ftell.fp a.caller = fp)
    (args : a.caller.args = v)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "ftell" v ds x t outer)
    (post : ftellSpec.post a o rs)
    (pre' : ds <+: ds')
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atY : atPrefix l ds' = y.machine)
    (noEntry : CallLegs.OrdinaryTravel.NoEntry l ds ds')
    (store : o.store = y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ReaderFrame l ds0 H0 (.fileOpen fp H) ds' y.machine

/-- After `fclose` returns (`b17`). -/
abbrev afterFcloseType (l : Launch) : Prop :=
  ∀ {ds0 H0} {fp : BitVec 64} {H : Mallocng.HeapState} {a : Fclose.Context} {v : Regs}
    {ds ds' : List Decision}
    {x y : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    {o : Fdopen.Out} {rs : List Fopen.Event}
    (frame : ReaderFrame l ds0 H0 (.fileOpen fp H) ds x.machine)
    (pre : (Fclose.Timer.spec l.tid).pre a v x.machine.external)
    (context : ReaderFcloseContext l ds0 fp H a)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "fclose" v ds x t outer)
    (post : (Fclose.Timer.spec l.tid).post a o rs)
    (ret : ReaderRet l ds x outer o ds' y)
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atY : atPrefix l ds' = y.machine)
    (outside : CallLegs.OrdinaryTravel.OutsideHeap l ds')
    (store : o.store = y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ReaderFrame l ds0 H0 .closed ds' y.machine

/-- After the raw `open` returns descriptor 3 (`b18`, the non-negative branch). -/
abbrev afterOpenType (l : Launch) : Prop :=
  ∀ {ds0 H0} {c : Regs × KernelData} {v : Regs} {ds ds' : List Decision}
    {x y : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    {o : Fdopen.Out} {rs : List (KernelState × Decision)}
    (frame : ReaderFrame l ds0 H0 .closed ds x.machine)
    (pre : openSpec.pre c v x.machine.external)
    (flags : word v 6 = 0)
    (path : word v 7 = reg (atPrefix l ds0) .rdi)
    (regs : ReaderCallEntry l ds0 v)
    (extra : ReaderExtra l ds0 x.machine.external)
    (entry : CallEntry l "open" v ds x t outer)
    (post : openSpec.post c o rs)
    (opened : word o.values 0 = 3)
    (pre' : ds <+: ds')
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atY : atPrefix l ds' = y.machine)
    (noEntry : CallLegs.OrdinaryTravel.NoEntry l ds ds')
    (store : o.store = y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ReaderFrame l ds0 H0 .reopened ds' y.machine

/-- After the raw `open` fails (`b29`, the negative branch): descriptors unchanged. -/
abbrev afterOpenFailType (l : Launch) : Prop :=
  ∀ {ds0 H0} {c : Regs × KernelData} {v : Regs} {ds ds' : List Decision}
    {x y : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    {o : Fdopen.Out} {rs : List (KernelState × Decision)}
    (frame : ReaderFrame l ds0 H0 .closed ds x.machine)
    (pre : openSpec.pre c v x.machine.external)
    (flags : word v 6 = 0)
    (path : word v 7 = reg (atPrefix l ds0) .rdi)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "open" v ds x t outer)
    (post : openSpec.post c o rs)
    (failed : (word o.values 0).setWidth 32 = 0xffffffff)
    (pre' : ds <+: ds')
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atY : atPrefix l ds' = y.machine)
    (noEntry : CallLegs.OrdinaryTravel.NoEntry l ds ds')
    (store : o.store = y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ReaderFrame l ds0 H0 .closed ds' y.machine

/-- After `__mmap` returns (`b20`, or the `b27` failure arm): descriptors and heap
    are unchanged; the new mapping lies outside every protected byte. -/
abbrev afterMmapType (l : Launch) : Prop :=
  ∀ {ds0 H0} {a : Mmap.MmapFile.Activation} {v : Regs} {ds ds' : List Decision}
    {x y : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    {o : Fdopen.Out} {rs : List (KernelState × Decision)}
    (frame : ReaderFrame l ds0 H0 .reopened ds x.machine)
    (pre : mmapSpec.pre a v x.machine.external)
    (args : a.caller.args = v)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "__mmap" v ds x t outer)
    (post : mmapSpec.post a o rs)
    (pre' : ds <+: ds')
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atY : atPrefix l ds' = y.machine)
    (noEntry : CallLegs.OrdinaryTravel.NoEntry l ds ds')
    (store : o.store = y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ReaderFrame l ds0 H0 .mapped ds' y.machine

/-! ## 3b. `ReaderExtra` along the chain (one task each)

Each transition of `ReaderFrame` from the `fopen` entry to the raw `open` entry
(including the `b25` arm) has a matching transition of `ReaderExtra`, with the
same hypotheses plus `ReaderExtra` before it. -/

/-- Establish `ReaderExtra` at the `fopen` entry (the hypotheses of `atFopenType`). -/
abbrev atFopenExtraType (l : Launch) : Prop :=
  ∀ {ds0 H0} {ds : List Decision} {y : LinuxUserProofs.VM.State image}
    (cut : CutState l .checkpoint ds0 H0)
    (here : Here Concrete.carry l .checkpoint (atPrefix l ds0))
    (ex0 : (Ladder.trace P l.initial ds0).ending = .exhausted)
    (pre : ds0 <+: ds)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (atY : atPrefix l ds = y.machine)
    (noEntry : CallLegs.OrdinaryTravel.NoEntry l ds0 ds)
    (timers : TimersExpired (readerEntryStore l ds0) y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ReaderExtra l ds0 y.machine.external

/-- A pure stretch of `read_checkpoint` (as in `ofKeptBytesType`) keeps `ReaderExtra`. -/
abbrev ofKeptBytesExtraType (l : Launch) : Prop :=
  ∀ {ds0 H0 ph} {ds ds' : List Decision} {s s' : KernelState}
    {kMid : KernelData} {W : List Llama2c.Range}
    (frame : ReaderFrame l ds0 H0 ph ds s)
    (extra : ReaderExtra l ds0 s.external)
    (kept : KeptBytes s.external kMid W)
    (within : ∀ r ∈ W,
      ((readerSp l ds0 - 4096).toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (readerSp l ds0 - 48).toNat) ∨
      ((readerSp l ds0 + 104).toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (readerSp l ds0 + 392).toNat))
    (timers : TimersExpired kMid s'.external)
    (pre : ds <+: ds')
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atS : atPrefix l ds' = s')
    (noEntry : CallLegs.OrdinaryTravel.NoEntry l ds ds')
    (physical : ReaderPhysical l s') (kernel : KernelFacts l s'),
    ReaderExtra l ds0 s'.external

/-- `fopen` returning a FILE keeps `ReaderExtra`. -/
abbrev afterFopenExtraType (l : Launch) : Prop :=
  ∀ {ds0 H0} {a : Fopen.Context} {v : Regs} {ds ds' : List Decision}
    {x y : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    {o : Fdopen.Out} {rs : List Fopen.Event}
    (frame : ReaderFrame l ds0 H0 .start ds x.machine)
    (extra : ReaderExtra l ds0 x.machine.external)
    (pre : (Fopen.timerSpec l.tid).pre a v x.machine.external)
    (context : ReaderFopenContext l ds0 H0 a)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "fopen" v ds x t outer)
    (post : (Fopen.timerSpec l.tid).post a o rs)
    (nonNull : word o.values 0 ≠ 0)
    (ret : ReaderRet l ds x outer o ds' y)
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atY : atPrefix l ds' = y.machine)
    (outside : CallLegs.OrdinaryTravel.OutsideHeap l ds')
    (store : o.store = y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ReaderExtra l ds0 y.machine.external

/-- `fopen` returning NULL keeps `ReaderExtra` (for the `b25` diagnostic). -/
abbrev afterFopenNullExtraType (l : Launch) : Prop :=
  ∀ {ds0 H0} {a : Fopen.Context} {v : Regs} {ds ds' : List Decision}
    {x y : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    {o : Fdopen.Out} {rs : List Fopen.Event}
    (frame : ReaderFrame l ds0 H0 .start ds x.machine)
    (extra : ReaderExtra l ds0 x.machine.external)
    (pre : (Fopen.timerSpec l.tid).pre a v x.machine.external)
    (context : ReaderFopenContext l ds0 H0 a)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "fopen" v ds x t outer)
    (post : (Fopen.timerSpec l.tid).post a o rs)
    (null : word o.values 0 = 0)
    (ret : ReaderRet l ds x outer o ds' y)
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atY : atPrefix l ds' = y.machine)
    (outside : CallLegs.OrdinaryTravel.OutsideHeap l ds')
    (store : o.store = y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ReaderExtra l ds0 y.machine.external

/-- Each `fread` keeps `ReaderExtra`. -/
abbrev afterFreadExtraType (l : Launch) : Prop :=
  ∀ {ds0 H0} {fp : BitVec 64} {H : Mallocng.HeapState} {c : Call} {v : Regs} {ds ds' : List Decision}
    {x y : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    {o : Fdopen.Out} {rs : List (KernelState × Decision)}
    (frame : ReaderFrame l ds0 H0 (.fileOpen fp H) ds x.machine)
    (extra : ReaderExtra l ds0 x.machine.external)
    (apart : ReaderPathApart l ds0 H)
    (pre : freadSpec.pre c v x.machine.external)
    (file : Fread.fp c = fp)
    (args : c.args = v)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "fread" v ds x t outer)
    (post : freadSpec.post c o rs)
    (dest :
      ((readerSp l ds0 - 4096).toNat ≤ (Fread.dst c).toNat ∧
        (Fread.dst c).toNat + (Fread.size c).toNat ≤ (readerSp l ds0 - 48).toNat) ∨
      ((readerSp l ds0 + 104).toNat ≤ (Fread.dst c).toNat ∧
        (Fread.dst c).toNat + (Fread.size c).toNat ≤ (readerSp l ds0 + 392).toNat))
    (pre' : ds <+: ds')
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atY : atPrefix l ds' = y.machine)
    (noEntry : CallLegs.OrdinaryTravel.NoEntry l ds ds')
    (store : o.store = y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ReaderExtra l ds0 y.machine.external

/-- `fseek` keeps `ReaderExtra`. -/
abbrev afterFseekExtraType (l : Launch) : Prop :=
  ∀ {ds0 H0} {fp : BitVec 64} {H : Mallocng.HeapState} {a : Fseek.Activation} {v : Regs}
    {ds ds' : List Decision}
    {x y : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    {o : Fdopen.Out} {rs : List (KernelState × Decision)}
    (frame : ReaderFrame l ds0 H0 (.fileOpen fp H) ds x.machine)
    (extra : ReaderExtra l ds0 x.machine.external)
    (apart : ReaderPathApart l ds0 H)
    (pre : fseekSpec.pre a v x.machine.external)
    (file : Fseek.fp a.caller = fp)
    (args : a.caller.args = v)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "fseek" v ds x t outer)
    (post : fseekSpec.post a o rs)
    (pre' : ds <+: ds')
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atY : atPrefix l ds' = y.machine)
    (noEntry : CallLegs.OrdinaryTravel.NoEntry l ds ds')
    (store : o.store = y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ReaderExtra l ds0 y.machine.external

/-- `ftell` keeps `ReaderExtra`. -/
abbrev afterFtellExtraType (l : Launch) : Prop :=
  ∀ {ds0 H0} {fp : BitVec 64} {H : Mallocng.HeapState} {a : Ftell.Activation} {v : Regs}
    {ds ds' : List Decision}
    {x y : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    {o : Fdopen.Out} {rs : List (KernelState × Decision)}
    (frame : ReaderFrame l ds0 H0 (.fileOpen fp H) ds x.machine)
    (extra : ReaderExtra l ds0 x.machine.external)
    (pre : ftellSpec.pre a v x.machine.external)
    (file : Ftell.fp a.caller = fp)
    (args : a.caller.args = v)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "ftell" v ds x t outer)
    (post : ftellSpec.post a o rs)
    (pre' : ds <+: ds')
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atY : atPrefix l ds' = y.machine)
    (noEntry : CallLegs.OrdinaryTravel.NoEntry l ds ds')
    (store : o.store = y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ReaderExtra l ds0 y.machine.external

/-- `fclose` keeps `ReaderExtra` (up to the raw `open` at `b17`). -/
abbrev afterFcloseExtraType (l : Launch) : Prop :=
  ∀ {ds0 H0} {fp : BitVec 64} {H : Mallocng.HeapState} {a : Fclose.Context} {v : Regs}
    {ds ds' : List Decision}
    {x y : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    {o : Fdopen.Out} {rs : List Fopen.Event}
    (frame : ReaderFrame l ds0 H0 (.fileOpen fp H) ds x.machine)
    (extra : ReaderExtra l ds0 x.machine.external)
    (apart : ReaderPathApart l ds0 H)
    (pre : (Fclose.Timer.spec l.tid).pre a v x.machine.external)
    (context : ReaderFcloseContext l ds0 fp H a)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "fclose" v ds x t outer)
    (post : (Fclose.Timer.spec l.tid).post a o rs)
    (ret : ReaderRet l ds x outer o ds' y)
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atY : atPrefix l ds' = y.machine)
    (outside : CallLegs.OrdinaryTravel.OutsideHeap l ds')
    (store : o.store = y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ReaderExtra l ds0 y.machine.external

/-- The actual FILE malloc keeps the pathname of its own reader context apart
    from every region of its result heap. At the successful return, `afterFopenMalloc`
    identifies this context by `p.a = a` and supplies the frame at `p.J`. -/
abbrev afterFopenPathApartType (l : Launch) : Prop :=
  ∀ {ds0 H0} (p : FileMalloc l), ReaderFopenContext l ds0 H0 p.a →
    ReaderPathApart l ds0 p.J

/-! ## 3c. `ReaderSentinels` along the chain (one task each)

Each transition of `ReaderFrame` on the success path from the `fopen` entry to
the mapper entry has a matching transition of `ReaderSentinels`. -/

/-- Establish `ReaderSentinels` at the `fopen` entry. -/
abbrev atFopenSentinelsType (l : Launch) : Prop :=
  ∀ {ds0 H0} {ds : List Decision} {y : LinuxUserProofs.VM.State image}
    (cut : CutState l .checkpoint ds0 H0)
    (here : Here Concrete.carry l .checkpoint (atPrefix l ds0))
    (ex0 : (Ladder.trace P l.initial ds0).ending = .exhausted)
    (pre : ds0 <+: ds)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (atY : atPrefix l ds = y.machine)
    (noEntry : CallLegs.OrdinaryTravel.NoEntry l ds0 ds)
    (timers : TimersExpired (readerEntryStore l ds0) y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ReaderSentinels l ds0 y.machine.external

/-- A pure stretch of `read_checkpoint` keeps `ReaderSentinels`. Unlike `ofKeptBytesType`, the stores are pinned to the reader's locals and push slot `[sp0 - 96, sp0 - 48)` or the transformer struct, which is what its blocks write. -/
abbrev ofKeptBytesSentinelsType (l : Launch) : Prop :=
  ∀ {ds0 H0 ph} {ds ds' : List Decision} {s s' : KernelState}
    {kMid : KernelData} {W : List Llama2c.Range}
    (frame : ReaderFrame l ds0 H0 ph ds s)
    (sentinels : ReaderSentinels l ds0 s.external)
    (kept : KeptBytes s.external kMid W)
    (within : ∀ r ∈ W,
      ((readerSp l ds0 - 96).toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (readerSp l ds0 - 48).toNat) ∨
      ((readerSp l ds0 + 104).toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (readerSp l ds0 + 392).toNat))
    (timers : TimersExpired kMid s'.external)
    (pre : ds <+: ds')
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atS : atPrefix l ds' = s')
    (noEntry : CallLegs.OrdinaryTravel.NoEntry l ds ds')
    (physical : ReaderPhysical l s') (kernel : KernelFacts l s'),
    ReaderSentinels l ds0 s'.external

/-- `fopen` returning a FILE keeps `ReaderSentinels`. The public `fopen` post
    allows allocator writes down to `sp0 - 1216`, below the sentinel at
    `sp0 - 1193`, so the chain also passes the actual FILE malloc of this call
    (`afterFopenMallocType`), whose `p.heap` is the tight 720-byte frame
    (down to `sp0 - 912`). -/
abbrev afterFopenSentinelsType (l : Launch) : Prop :=
  ∀ {ds0 H0} {a : Fopen.Context} {v : Regs} {ds ds' : List Decision}
    {x y : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    {o : Fdopen.Out} {rs : List Fopen.Event}
    (frame : ReaderFrame l ds0 H0 .start ds x.machine)
    (sentinels : ReaderSentinels l ds0 x.machine.external)
    (pre : (Fopen.timerSpec l.tid).pre a v x.machine.external)
    (context : ReaderFopenContext l ds0 H0 a)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "fopen" v ds x t outer)
    (post : (Fopen.timerSpec l.tid).post a o rs)
    (nonNull : word o.values 0 ≠ 0)
    (malloc : ∃ (p : FileMalloc l) (nominal : Fdopen.Out) (log : List Fopen.Event),
      p.a = a ∧ p.openResult nominal o log)
    (ret : ReaderRet l ds x outer o ds' y)
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atY : atPrefix l ds' = y.machine)
    (outside : CallLegs.OrdinaryTravel.OutsideHeap l ds')
    (store : o.store = y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ReaderSentinels l ds0 y.machine.external

/-- Each `fread` keeps `ReaderSentinels`. As in `ofKeptBytesSentinelsType`, a
    stack destination lies in the reader's locals `[sp0 - 96, sp0 - 48)` (the
    reader's five destinations are `sp0 - 69 .. sp0 - 56` and the struct), so it
    misses both sentinel bytes. -/
abbrev afterFreadSentinelsType (l : Launch) : Prop :=
  ∀ {ds0 H0} {fp : BitVec 64} {H : Mallocng.HeapState} {c : Call} {v : Regs} {ds ds' : List Decision}
    {x y : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    {o : Fdopen.Out} {rs : List (KernelState × Decision)}
    (frame : ReaderFrame l ds0 H0 (.fileOpen fp H) ds x.machine)
    (sentinels : ReaderSentinels l ds0 x.machine.external)
    (pre : freadSpec.pre c v x.machine.external)
    (file : Fread.fp c = fp)
    (args : c.args = v)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "fread" v ds x t outer)
    (post : freadSpec.post c o rs)
    (dest :
      ((readerSp l ds0 - 96).toNat ≤ (Fread.dst c).toNat ∧
        (Fread.dst c).toNat + (Fread.size c).toNat ≤ (readerSp l ds0 - 48).toNat) ∨
      ((readerSp l ds0 + 104).toNat ≤ (Fread.dst c).toNat ∧
        (Fread.dst c).toNat + (Fread.size c).toNat ≤ (readerSp l ds0 + 392).toNat))
    (pre' : ds <+: ds')
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atY : atPrefix l ds' = y.machine)
    (noEntry : CallLegs.OrdinaryTravel.NoEntry l ds ds')
    (store : o.store = y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ReaderSentinels l ds0 y.machine.external

/-- `fseek` keeps `ReaderSentinels`. -/
abbrev afterFseekSentinelsType (l : Launch) : Prop :=
  ∀ {ds0 H0} {fp : BitVec 64} {H : Mallocng.HeapState} {a : Fseek.Activation} {v : Regs}
    {ds ds' : List Decision}
    {x y : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    {o : Fdopen.Out} {rs : List (KernelState × Decision)}
    (frame : ReaderFrame l ds0 H0 (.fileOpen fp H) ds x.machine)
    (sentinels : ReaderSentinels l ds0 x.machine.external)
    (pre : fseekSpec.pre a v x.machine.external)
    (file : Fseek.fp a.caller = fp)
    (args : a.caller.args = v)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "fseek" v ds x t outer)
    (post : fseekSpec.post a o rs)
    (pre' : ds <+: ds')
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atY : atPrefix l ds' = y.machine)
    (noEntry : CallLegs.OrdinaryTravel.NoEntry l ds ds')
    (store : o.store = y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ReaderSentinels l ds0 y.machine.external

/-- `ftell` keeps `ReaderSentinels`. -/
abbrev afterFtellSentinelsType (l : Launch) : Prop :=
  ∀ {ds0 H0} {fp : BitVec 64} {H : Mallocng.HeapState} {a : Ftell.Activation} {v : Regs}
    {ds ds' : List Decision}
    {x y : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    {o : Fdopen.Out} {rs : List (KernelState × Decision)}
    (frame : ReaderFrame l ds0 H0 (.fileOpen fp H) ds x.machine)
    (sentinels : ReaderSentinels l ds0 x.machine.external)
    (pre : ftellSpec.pre a v x.machine.external)
    (file : Ftell.fp a.caller = fp)
    (args : a.caller.args = v)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "ftell" v ds x t outer)
    (post : ftellSpec.post a o rs)
    (pre' : ds <+: ds')
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atY : atPrefix l ds' = y.machine)
    (noEntry : CallLegs.OrdinaryTravel.NoEntry l ds ds')
    (store : o.store = y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ReaderSentinels l ds0 y.machine.external

/-- `fclose` keeps `ReaderSentinels`. The general free scratch
    `[B - 2328, B - 152)` (`B = sp0 + 24`) covers both sentinels, so the chain
    passes the FILE's mapped owner (`FileOwner`, from the first FILE malloc's
    return): the nested `free` of the FILE then meets the tight mapped free
    contract, whose 112-byte scratch misses them (`ScratchDepth.file_free_sentinels`). -/
abbrev afterFcloseSentinelsType (l : Launch) : Prop :=
  ∀ {ds0 H0} {fp : BitVec 64} {H : Mallocng.HeapState} {a : Fclose.Context} {v : Regs}
    {ds ds' : List Decision}
    {x y : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    {o : Fdopen.Out} {rs : List Fopen.Event}
    (frame : ReaderFrame l ds0 H0 (.fileOpen fp H) ds x.machine)
    (sentinels : ReaderSentinels l ds0 x.machine.external)
    (pre : (Fclose.Timer.spec l.tid).pre a v x.machine.external)
    (context : ReaderFcloseContext l ds0 fp H a)
    (owner : ∀ d : Mallocng.HeapCall, d.H = H → Mallocng.Free.MappedAllocation d fp)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "fclose" v ds x t outer)
    (post : (Fclose.Timer.spec l.tid).post a o rs)
    (ret : ReaderRet l ds x outer o ds' y)
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atY : atPrefix l ds' = y.machine)
    (outside : CallLegs.OrdinaryTravel.OutsideHeap l ds')
    (store : o.store = y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ReaderSentinels l ds0 y.machine.external

/-- The raw `open` keeps `ReaderSentinels`. -/
abbrev afterOpenSentinelsType (l : Launch) : Prop :=
  ∀ {ds0 H0} {c : Regs × KernelData} {v : Regs} {ds ds' : List Decision}
    {x y : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    {o : Fdopen.Out} {rs : List (KernelState × Decision)}
    (frame : ReaderFrame l ds0 H0 .closed ds x.machine)
    (sentinels : ReaderSentinels l ds0 x.machine.external)
    (pre : openSpec.pre c v x.machine.external)
    (flags : word v 6 = 0)
    (path : word v 7 = reg (atPrefix l ds0) .rdi)
    (regs : ReaderCallEntry l ds0 v)
    (extra : ReaderExtra l ds0 x.machine.external)
    (entry : CallEntry l "open" v ds x t outer)
    (post : openSpec.post c o rs)
    (opened : word o.values 0 = 3)
    (pre' : ds <+: ds')
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atY : atPrefix l ds' = y.machine)
    (noEntry : CallLegs.OrdinaryTravel.NoEntry l ds ds')
    (store : o.store = y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ReaderSentinels l ds0 y.machine.external

/-- `__mmap` keeps `ReaderSentinels`. -/
abbrev afterMmapSentinelsType (l : Launch) : Prop :=
  ∀ {ds0 H0} {a : Mmap.MmapFile.Activation} {v : Regs} {ds ds' : List Decision}
    {x y : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    {o : Fdopen.Out} {rs : List (KernelState × Decision)}
    (frame : ReaderFrame l ds0 H0 .reopened ds x.machine)
    (sentinels : ReaderSentinels l ds0 x.machine.external)
    (pre : mmapSpec.pre a v x.machine.external)
    (args : a.caller.args = v)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "__mmap" v ds x t outer)
    (post : mmapSpec.post a o rs)
    (pre' : ds <+: ds')
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atY : atPrefix l ds' = y.machine)
    (noEntry : CallLegs.OrdinaryTravel.NoEntry l ds ds')
    (store : o.store = y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ReaderSentinels l ds0 y.machine.external

/-! ## 4. The `.weights` cut (one task) -/

/-- At the `memory_map_weights` entry reached from `b21`: the reader frame,
    the `__mmap` contract at `b19`, and the transformer struct written by the
    reader give the `.weights` cut and its site boundary. The chain also passes
    the `b20` success branch (`mmapOk`), the mapped launch ranges and inode tree at
    mmap entry (`foreign` and `tree`), the address space kept from the `__mmap`
    return through `b20`/`b21` (`space`, for `WeightsSlot.mapping` and
    `provenance`), the mapper CALL's RSP (`callSp`), main's sentinels, the
    return word pushed by the mapper CALL (`retWord`, for `Cut.layout .weights`),
    the Llama2c.stdin source unchanged since the cut (`source`, for
    `MainLocalsMem.pristine.source`), the physical FS base and direction flag
    (`fsdf`), and the receipt bound for every history at `ds` (`receipts`, supplied
    by `frame.mapperReceipts` for `WeightsSlot.receiptBound`). -/
abbrev checkpointMapperCutType (l : Launch) : Prop :=
  ∀ {ds0 H0} {aM : Mmap.MmapFile.Activation} {vM : Regs} {kM : KernelData}
    {cM : Call} {oM : Fdopen.Out} {rsM : List (KernelState × Decision)} {c : Call}
    {t : Thread KernelData} {ds : List Decision} {x : LinuxUserProofs.VM.State image}
    (frame : ReaderFrame l ds0 H0 .mapped ds x.machine)
    (preM : mmapSpec.pre aM vM kM)
    (postM : mmapSpec.post aM oM rsM)
    (ret : MapperReturn cM oM)
    (config : CheckpointConfigAt x.machine (readerSp l ds0 + 104))
    (fdWord : memLoad x.machine.external (readerSp l ds0 + 104 + 264) 32 = 3)
    (dataWord : memLoad x.machine.external (readerSp l ds0 + 104 + 272) 64 = word oM.values 0)
    (lengthWord : memLoad x.machine.external (readerSp l ds0 + 104 + 280) 64 =
      BitVec.ofNat 64 Spec.Llama2c.ckptLen)
    (args : word c.args 7 = readerSp l ds0 + 136 ∧ word c.args 6 = readerSp l ds0 + 104 ∧
      word c.args 2 = word oM.values 0 + 256 ∧ word c.args 1 = 0)
    (mmapOk : word oM.values 0 ≠ -1)
    (foreign : Mallocng.RangesMapped aM.caller.mem (heapEnv l).foreign)
    (tree : aM.caller.mem.fileSystem = l.initial.external.fileSystem)
    (space : Memory.space x.machine.external = Memory.space oM.store)
    (callSp : word c.args 4 = readerSp l ds0 - 96)
    (sentinels : ReaderSentinels l ds0 x.machine.external)
    (retWord : Word x.machine (reg x.machine .rsp) 8 0x4020d8)
    (source : Spec.Llama2c.pipeBytes x.machine l.ports.source =
      Spec.Llama2c.pipeBytes (atPrefix l ds0) l.ports.source)
    (reads : CallLegs.ExitReads x.machine.external)
    (tidWord : memLoad x.machine.external 0x4180a8 32 = BitVec.ofNat 32 l.tid.val)
    (fsdf : let v := LinuxUserProofs.VM.argsOf (Machine.ThreadContext.capture x.machine)
      ProvableZdr.Llama2c.word v 53 = 0x418078 ∧ v[22].get 1 = 0)
    (receipts : ∀ J ns k, Receipts l ds J ns k → J.dataPages ≤ Mallocng.Budget.need 1264)
    (mem : c.mem = x.machine.external)
    (gs : Readable x.machine.external 0x417324 4 ∧ memLoad x.machine.external 0x417324 32 = 64)
    (control : Prelude.Execution.CallingConvention.mxcsrControlBits
        ((LinuxUserProofs.VM.argsOf (Machine.ThreadContext.capture x.machine))[39].get 32) =
      Prelude.Execution.CallingConvention.mxcsrControlBits 0x1f80)
    (enter : Thread.enterFn image "memory_map_weights" c.args c.mem (frames 22 0x4020d8 []) = some t)
    (agrees : Agrees instrs.lifting x) (running : Running x l.tid t) (only : OnlyTask x.machine l.tid),
    Here Concrete.carry l .weights x.machine ∧ SiteBoundary l .weights ds

/-! ## 5. The reader's expiry budget -/

namespace ReaderBudget

/-- The ordinary-step budgets of `read_checkpoint`, from the mapper call back to
    `b0`. Each call is played inside the chain with budget `2 n + 1` for its
    contract budget `n`; `D` is the diagnostic-exit budget. -/
noncomputable def b20 (D : Nat) : Nat := max D 128
noncomputable def mmap (D : Nat) : Nat := b20 D + (2 * callsBudget image "__mmap" mmapSpec 0 + 1)
noncomputable def b18 (D : Nat) : Nat := max D (mmap D + 128)
noncomputable def reopen (D : Nat) : Nat := b18 D + (2 * callsBudget image "open" openSpec 0 + 1)
noncomputable def b17 (D : Nat) : Nat := reopen D + 64
noncomputable def fclose (l : Launch) (D : Nat) : Nat :=
  b17 D + (2 * callsBudget image "fclose" (Fclose.Timer.spec l.tid) 0 + 1)
noncomputable def b16 (l : Launch) (D : Nat) : Nat := fclose l D + 64
noncomputable def ftell (l : Launch) (D : Nat) : Nat :=
  b16 l D + (2 * callsBudget image "ftell" ftellSpec 0 + 1)
noncomputable def b15 (l : Launch) (D : Nat) : Nat := ftell l D + 64
noncomputable def fseek (l : Launch) (D : Nat) : Nat :=
  b15 l D + (2 * callsBudget image "fseek" fseekSpec 0 + 1)
noncomputable def b13 (l : Launch) (D : Nat) : Nat := max D (fseek l D + 128)
noncomputable def fread5 (l : Launch) (D : Nat) : Nat :=
  b13 l D + (2 * callsBudget image "fread" freadSpec 4 + 1)
noncomputable def b11 (l : Launch) (D : Nat) : Nat := max D (fread5 l D + 128)
noncomputable def fread4 (l : Launch) (D : Nat) : Nat :=
  b11 l D + (2 * callsBudget image "fread" freadSpec 1 + 1)
noncomputable def b9 (l : Launch) (D : Nat) : Nat := max D (fread4 l D + 128)
noncomputable def fread3 (l : Launch) (D : Nat) : Nat :=
  b9 l D + (2 * callsBudget image "fread" freadSpec 28 + 1)
noncomputable def b6 (l : Launch) (D : Nat) : Nat := max D (fread3 l D + 192)
noncomputable def fread2 (l : Launch) (D : Nat) : Nat :=
  b6 l D + (2 * callsBudget image "fread" freadSpec 4 + 1)
noncomputable def b3 (l : Launch) (D : Nat) : Nat := max D (fread2 l D + 192)
noncomputable def fread1 (l : Launch) (D : Nat) : Nat :=
  b3 l D + (2 * callsBudget image "fread" freadSpec 4 + 1)
noncomputable def b1 (l : Launch) (D : Nat) : Nat := max D (fread1 l D + 128)
noncomputable def fopen (l : Launch) (D : Nat) : Nat :=
  b1 l D + (2 * callsBudget image "fopen" (Fopen.timerSpec l.tid) 0 + 1)
/-- The whole reader from `b0`. -/
noncomputable def row (l : Launch) (D : Nat) : Nat := fopen l D + 64

end ReaderBudget

/-- The framed reader's suffix budget at the `.checkpoint` cut for diagnostic
    budget `D`: the whole row plus the launch's armed timers. -/
noncomputable def readerSuffix (l : Launch) (D : Nat) : Nat :=
  ReaderBudget.row l D + armedCount l.initial.external

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
