import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHeaderTrace
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFileOwner

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSiteStages

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Img Musl.Stdio Llama2c.Calls FileReader
open CheckpointReadObligations

abbrev Pin := Launch → List Decision → Prop

/-- A pin that also names the VM state and the running thread at that prefix. -/
abbrev StatePin := Launch → List Decision → LinuxUserProofs.VM.State image → Thread KernelData → Prop

/-- The prefixes at which some state and thread satisfy the state pin. -/
def StatePin.pin (P : StatePin) : Pin := fun l ds => ∃ x t, P l ds x t

/-- A segment covers an exhausted suffix or splits that very suffix at its next pin. -/
def Segment (start stop : Pin) : Prop :=
  ∀ l ds, start l ds → (Ladder.trace P l.initial ds).ending = .exhausted →
    ∀ tail, (Ladder.trace P l.initial (ds ++ tail)).ending = .exhausted →
      SiteFacts l (ds ++ tail) ∨ ∃ front rest, tail = front ++ rest ∧ stop l (ds ++ front)

def Either (a b : Pin) : Pin := fun l ds => a l ds ∨ b l ds

def Covered (start : Pin) : Prop :=
  ∀ l ds, start l ds → (Ladder.trace P l.initial ds).ending = .exhausted → SitesFrom l .weights ds

theorem Covered.either {a b : Pin} (left : Covered a) (right : Covered b) : Covered (Either a b) :=
  fun l ds h => Or.elim h (left l ds) (right l ds)

/-- The continuation receives the same physical prefix that the segment selected. -/
theorem Segment.thenSites {a b : Pin} (seg : Segment a b)
    (cont : Covered b) : Covered a := by
  intro l ds start ex tail live
  rcases seg l ds start ex tail live with seen | ⟨p, r, rfl, hit⟩
  · exact .inl seen
  rw [← List.append_assoc] at live
  rcases cont l (ds ++ p) hit (initialExhausted live) r live with seen | ⟨q, s, rfl, boundary⟩
  · exact .inl (List.append_assoc .. ▸ seen)
  · exact .inr ⟨p ++ q, s, (List.append_assoc ..).symm, List.append_assoc .. ▸ boundary⟩

abbrev checkpoint : Pin := fun l => SiteBoundary l .checkpoint
abbrev weights : Pin := fun l => SiteBoundary l .weights

/-- Common facts at instruction zero. The local shutdown cells suffice for the
    diagnostic arm even before the launch-wide shutdown theorem exists. -/
structure AtThread (l : Launch) (ds0 : List Decision) (H0 : HeapState) (ph : ReaderPhase)
    (ds : List Decision) (x : LinuxUserProofs.VM.State image) (t : Thread KernelData) : Prop where
  frame : ReaderFrame l ds0 H0 ph ds x.machine
  agrees : Agrees instrs.lifting x
  running : Running x l.tid t
  only : OnlyTask x.machine l.tid
  control : Prelude.Execution.CallingConvention.mxcsrControlBits
      ((argsOf (LinuxUser.Machine.ThreadContext.capture x.machine))[39].get 32) =
    Prelude.Execution.CallingConvention.mxcsrControlBits 0x1f80
  reads : ExitReads x.machine.external
  tidWord : memLoad x.machine.external 0x4180a8 32 = BitVec.ofNat 32 l.tid.val

/-- Preserved words outside the reader locals used again at raw open or the mapper. -/
def pathAt (l : Launch) (ds0 : List Decision) (k : KernelData) : Prop :=
  let p := reg (atPrefix l ds0) .rdi
  Readable k p 8 ∧ memLoad k p 64 = memLoad (atPrefix l ds0).external p 64 ∧
    PathBytes (Memory.space k) k.backing p false ∧ InodesUnmapped k

/-- The stdin source pipe is unchanged since the cut (no reader call reads it). -/
def sourceAt (l : Launch) (ds0 : List Decision) (s : KernelState) : Prop :=
  Spec.Llama2c.pipeBytes s l.ports.source = Spec.Llama2c.pipeBytes (atPrefix l ds0) l.ports.source

def sentinels (sp : Ptr) (k : KernelData) : Prop :=
  memLoad k ((sp + 24) - 1729) 8 = 0 ∧ memLoad k ((sp + 24) - 1217) 8 = 0

/-- Register and stack values shared by the success path, expressed at the
    callee's entry RSP. Blocks between calls have RSP eight bytes higher. -/
def layout (l : Launch) (ds0 : List Decision) (v : Regs) (k : KernelData) : Prop :=
  let sp := readerSp l ds0
  word v 5 = reg (atPrefix l ds0) .rdi ∧ word v 12 = sp + 104 ∧
    word v 13 = sp + 384 ∧ word v 14 = sp + 376 ∧ word v 15 = sp + 368 ∧
    word v 53 = 0x418078 ∧ v[22].get 1 = 0 ∧
    memLoad k ((sp - 96) + 16) 64 = sp + 136 ∧ sentinels sp k

theorem pathAt_iff_extra {l : Launch} {ds0 : List Decision} {k : KernelData} :
    pathAt l ds0 k ↔ ReaderExtra l ds0 k :=
  ⟨fun ⟨r, ld, b, u⟩ => ⟨r, ld, b, u⟩, fun ⟨r, ld, b, u⟩ => ⟨r, ld, b, u⟩⟩

theorem sentinels_iff {l : Launch} {ds0 : List Decision} {k : KernelData} :
    sentinels (readerSp l ds0) k ↔ ReaderSentinels l ds0 k :=
  ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

theorem layout.sentinels' {l : Launch} {ds0 : List Decision} {v : Regs} {k : KernelData}
    (h : layout l ds0 v k) : ReaderSentinels l ds0 k :=
  sentinels_iff.mp h.2.2.2.2.2.2.2.2

def fopenEntry : Pin := fun l ds =>
  ∃ ds0 H0 a v x t, AtThread l ds0 H0 .start ds x t ∧
    ReaderFopenContext l ds0 H0 a ∧ ReaderCallEntry l ds0 v ∧
    (Fopen.timerSpec l.tid).pre a v x.machine.external ∧
    a.caller.ret = 0x401f8c ∧
    Thread.enterFn image "fopen" v x.machine.external (frames 1 0x401f8c []) = some t ∧
    layout l ds0 v x.machine.external ∧ pathAt l ds0 x.machine.external ∧ sourceAt l ds0 x.machine

/-- `fopenEntry` at a named state and thread. -/
def fopenEntryAt : StatePin := fun l ds x t =>
  ∃ ds0 H0 a v, AtThread l ds0 H0 .start ds x t ∧
    ReaderFopenContext l ds0 H0 a ∧ ReaderCallEntry l ds0 v ∧
    (Fopen.timerSpec l.tid).pre a v x.machine.external ∧
    a.caller.ret = 0x401f8c ∧
    Thread.enterFn image "fopen" v x.machine.external (frames 1 0x401f8c []) = some t ∧
    layout l ds0 v x.machine.external ∧ pathAt l ds0 x.machine.external ∧ sourceAt l ds0 x.machine

theorem fopenEntryAt_pin {l ds x t} (h : fopenEntryAt l ds x t) : fopenEntry l ds :=
  let ⟨ds0, H0, a, v, rest⟩ := h
  ⟨ds0, H0, a, v, x, t, rest⟩

/-- Both fread handoffs retain the FILE that was actually opened and the header
    reads from its first call. The classifier call follows the complete config.
    They also keep the FILE's mapped owner (`FileOwner`) and the canonical
    `fclose` context of its b16 close site (`B16CloseContext`), which the close
    segment needs for main's sentinels across the nested `free`, and the path
    word's separation from the FILE heap (`ReaderPathApart`). -/
inductive ReadSite where | magic | classifier

def headerEntryAt (site : ReadSite) : StatePin := fun l ds x t =>
  ∃ ds0 H0, ∃ p : FileMalloc l, ∃ pages nominal opened log first c,
    let pos := match site with | .magic => 0 | .classifier => 36
    let back := match site with | .magic => 3 | .classifier => 11
    let pc : Ptr := match site with | .magic => 0x401faf | .classifier => 0x40202b
    AtThread l ds0 H0 (.fileOpen (Fread.fp c) p.J) ds x t ∧
    ReaderFopenContext l ds0 H0 p.a ∧ FileOrigin p pages ∧ B16CloseSite l p ∧
    FileOwner p ∧ B16CloseContext l p (reg (atPrefix l ds0) .rdi) ∧ ReaderPathApart l ds0 p.J ∧
    p.openResult nominal opened log ∧
    word opened.values 0 ≠ 0 ∧ First opened first ∧
    HeaderReads (fun _ _ => ([] : List Unit)) first [] 488 l.initial l.ports.model pages l.body pos c [] ∧
    TimerItem c 488 l.initial l.ports.model pages l.body pos ∧
    c.mem = x.machine.external ∧ c.ret = pc ∧ ReaderCallEntry l ds0 c.args ∧
    Thread.enterFn image "fread" c.args c.mem (frames back pc []) = some t ∧
    layout l ds0 c.args c.mem ∧ pathAt l ds0 c.mem ∧ Writable code c.mem 0x417324 4 ∧ sourceAt l ds0 x.machine ∧
    match site with
    | .magic => LocalWord 20 c ∧ ConfigRoom c (word c.args 12) 488
    | .classifier => Fread.size c = 1 ∧ Fread.dst c = c.rsp + 27 ∧
        CheckpointConfigAt x.machine (readerSp l ds0 + 104)

def headerEntry (site : ReadSite) : Pin := (headerEntryAt site).pin

def parsedHeader (l : Launch) (ds0 : List Decision) (s : KernelState) : Prop :=
  let sp := readerSp l ds0
  CheckpointConfigAt s (sp + 104) ∧ memLoad s.external ((sp - 96) + 27) 8 = 0 ∧
    Readable s.external 0x417324 4 ∧ memLoad s.external 0x417324 32 = 64

def toldEntryAt : StatePin := fun l ds x t =>
  ∃ ds0 H0, ∃ p : FileMalloc l, ∃ pages, ∃ out : Fdopen.Out,
    t = block 16 (Fn.read_checkpoint.b16 place_read_checkpoint) out.values out.store [] ∧
    AtThread l ds0 H0 (.fileOpen (word p.mid.values 0) p.J) ds x t ∧
    ReaderFopenContext l ds0 H0 p.a ∧ FileOrigin p pages ∧ B16CloseSite l p ∧
    FileOwner p ∧ B16CloseContext l p (reg (atPrefix l ds0) .rdi) ∧ ReaderPathApart l ds0 p.J ∧
    (∀ k, TimersExpired out.store k →
      ToldAt p pages 488 (fun _ _ => ([] : List Unit)) [] [] {out with store := k}) ∧
    slot out.values = readerSp l ds0 - 96 ∧ layout l ds0 out.values out.store ∧
    pathAt l ds0 out.store ∧ parsedHeader l ds0 x.machine ∧ sourceAt l ds0 x.machine

def told : Pin := toldEntryAt.pin

def closedEntryAt : StatePin := fun l ds x t =>
  ∃ ds0 H0 v k, t = block 17 (Fn.read_checkpoint.b17 place_read_checkpoint) v k [] ∧
    AtThread l ds0 H0 .closed ds x t ∧
    slot v = readerSp l ds0 - 96 ∧ layout l ds0 v k ∧ pathAt l ds0 k ∧
    parsedHeader l ds0 x.machine ∧ Writable code k (slot v) 8 ∧ sourceAt l ds0 x.machine ∧
    (∀ w, OpenArgs v w → RawOpenEntry l (rawCall v w k))

def closed : Pin := closedEntryAt.pin

def mmapEntryAt : StatePin := fun l ds x t =>
  ∃ ds0 H0 raw, ∃ a : Mmap.MmapFile.Activation,
    AtThread l ds0 H0 .reopened ds x t ∧ MapEntry l raw a ∧
    a.caller.mem = x.machine.external ∧ a.caller.ret = 0x4020b6 ∧
    ReaderCallEntry l ds0 a.caller.args ∧ layout l ds0 a.caller.args a.caller.mem ∧
    Thread.enterFn image "__mmap" a.caller.args a.caller.mem (frames 20 0x4020b6 []) = some t ∧
    parsedHeader l ds0 x.machine ∧
    memLoad a.caller.mem (readerSp l ds0 + 368) 32 = 3 ∧
    memLoad a.caller.mem (readerSp l ds0 + 384) 64 = BitVec.ofNat 64 Spec.Llama2c.ckptLen ∧
    sourceAt l ds0 x.machine

def mmapEntry : Pin := mmapEntryAt.pin

/-- Each fatal edge keeps the precise FILE phase and the operands used by the
    diagnostic. The short fread has already consumed its FILE's read window. -/
inductive ErrorEdge (l : Launch) (ds0 : List Decision) (v : Regs) (k : KernelData) :
    Nat → Body KernelData → ReaderPhase → Prop where
  | short {fp H} (empty : ExitFile.consumed k fp) :
      ErrorEdge l ds0 v k 24 (Fn.read_checkpoint.b24 place_read_checkpoint) (.fileOpen fp H)
  | fopen (path : word v 5 = reg (atPrefix l ds0) .rdi) (kept : pathAt l ds0 k) :
      ErrorEdge l ds0 v k 25 (Fn.read_checkpoint.b25 place_read_checkpoint) .failedOpen
  | mmap : ErrorEdge l ds0 v k 27 (Fn.read_checkpoint.b27 place_read_checkpoint) .mapped
  | reopen : ErrorEdge l ds0 v k 29 (Fn.read_checkpoint.b29 place_read_checkpoint) .closed

def diagnostic (b : Nat) : Pin := fun l ds =>
  ∃ ds0 H0 ph v k body x, ErrorEdge l ds0 v k b body ph ∧
    AtThread l ds0 H0 ph ds x (block b body v k []) ∧
    word v 4 = readerSp l ds0 - 88 ∧ word v 53 = 0x418078 ∧ v[22].get 1 = 0

/-- Local call and frame lemmas consumed by the seven normal-path segments.
    Their types quantify over launches without requiring global site coverage.
    Besides `ReaderFrame`'s rules they include the `ReaderExtra` (path word,
    `InodesUnmapped`) and `ReaderSentinels` transitions, which the pins carry as
    `pathAt` and `layout`'s `sentinels` (`pathAt_iff_extra`, `sentinels_iff`). -/
structure LocalRules : Prop where
  checkpointFopenObligations : ∀ l, checkpointFopenObligationsType l
  checkpointFcloseObligations : ∀ l, checkpointFcloseObligationsType l
  checkpointFreadObligations : ∀ l, checkpointFreadObligationsType l
  checkpointFseekObligations : ∀ l, checkpointFseekObligationsType l
  checkpointFtellObligations : ∀ l, checkpointFtellObligationsType l
  checkpointOpenObligations : ∀ l, checkpointOpenObligationsType l
  checkpointMmapObligations : ∀ l, checkpointMmapObligationsType l
  atFopen : ∀ l, atFopenType l
  ofKeptBytes : ∀ l, ofKeptBytesType l
  afterFopen : ∀ l, afterFopenType l
  afterFopenNull : ∀ l, afterFopenNullType l
  afterFread : ∀ l, afterFreadType l
  afterFseek : ∀ l, afterFseekType l
  afterFtell : ∀ l, afterFtellType l
  afterFclose : ∀ l, afterFcloseType l
  afterOpen : ∀ l, afterOpenType l
  afterOpenFail : ∀ l, afterOpenFailType l
  afterMmap : ∀ l, afterMmapType l
  checkpointMapperCut : ∀ l, checkpointMapperCutType l
  checkpointNoLockfile : ∀ l, checkpointNoLockfileType l
  checkpointFopenNoLockfile : ∀ l, checkpointFopenNoLockfileType l
  atFopenExtra : ∀ l, atFopenExtraType l
  ofKeptBytesExtra : ∀ l, ofKeptBytesExtraType l
  afterFopenExtra : ∀ l, afterFopenExtraType l
  afterFopenNullExtra : ∀ l, afterFopenNullExtraType l
  afterFreadExtra : ∀ l, afterFreadExtraType l
  afterFseekExtra : ∀ l, afterFseekExtraType l
  afterFtellExtra : ∀ l, afterFtellExtraType l
  afterFcloseExtra : ∀ l, afterFcloseExtraType l
  afterFopenPathApart : ∀ l, afterFopenPathApartType l
  afterFopenMalloc : ∀ l, afterFopenMallocType l
  ofKeptBytesGlobal : ∀ l, ofKeptBytesGlobalType l
  atFopenSentinels : ∀ l, atFopenSentinelsType l
  ofKeptBytesSentinels : ∀ l, ofKeptBytesSentinelsType l
  afterFopenSentinels : ∀ l, afterFopenSentinelsType l
  afterFreadSentinels : ∀ l, afterFreadSentinelsType l
  afterFseekSentinels : ∀ l, afterFseekSentinelsType l
  afterFtellSentinels : ∀ l, afterFtellSentinelsType l
  afterFcloseSentinels : ∀ l, afterFcloseSentinelsType l
  afterOpenSentinels : ∀ l, afterOpenSentinelsType l
  afterMmapSentinels : ∀ l, afterMmapSentinelsType l

/-- At a successful return the path separation and the open frame refer to
    the same malloc witness, which both header handoffs retain. -/
theorem LocalRules.afterFopenMallocWithPathApart (rules : LocalRules) {l : Launch}
    {ds0 H0} {a : Fopen.Context} {v : Regs} {ds ds' : List Decision}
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
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine) :
    ∃ (p : FileMalloc l) (nominal : Fdopen.Out) (log : List Fopen.Event),
      p.a = a ∧ p.openResult nominal o log ∧
      FileOwner p ∧ ReaderFrame l ds0 H0 (.fileOpen (word o.values 0) p.J) ds' y.machine ∧
      ReaderPathApart l ds0 p.J := by
  obtain ⟨p, nominal, log, ha, opened, owner, frame'⟩ :=
    rules.afterFopenMalloc l frame pre context regs entry post nonNull ret ex atY outside store physical kernel
  exact ⟨p, nominal, log, ha, opened, owner, frame', rules.afterFopenPathApart l p (ha.symm ▸ context)⟩

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSiteStages
