import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFileReader
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointCloseWalk
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReopenMap
import ProvableZdr.Mallocng.ScratchDepth.Interior.DeferredExpiry

namespace ProvableZdr.Llama2c.ReadCheckpoint.FileReader
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Llama2c.Calls Composition Mallocng ScratchDepth ScratchDepth.Interior Img.Fn.read_checkpoint

/-- The caller and the return of the single FILE malloc. All later calls refer to this invocation. -/
structure FileMalloc (l : Launch) where
  a : Fopen.Context
  inner : Call
  e : Fopen.Event
  mid : Fdopen.Out
  J : HeapState
  rs : List Fopen.Event
  registers : Regs
  openedStore : KernelData
  args : Regs
  header : a.token = false
  pc : a.caller.ret = 0x401f8c
  fopen : Fopen.TimerReady a
  saved : Fopen.Saved a.caller registers
  memory : Fopen.ReplyMemory a.caller openedStore
  opened : Fopen.TimerReply a l.tid e (Fopen.fd a.token) openedStore
  child : Fopen.Child a.caller inner (Fopen.spilled registers openedStore) a.token
  ready : Fdopen.TimerReady (a.wrap inner)
  outer : Fopen.OuterWords a.caller (a.wrap inner)
  live : OpenEntry.Live inner true args
  df : args[22] = inner.args[22]
  heap : HeapPost ((a.wrap inner).heap args) mid J 720
  trace : HeapTrace (OpenEntry.callMem inner true).current (FileHeap.rule l.tid) rs
  kept : BytesKept (OpenEntry.callMem inner true) mid.store (a.wrap inner).H.allocs
  answer : (word mid.values 0 = 0 ∧ J.allocs = (a.wrap inner).H.allocs) ∨
    NewAlloc (a.wrap inner).E mid.store (a.wrap inner).H J (word mid.values 0) 1264

abbrev FileMalloc.openResult {l} (p : FileMalloc l) :=
  OpenResult l.tid p.a p.inner p.mid p.J p.e p.rs

/-- The observed prefix at block 16, including the actual FILE, all five reads, the seek and the tell. -/
def ToldAt {l} (p : FileMalloc l) (pages : ReadFileVector.Pages) (above : Nat)
    {α : Type} (obs : KernelState → Decision → List α) (base acc : List α) (out : Fdopen.Out) : Prop :=
  ∃ n o r c, ∃ (a : Ftell.Activation), ∃ before log, p.openResult n o r ∧ word o.values 0 ≠ 0 ∧ First o c ∧
    AfterHeaderTell obs c (base ++ callsObserved obs r) above l.initial l.ports.model pages l.body a before ∧
    Ftell.Public.Timer.Ready a ∧ a.desc.file.file = l.ports.model ∧
    a.desc.file.openFile.offset = (Spec.Llama2c.ckptBytes l.body).length ∧
    a.desc.size = (Spec.Llama2c.ckptBytes l.body).length ∧ field a.caller.mem (Ftell.fp a.caller) 16 64 = 0 ∧
    Ftell.Public.Timer.spec.post a out log ∧ acc = before ++ callsObserved obs log

abbrev closeCall (o : Fdopen.Out) (w : Regs) : Call :=
  ⟨w,memStore (memStore o.store (word o.values 13) (word o.values 0)) (slot o.values) (0x402083 : Ptr)⟩

/-- The timer-aware fclose and the raw-open argument placement after its actual return. -/
structure CloseSite (l : Launch) (out : Fdopen.Out) : Prop where
  size : Writable code out.store (word out.values 13) 8
  push : Writable code out.store (slot out.values) 8
  admits : ∀ w, FileArgs out.values w → ∃ a : Fclose.Context, a.caller = closeCall out w ∧ Fclose.Timer.Ready a ∧
    ∀ closed rs, (Fclose.Timer.spec l.tid).post a closed rs →
      Writable code closed.store (slot closed.values) 8 ∧
      ∀ args, OpenArgs closed.values args → RawOpenEntry l (rawCall closed.values args closed.store)

/-- Every exit from the reader prefix has a native cause and its own exact reply log. -/
inductive Stop {l} (p : FileMalloc l) (pages : ReadFileVector.Pages) (above : Nat) {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (stack : List (Frame KernelData)) :
    List α → Thread KernelData → Prop where
  | noFile {n o r w} (opened : p.openResult n o r) (null : word o.values 0 = 0) (test : RegistersKeptBut [19] o.values w) :
    Stop p pages above obs base stack (base ++ callsObserved obs r) (block 25 (b25 place_read_checkpoint) w o.store stack)
  | short {n o r c prior d pos out log w} (opened : p.openResult n o r) (first : First o c)
      (reads : HeaderReads obs c (base ++ callsObserved obs r) above l.initial l.ports.model pages l.body pos d prior)
      (item : TimerItem d above l.initial l.ports.model pages l.body pos)
      (read : Fread.Timer.regularSpec.post d out log) (test : RegistersKeptBut [19] out.values w) (count : word out.values 0 ≠ 1) :
    Stop p pages above obs base stack (prior ++ callsObserved obs log) (block 24 (b24 place_read_checkpoint) w out.store stack)
  | noFd {prior t w a closed rc args o ro v}
      (told : ToldAt p pages above obs base prior t) (move : FileArgs t.values w) (caller : a.caller = closeCall t w)
      (ready : Fclose.Timer.Ready a) (done_ : (Fclose.Timer.spec l.tid).post a closed rc)
      (shape : OpenArgs closed.values args) (ret : RawReopenFrame (rawCall closed.values args closed.store) o l.ports.model)
      (post : (Musl.openSpec code).post (args,(rawCall closed.values args closed.store).mem) o ro)
      (failed : word o.values 0 = -1) (test : RegistersKeptBut [8,19] o.values v) :
    Stop p pages above obs base stack ((prior ++ callsObserved obs rc) ++ callsObserved obs ro)
      (block 29 (b29 place_read_checkpoint) v (memStore o.store (word o.values 15) (0xffffffff : BitVec 32)) stack)
  | mmap {prior t w a closed rc args o ro activation out rm}
      (told : ToldAt p pages above obs base prior t) (move : FileArgs t.values w) (caller : a.caller = closeCall t w)
      (ready : Fclose.Timer.Ready a) (done_ : (Fclose.Timer.spec l.tid).post a closed rc)
      (shape : OpenArgs closed.values args) (ret : RawReopenFrame (rawCall closed.values args closed.store) o l.ports.model)
      (opened : (Musl.openSpec code).post (args,(rawCall closed.values args closed.store).mem) o ro)
      (fd : word o.values 0 = 3) (admits : MapEntry l (rawCall closed.values args closed.store) activation)
      (mapped : Mmap.MmapFile.timerFileSpec.post activation out rm) :
    Stop p pages above obs base stack (((prior ++ callsObserved obs rc) ++ callsObserved obs ro) ++ callsObserved obs rm)
      (block 20 (b20 place_read_checkpoint) out.values out.store stack)

def Reached {l} (p : FileMalloc l) (pages : ReadFileVector.Pages) (above : Nat) {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (stack : List (Frame KernelData))
    (acc : List α) (t : Thread KernelData) : Prop :=
  ∃ source, Stop p pages above obs base stack acc source ∧ Shifted source t

private theorem finish {l} {p : FileMalloc l} {pages above} {α : Type} {obs : KernelState → Decision → List α}
    {base stack acc t} (end_ : Stop p pages above obs base stack acc t) {K : Knows} {L : Lifting image K} {b} :
    CallsSegment L l.tid obs (Reached p pages above obs base stack) b acc t := by
  refine ⟨fun _ => Reached p pages above obs base stack,fun _ _ _ hit => .inl hit,?_,t,end_,.start _⟩
  rintro _ _ _ u file opened st dl tm ⟨src,result,shift⟩ found kind armed
  exact ⟨src,result,shift.afterTimer tm found kind armed⟩

noncomputable abbrev afterMallocCost (cost : Nat) := toTellCost (64 + ((cost+135) + (reopenMapCost 0+1)))

set_option maxRecDepth 12000 in
/-- The lifted path from fdopen block 3 through the second open and mmap. Short reads,
    null FILEs and failed reopens end at their actual diagnostic blocks. -/
theorem throughMap {K : Knows} {L : Lifting image K} (l : Launch) (p : FileMalloc l) {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (stack : List (Frame KernelData))
    {pages above limit cost} (free : CallsBudgetAt image "free" (freeSpec (FileHeap.rule l.tid)) limit cost)
    (task : CallsTaskEntry p.mid.store l.tid)
    (frame : ∀ n o r, p.openResult n o r → word o.values 0 ≠ 0 →
      OpenFrame p.a.E o above l.initial l.ports.model pages l.body)
    (closeSite : ∀ prior out, ToldAt p pages above obs base prior out → CloseSite l out) :
    CallsSegment L l.tid obs (Reached p pages above obs base stack) (afterMallocCost cost)
      ((base ++ obs p.e.1 p.e.2) ++ callsObserved obs p.rs)
      (Fdopen.block 3 Fn.__fdopen.b3 p.mid.values p.mid.store (Fopen.childFrame :: frames 1 0x401f8c stack)) := by
  apply throughTellNonzero obs base stack l.ok.files l.ok.bodyOk p.header p.pc p.fopen p.saved p.memory p.opened p.child p.ready
    p.outer p.live p.df p.heap p.trace p.kept p.answer task frame
  · intro n o r w result null test; exact finish (.noFile result null test)
  · intro n o r c prior d pos out log w result _ first reads item post _ test count
    exact finish (.short result first reads item post test count)
  intro n o r c a out log prior result nz first reads ready id offset length empty post current
  have told : ToldAt p pages above obs base (prior ++ callsObserved obs log) out :=
    ⟨n,o,r,c,a,prior,log,result,nz,first,reads,ready,id,offset,length,empty,post,rfl⟩
  have atClose := closeSite _ _ told
  apply checkpointCloseWalkWith obs _ stack free atClose.size current atClose.push
  intro w move
  obtain ⟨cb,caller,room,returned⟩ := atClose.admits w move
  refine ⟨cb,caller,room,?_⟩
  intro closed rc done_ atReturn
  obtain ⟨push,reopen⟩ := returned closed rc done_
  apply checkpointReopenMap l obs _ stack atReturn push reopen
  · intro args o ro v shape ret _ opened bad test
    exact finish (.noFd told move caller room done_ shape ret opened bad test)
  · intro args o ro activation m rm shape ret _ opened fd admits mapped _ _
    exact finish (.mmap told move caller room done_ shape ret opened fd admits mapped)

end ProvableZdr.Llama2c.ReadCheckpoint.FileReader
