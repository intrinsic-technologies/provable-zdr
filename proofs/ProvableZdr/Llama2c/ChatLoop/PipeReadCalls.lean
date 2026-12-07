import ProvableZdr.Llama2c.ChatLoop.Prompt.RefillRequest
import ProvableZdr.Llama2c.ChatLoop.Output.VisitTimers
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Expiry
import ProvableZdr.Llama2c.Musl.Stdio.ReadReply
import ProvableZdr.Llama2c.Musl.Stdio.ReadState
import ProvableZdr.Llama2c.Musl.Stdio.ReadNormalize
import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Effect
import ProvableZdr.Llama2c.Basic.Contracts
import ProvableZdr.Llama2c.Pipe.Completion
import ProvableZdr.Llama2c.Pipe.SourceTransfer
import ProvableZdr.Llama2c.Pipe.ReadMemory
import ProvableZdr.Llama2c.BuildTokenizer.FaultProcessIO
import ProvableZdr.Mallocng.AllocMeta.Frame
import LinuxUserProofs.VM.CallCompose
import LinuxUserProofs.VM.PendingCall
import LinuxUserProofs.VM.ReplyCurrent

/-! scalar `SYS_read(0, 0x4177e8, 1024)` syscall step on `CallsSegment`.
    Produces `Pipe.ReadCopy` directly from `Syscalls.execute` and `CurrentQuiet`,
    so `Public.scalarByteSegment` and `Public.scalarFailureSegment` plug straight in. -/

namespace ProvableZdr.Llama2c.ChatLoop.Prompt

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Pipe Musl.Stdio Img
open Spec.Llama2c (SYS_read)
open Spec.Llama2c (pipeBytes)

/-- Kernel-side facts at `__stdio_read` entry sufficient to discharge
    the scalar `read(0, 0x4177e8, 1024)` syscall inside `CallsSegment`. -/
structure ScalarReadEnv (l : Launch) (c : Call) : Prop where
  current : c.mem.current = some l.tid
  fileArg : word c.args 7 = Musl.Stdio.stdin
  pipes : PipeFrame l { l.initial with external := c.mem }
  file : FileRep c.mem Musl.Stdio.stdin .stdin
  quiet : CurrentQuiet c.mem
  plain : NoKvm c.mem
  handler : ¬ HandlerAt c.mem l.tid 0x40efbf
  mapped : ∀ a p off, Memory.location (Memory.space c.mem) a = some (p, off) →
    p < c.mem.backing.nextPage
  noFile : NoFilePages (Memory.space c.mem) 0x4177e8 1024
  inj : AllInjective c.mem

/-- Post-syscall kernel state at `__stdio_read` block 10 after an accepted
    scalar pipe `read(0, 0x4177e8, 1024)`. -/
structure ScalarReadOutcome (l : Launch) (c : Call) (before : KernelState)
    (answers : List Answer) (w : Regs) (t : KernelState)
    (e : SyscallEntry) (r : PipeRequest l before e) (q : LinuxUser.Pipe)
    (copied : Nat) (value : Int) : Prop where
  reading : r.writing = false
  buffers : r.buffers = [⟨0x4177e8, 1024⟩]
  copy : ReadCopy r answers t q copied value
  entered : ∃ prior, TimersExpired (ReadRequest.prepared c 0x4177e8) prior ∧
    PhaseChanged prior before.external l.tid
  beforeCurrent : before.external.current = some l.tid
  beforePipes : before.external.pipes = c.mem.pipes
  queue : pipeBytes t l.ports.source = (pipeBytes before l.ports.source).drop value.toNat
  afterSink : t.external.pipe? l.ports.sink = c.mem.pipe? l.ports.sink
  saved : ReadReply.Saved c w
  length : word w 5 = word c.args 2
  dst : word w 12 = word c.args 6
  df : w[22] = c.args[22]
  result : (word w 0).toInt = value
  range : 0 < value ∨ value = 0 ∨ (-4095 ≤ value ∧ value < 0)
  zeroEmpty : value = 0 → pipeBytes before l.ports.source = []
  inj : AllInjective t.external
  rule : replyRule (before, .reply answers)
  pipes : PipeFrame l t
  afterQuiet : CurrentQuiet t.external
  afterPlain : NoKvm t.external
  afterHandler : ¬ HandlerAt t.external l.tid 0x40efbf
  afterSpaces : t.external.spaces = c.mem.spaces
  afterProcesses : t.external.processes = c.mem.processes
  afterFileTables : t.external.fileTables = c.mem.fileTables
  afterTtys : t.external.ttys = c.mem.ttys
  afterNextPage : t.external.backing.nextPage = c.mem.backing.nextPage
  afterMapped : ∀ a p off, Memory.location (Memory.space t.external) a = some (p, off) →
    p < t.external.backing.nextPage
  afterNoFile : NoFilePages (Memory.space t.external) 0x4177e8 1024
  afterCurrent : t.external.current = some l.tid
  afterAlone : ∀ t' tk, t.external.task? t' = some tk → t' = l.tid
  afterSpace : t.external.currentSpace? = c.mem.currentSpace?
  afterProcess : t.external.currentProcess? = c.mem.currentProcess?
  afterFileTable : t.external.currentFileTable? = c.mem.currentFileTable?
  afterFileSystem : t.external.fileSystem = c.mem.fileSystem
  afterNoHandler : Musl.NoSignalHandlers c.mem → Musl.NoSignalHandlers t.external
  afterStaticFile : ∀ id opened, c.mem.openFiles.openFiles.get? id = some opened →
    Mallocng.StaticTarget opened.target → t.external.openFiles.openFiles.get? id = some opened
  afterTableQuiet : ProvableZdr.Llama2c.MapWeights.TableQuiet c.mem → ProvableZdr.Llama2c.MapWeights.TableQuiet t.external
  afterFaultProcess : Llama2c.BuildTokenizer.FaultProcess c.mem l.tid → Llama2c.BuildTokenizer.FaultProcess t.external l.tid
  afterByteOutside : ∀ x : BitVec 64, x.toNat < Memory.userLimit →
    (∀ w ∈ StackWords.ranges c (ReadRequest.spills c 0x4177e8) ++ [(0x4177e8, 1024)], Apart c.mem x 1 w.1 w.2) →
    memByte t.external x = memByte c.mem x

private theorem pipeFrameAfterTimers {l : Launch} {m n : KernelData} (time : TimersExpired m n)
    (frame : PipeFrame l { l.initial with external := m }) :
    PipeFrame l { l.initial with external := n } := by
  induction time with
  | refl => exact frame
  | expire tm found kind _ _ ih =>
    exact ih (Main.BuildTokenizerSampler.pipeFrameAfterExpiry _ tm frame found kind)

private theorem fieldsAfterTimers {m n : KernelData} (time : TimersExpired m n) :
    n.pipes = m.pipes ∧ n.spaces = m.spaces ∧ n.processes = m.processes ∧
      n.fileTables = m.fileTables ∧ n.ttys = m.ttys ∧
      n.fileSystem = m.fileSystem ∧ n.currentProcess? = m.currentProcess? ∧
      n.currentFileTable? = m.currentFileTable? := by
  induction time with
  | refl => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | expire _ _ _ _ _ ih => exact ih

private theorem faultProcessAfterTimers {m n : KernelData} {tid : Tid}
    (time : TimersExpired m n) (h : Llama2c.BuildTokenizer.FaultProcess m tid) :
    Llama2c.BuildTokenizer.FaultProcess n tid := by
  induction time with
  | refl => exact h
  | expire _ _ _ _ _ ih => exact ih (h.ofTables rfl rfl rfl rfl)

private theorem envAfterTimers {l : Launch} {m n : KernelData} (time : TimersExpired m n)
    (quiet : CurrentQuiet m) (plain : NoKvm m) (handler : ¬ HandlerAt m l.tid 0x40efbf) :
    CurrentQuiet n ∧ NoKvm n ∧ ¬ HandlerAt n l.tid 0x40efbf := by
  have keep : ExpiryKeeps (fun u => CurrentQuiet u ∧ NoKvm u ∧ ¬ HandlerAt u l.tid 0x40efbf) := by
    intro u file opened st dl tm _ _ _ facts
    exact ⟨currentQuiet_expiredKernel facts.1 file st dl tm,
      noKvm_expiredKernel facts.2.1 file st dl tm,
      fun bad => facts.2.2 ((handlerAt_expiredKernel file st dl tm).mp bad)⟩
  exact keep.along time ⟨quiet, plain, handler⟩

private theorem pipeFrameAfterPhase {l : Launch} {k u : KernelData}
    (frame : PipeFrame l { l.initial with external := k })
    (ph : PhaseChanged k u l.tid) :
    PipeFrame l { l.initial with external := u } := by
  obtain ⟨task, phase, found, _, _, rfl⟩ := ph
  have same (fd : DescriptorNumber) :
      descriptorFile? { l.initial with external := k.setTask l.tid { task with phase := phase } } l.tid fd =
      descriptorFile? { l.initial with external := k } l.tid fd := by
    simp only [descriptorFile?, task?_setTask, ↓reduceIte, found]; rfl
  have sameId (fd : DescriptorNumber) :
      descriptionId? { l.initial with external := k.setTask l.tid { task with phase := phase } } l.tid fd =
      descriptionId? { l.initial with external := k } l.tid fd := by
    simp only [descriptionId?, task?_setTask, ↓reduceIte, found]; rfl
  exact ⟨(same 0).trans frame.stdin, (same 1).trans frame.stdout, (same 2).trans frame.stderr,
    fun fd h => (sameId fd).trans (frame.identities fd h),
    frame.source, frame.closed, frame.sink, frame.reader⟩

private theorem applyWrites_codeKept_currentSpace {sp : AddressSpace} {k : KernelData}
    (sel : k.currentSpace? = some sp)
    (wr : Writable Img.code k (0x4177e8 : BitVec 64) 1024)
    {xs : List UInt8} (fit : xs.length ≤ 1024) :
    ∀ space, k.currentSpace? = some space → ∀ b ∈ Img.code,
      Memory.byte space (applyWrites sp k.backing (bufferWrites 0x4177e8 xs)) b.1.toNat =
        Memory.byte space k.backing b.1.toNat := by
  intro space found b mem
  have hspEq : space = sp := Option.some.inj (found.symm.trans sel)
  rw [hspEq]
  have view : Memory.space k = sp := congrArg (·.getD {}) sel
  apply Pipe.applyWrites_outside sp sp k.backing _ b.1.toNat
  intro w hw cell hW hP
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
  have jLt : j < 1024 := by simp [bufferWrites] at hj; omega
  have loc : ((0x4177e8 : BitVec 64) + BitVec.ofNat 64 j).toNat = 0x4177e8 + j := by
    change (4290536 + j % 18446744073709551616) % 18446744073709551616 = 4290536 + j; omega
  have apart := wr.2.2 b mem 0 (by decide) j jLt cell
  rw [view, loc] at apart
  have wEq : (bufferWrites 0x4177e8 xs)[j].1 = 0x4177e8 + j := by
    simp [bufferWrites, List.getElem_zipIdx]
  rw [wEq] at hW
  exact apart (by simpa using hP) hW

private theorem quietOfCurrentAndOnly {s : KernelState} {tid : Tid}
    (cur : s.external.current = some tid) (only : OnlyTask s tid)
    (cq : CurrentQuiet s.external) : Quiet s.external := by
  intro id t ht
  have eq : id = tid := only id t ht
  subst eq
  exact (cq t (by simp [KernelData.currentTask?, cur, ht])).1

private theorem noHiddenOfPending {s : KernelState} {tid : Tid} {task : Task} {e : SyscallEntry}
    (only : OnlyTask s tid) (found : s.external.task? tid = some task)
    (phase : task.phase = .syscall e) (q : TaskQuiet task) : NoHiddenCompletions s := by
  intro id t ht
  have eq : id = tid := only id t ht
  subst eq
  rw [found] at ht; cases ht
  exact ⟨q.filters, by simp [phase], by simp [phase]⟩

private theorem afterRead_fields (k : KernelData) (bk : BackingStore) (id : PipeId)
    (q : LinuxUser.Pipe) (used : Nat) :
    let u := afterRead k bk id q used
    u.current = k.current ∧ u.tasks = k.tasks ∧ u.spaces = k.spaces ∧
      u.processes = k.processes ∧ u.fileTables = k.fileTables ∧ u.ttys = k.ttys ∧
      u.backing = bk ∧ u.currentSpace? = k.currentSpace? ∧ u.currentTask? = k.currentTask? ∧
      armedCount u = armedCount k := by
  dsimp only [afterRead]
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      armedCount_mapEpolls ({ k with backing := bk, pipes := k.pipes.insert id (q.consume used) }) _⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem afterRead_currentQuiet {k : KernelData} (bk : BackingStore) (id : PipeId)
    (q : LinuxUser.Pipe) (used : Nat) (cq : CurrentQuiet k) :
    CurrentQuiet (afterRead k bk id q used) := by
  have f := afterRead_fields k bk id q used
  intro t ht
  rw [f.2.2.2.2.2.2.2.2.1] at ht
  obtain ⟨tq, nr⟩ := cq t ht
  exact ⟨tq, nr.of_tasks f.2.1⟩

private theorem afterRead_handlerAt {k : KernelData} (bk : BackingStore) (id : PipeId)
    (q : LinuxUser.Pipe) (used : Nat) {tid : Tid} {a : BitVec 64} :
    HandlerAt (afterRead k bk id q used) tid a ↔ HandlerAt k tid a := by
  have f := afterRead_fields k bk id q used
  exact HandlerAt.congr (by simp [KernelData.task?, f.2.1]) f.2.2.2.1

private theorem afterRead_extra (k : KernelData) (bk : BackingStore) (id : PipeId)
    (q : LinuxUser.Pipe) (used : Nat) :
    let u := afterRead k bk id q used
    u.fileSystem = k.fileSystem ∧
      u.currentProcess? = k.currentProcess? ∧
      u.currentFileTable? = k.currentFileTable? ∧
      (∀ fid opened, k.openFiles.openFiles.get? fid = some opened →
        Mallocng.StaticTarget opened.target → u.openFiles.openFiles.get? fid = some opened) ∧
      (ProvableZdr.Llama2c.MapWeights.TableQuiet k → ProvableZdr.Llama2c.MapWeights.TableQuiet u) := by
  dsimp only [afterRead]
  split
  · refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · intro fid opened hfound hst
      change (k.openFiles.mapEpolls _).openFiles[fid]? = some opened
      rw [OpenFileTable.mapEpolls, Std.TreeMap.getElem?_map,
        show k.openFiles.openFiles[fid]? = some opened from hfound, Option.map_some]
      rcases hst with ⟨_, h⟩ | ⟨_, h⟩ | h <;> simp [h, OpenTarget.testEpoll]
    · intro hq tab hsel fd entry hmem
      have old := hq tab hsel fd entry hmem
      unfold KernelData.notifyPipeWriters
      simp only [armedTimers, OpenFileTable.mapEpolls, Std.TreeMap.getElem?_filter', Std.TreeMap.getElem?_map] at old ⊢
      rw [← old]
      cases found : k.openFiles.openFiles[entry.openFileId]? with
      | none => rfl
      | some f => cases tag : f.target <;> simp [tag, Option.filter, isArmed, OpenTarget.testEpoll]
  · exact ⟨rfl, rfl, rfl, fun _ _ h _ => h, fun h => h⟩

private theorem phaseChanged_extra {k u : KernelData} {tid : Tid}
    (ph : PhaseChanged k u tid) (cur : k.current = some tid) :
    u.fileSystem = k.fileSystem ∧
      u.currentProcess? = k.currentProcess? ∧
      u.currentFileTable? = k.currentFileTable? ∧
      u.openFiles = k.openFiles ∧
      (Musl.NoSignalHandlers k → Musl.NoSignalHandlers u) := by
  have phCopy := ph
  obtain ⟨task, p, found, _, _, rfl⟩ := ph
  refine ⟨rfl, ?_, ?_, rfl, ?_⟩
  · simp [KernelData.currentProcess?, KernelData.currentTask?, cur, task?_setTask, found, KernelData.process?]
    rfl
  · simp [KernelData.currentFileTable?, KernelData.currentTask?, cur, task?_setTask, found, KernelData.fileTable?]
    rfl
  · intro nh t a hit
    by_cases same : t = tid
    · subst same
      exact nh t a (phCopy.handlerAt.mp hit)
    · have htEq : (k.setTask tid { task with phase := p }).task? t = k.task? t := by
        simp [task?_setTask, Ne.symm same]
      exact nh t a ((HandlerAt.congr (congrArg (Option.map Task.process) htEq) rfl).mp hit)

private theorem allInjective_of_space {a b : KernelData} (h : Memory.space b = Memory.space a)
    (inj : AllInjective a) : AllInjective b := by
  intro x y hx hy ne cell hloc
  rw [h] at hloc ⊢
  exact inj x y hx hy ne cell hloc

set_option maxRecDepth 8192 in
private theorem replyAddr10 : image.blockAddr "__stdio_read" 10 = some 0x40efbf :=
  Image.ofList_blockAddr (code := code) namesNodup (e := ⟨Fn.__stdio_read.fn, place___stdio_read⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__stdio_read")) rfl 10

private theorem scalarWritableSlices {k : KernelData} {sp : AddressSpace}
    (sel : k.currentSpace? = some sp)
    (wr : Writable Img.code k (0x4177e8 : BitVec 64) 1024)
    (mapped : ∀ a p off, Memory.location (Memory.space k) a = some (p, off) → p < k.backing.nextPage)
    (noFile : NoFilePages sp 0x4177e8 1024) (left : Nat) :
    WritableSlices sp k.backing [⟨0x4177e8, 1024⟩] left := by
  refine ⟨fun _ => ?_, trivial⟩
  let sz := min 1024 left
  have bound : sz ≤ 1024 := Nat.min_le_left ..
  refine ⟨?_, ?_, noFile.sub (Nat.le_refl _) (Nat.add_le_add_left bound _)⟩
  · simp only [AddressSpace.isUserRange, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by decide, Nat.le_trans bound (by decide)⟩
  · have part := wr.sub (b := (0x4177e8 : BitVec 64)) (k := sz) (Nat.le_refl _) (Nat.add_le_add_left bound _)
    have full := accessiblePrefix_of_accessible k (0x4177e8 : BitVec 64) sz .Memory_Write
      (.inr rfl) part.2.1 part.1 mapped
    change (Memory.space k).accessiblePrefix k.backing .write 0x4177e8 sz = sz at full
    rwa [show Memory.space k = sp from congrArg (·.getD {}) sel] at full

/-- Execute the pending scalar `Spec.Llama2c.SYS_read(0, 0x4177e8, 1024)` at `__stdio_read`
    block 9 inside a `CallsSegment`, returning a verified `ScalarReadOutcome`
    (including `Pipe.ReadCopy` and `replyRule`) to the continuation at block 10. -/
theorem scalarReadSyscall {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {l : Launch} {reader : Call} {w regs : Regs} {acc : List α} {b : Nat}
    (stack : List (Frame KernelData))
    (env : ScalarReadEnv l reader)
    (pre : ReadRequest.Input reader (FileKind.buffer Musl.Stdio.stdin .stdin) 0)
    (step : (ReadRequest.atSite true w (ReadRequest.prepared reader (FileKind.buffer Musl.Stdio.stdin .stdin)) stack).blockStep Img.image =
      .kernel regs (ReadRequest.prepared reader (FileKind.buffer Musl.Stdio.stdin .stdin))
        (.block "__stdio_read" 9 10 stack))
    (req : ReadRequest.Request reader (FileKind.buffer Musl.Stdio.stdin .stdin) 0 True regs)
    (next : ∀ (before : KernelState) (answers : List Answer) (u : Regs) (t : KernelState)
      (e : SyscallEntry) (r : PipeRequest l before e) (q : LinuxUser.Pipe)
      (copied : Nat) (value : Int),
      ScalarReadOutcome l reader before answers u t e r q copied value →
      CallsSegment L l.tid obs Q b (acc ++ obs before (.reply answers))
        ((ReadReply.fromKernel true u t.external).withStack stack)) :
    CallsSegment L l.tid obs Q (b + 2) acc
      (ReadRequest.atSite true w (ReadRequest.prepared reader (FileKind.buffer Musl.Stdio.stdin .stdin)) stack) := by
  have syscall := ReadRequest.syscallSite true
  apply CallsInvariant.inlineSyscall syscall (· = regs)
  · intro k _
    refine ⟨regs, rfl, KernelStep.instruction syscall ?_⟩
    change (ReadRequest.atSite true w k stack).blockStep Img.image = _
    simp only [ReadRequest.atSite, ↓reduceIte] at step ⊢
    rw [Thread.blockStep_enter syscall.func, Fn.__stdio_read.b9_eval,
      Thread.transfer_call_sys] at step ⊢
    cases step; rfl
  · intro raw eq y captured k call
    subst raw
    have reqT : ReadRequest.Request reader (FileKind.buffer Musl.Stdio.stdin .stdin) 0 (true = true) regs := by
      simpa only [eq_self] using req
    have request : ReadRequest.Request reader (FileKind.buffer Musl.Stdio.stdin .stdin) 0 True captured := by
      simpa only [eq_self] using ReadRequest.capture true pre reqT call.number call.live
    have numZero : callNumber captured = 0 := request.nr
    have fdZero : (callArguments captured).arg1 = 0 := request.descriptor
    have bufAddr : (callArguments captured).arg2 = 0x4177e8 := request.base
    have len1024 : (callArguments captured).arg3 = 1024 := request.length
    obtain ⟨_, eqPrep⟩ := (ReadRequest.frame reader 0x4177e8).eq
    have pipesPrep : PipeFrame l { l.initial with external := ReadRequest.prepared reader 0x4177e8 } := by
      rw [eqPrep]
      exact ⟨env.pipes.stdin, env.pipes.stdout, env.pipes.stderr, env.pipes.identities,
        env.pipes.source, env.pipes.closed, env.pipes.sink, env.pipes.reader⟩
    have hReady : TimersExpired (ReadRequest.prepared reader 0x4177e8) k := call.ready
    have pipesBefore : PipeFrame l y.machine := by
      have p1 := pipeFrameAfterTimers hReady pipesPrep
      have p2 := pipeFrameAfterPhase p1 call.phase
      exact ⟨p2.stdin, p2.stdout, p2.stderr, p2.identities, p2.source, p2.closed, p2.sink, p2.reader⟩
    have tFields := fieldsAfterTimers hReady
    have phEq := call.phase.eq_tasks
    have beforePipes : y.machine.external.pipes = reader.mem.pipes :=
      (congrArg KernelData.pipes phEq).trans (tFields.1.trans (by rw [eqPrep]))
    have beforeSpaces : y.machine.external.spaces = reader.mem.spaces :=
      (congrArg KernelData.spaces phEq).trans (tFields.2.1.trans (by rw [eqPrep]))
    have beforeProcs : y.machine.external.processes = reader.mem.processes :=
      (congrArg KernelData.processes phEq).trans (tFields.2.2.1.trans (by rw [eqPrep]))
    have beforeFt : y.machine.external.fileTables = reader.mem.fileTables :=
      (congrArg KernelData.fileTables phEq).trans (tFields.2.2.2.1.trans (by rw [eqPrep]))
    have beforeTtys : y.machine.external.ttys = reader.mem.ttys :=
      (congrArg KernelData.ttys phEq).trans (tFields.2.2.2.2.1.trans (by rw [eqPrep]))
    have quietPrep : CurrentQuiet (ReadRequest.prepared reader 0x4177e8) := by
      rw [eqPrep]; intro t ht; obtain ⟨tq, nr⟩ := env.quiet t ht; exact ⟨tq, nr.of_tasks rfl⟩
    have plainPrep : NoKvm (ReadRequest.prepared reader 0x4177e8) := by
      rw [eqPrep]; exact ⟨env.plain.files, env.plain.vms⟩
    have handlerPrep : ¬ HandlerAt (ReadRequest.prepared reader 0x4177e8) l.tid 0x40efbf := by
      rw [eqPrep]; exact env.handler
    obtain ⟨q1, pl1, h1⟩ := envAfterTimers hReady quietPrep plainPrep handlerPrep
    have quietBefore : CurrentQuiet y.machine.external := call.phase.currentQuiet q1
    have plainBefore : NoKvm y.machine.external := call.phase.noKvm pl1
    have handlerBefore : ¬ HandlerAt y.machine.external l.tid 0x40efbf :=
      fun bad => h1 (call.phase.handlerAt.mp bad)
    have curBefore : y.machine.external.current = some l.tid := call.pending.current
    obtain ⟨task, e, foundTask, taskPhase, nrEq, argsEq, _⟩ := call.pending.entry
    have callerTask : y.machine.external.currentTask? = some task := by
      simp [KernelData.currentTask?, curBefore, foundTask]
    have callerPresent : y.machine.external.currentTask?.isSome = true := by
      simp [callerTask]
    obtain ⟨⟨sid, ⟨sp, hsp, _⟩, htasks⟩, _, _⟩ := call.agrees.machine ⟨l.tid, _, call.pending.position⟩
    obtain ⟨t', ht', hts⟩ := htasks l.tid _ call.pending.position
    have htEq : t' = task := Option.some.inj (ht'.symm.trans foundTask)
    have selSp : y.machine.external.currentSpace? = some sp := by
      rw [htEq] at hts
      simp [KernelData.currentSpace?, callerTask, hts, hsp]
    have spTask : y.machine.external.space? task.space = some sp := by
      simpa only [KernelData.currentSpace?, callerTask, Option.bind_some] using selSp
    have beforeMem : y.machine.external.currentSpace? = (ReadRequest.prepared reader 0x4177e8).currentSpace? ∧
        y.machine.external.backing = (ReadRequest.prepared reader 0x4177e8).backing := by
      have pm := call.phase.memory (call.phase.current.symm.trans curBefore)
      exact ⟨pm.1.trans call.ready.memory.1, pm.2.trans call.ready.memory.2.1⟩
    have viewEq : Memory.space y.machine.external = Memory.space reader.mem :=
      (congrArg (·.getD {}) beforeMem.1).trans (ReadRequest.frame reader 0x4177e8).space
    have spEq : sp = Memory.space reader.mem := by
      rw [← viewEq]; simp [Memory.space, selSp]
    have nextPageBefore : y.machine.external.backing.nextPage = reader.mem.backing.nextPage := by
      rw [beforeMem.2]
      exact (ReadRequest.frame reader 0x4177e8).nextPage
    have mappedBefore : ∀ a p off, Memory.location (Memory.space y.machine.external) a = some (p, off) →
        p < y.machine.external.backing.nextPage := by
      intro a p off hloc
      rw [viewEq] at hloc
      rw [nextPageBefore]
      exact env.mapped a p off hloc
    have bufWrBefore : Writable Img.code y.machine.external (0x4177e8 : BitVec 64) 1024 :=
      ⟨env.file.bufWrite.1, Accessible.of_space' viewEq env.file.bufWrite.2.1,
        fun x hx => Apart.of_space' viewEq (env.file.bufWrite.2.2 x hx)⟩
    have noFileBefore : NoFilePages sp 0x4177e8 1024 := spEq ▸ env.noFile
    have rPipe : ∃ r : PipeRequest l y.machine e, r.writing = false ∧ r.space = sp ∧
        r.buffers = [⟨0x4177e8, 1024⟩] := by
      have nrPipe : pipeNumber e = SYS_read := by
        rw [pipeNumber, nrEq, numZero]; rfl
      have fdPipe : (pipeArgs e).arg1 = 0 := (congrArg RawArguments.arg1 argsEq).trans fdZero
      have bufsPipe : scalarBuffers e = [⟨0x4177e8, 1024⟩] := by
        rw [scalarBuffers, show (pipeArgs e).arg2 = 0x4177e8 from (congrArg RawArguments.arg2 argsEq).trans bufAddr,
          show (pipeArgs e).arg3 = 1024 from (congrArg RawArguments.arg3 argsEq).trans len1024]; rfl
      refine ⟨⟨sp, selSp, false, scalarBuffers e, .read nrPipe fdPipe, ?_, by simp, by simp⟩,
        rfl, rfl, bufsPipe⟩
      rw [bufsPipe]
      refine ⟨?_, trivial⟩
      let n := min 1024 (pipeBytes y.machine l.ports.source).length
      have bound : n ≤ 1024 := Nat.min_le_left ..
      intro _
      change AddressSpace.isUserRange 0x4177e8 n = true ∧
        sp.accessiblePrefix y.machine.external.backing .write 0x4177e8 n = n
      refine ⟨?_, ?_⟩
      · simp only [AddressSpace.isUserRange, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by decide, Nat.le_trans bound (by decide)⟩
      · have part := bufWrBefore.sub (b := (0x4177e8 : BitVec 64)) (k := n)
          (Nat.le_refl _) (Nat.add_le_add_left bound _)
        have full := accessiblePrefix_of_accessible y.machine.external (0x4177e8 : BitVec 64) n
          .Memory_Write (.inr rfl) part.2.1 part.1 mappedBefore
        change (Memory.space y.machine.external).accessiblePrefix y.machine.external.backing .write 0x4177e8 n = n at full
        rwa [show Memory.space y.machine.external = sp from congrArg (·.getD {}) selSp] at full
    obtain ⟨r, rReading, rSpace, rBuffers⟩ := rPipe
    let a := Read.Arguments.decode (callArguments captured)
    let body := Read.execute a
    obtain ⟨tab, ft, d, df, opened⟩ := Pipe.resolve_fd curBefore pipesBefore.stdin
    obtain ⟨q, queue⟩ := pipesBefore.source
    have aDesc : a.descriptor = 0 := by simp [a, Read.Arguments.decode, fdZero]
    have aBuf : a.buffer = 0x4177e8 := by simp [a, Read.Arguments.decode, bufAddr]
    have aCnt : a.count = 1024 := by simp [a, Read.Arguments.decode, len1024]
    have dfd : a.descriptor.toNat = d.descriptor := by rw [df, aDesc]; rfl
    have validRange : AddressSpace.isUserRange a.buffer.toNat a.count.toNat = true := by
      rw [aBuf, aCnt]; decide
    have via (as : List Answer) (cpu : CpuInfo) :
        body.run ⟨y.machine.external, as, [], some [], cpu⟩ =
          sourceResult ⟨y.machine.external, as, [], some [], cpu⟩ l.ports.source q [⟨0x4177e8, 1024⟩] 1024 := by
      have vfs := Pipe.read_pipe (⟨y.machine.external, as, [], some [], cpu⟩ : Context)
        d a dfd ft selSp (id := l.ports.source) (by rw [opened]; rfl)
        (by rw [opened]; change (Spec.Llama2c.pipeFile 0 0).Readable; decide)
      have sr := Pipe.source_read (⟨y.machine.external, as, [], some [], cpu⟩ : Context)
        d.entry.openFileId d.openFile queue pipesBefore.closed a.buffer a.count
      rw [show body = Read.execute a from rfl, vfs, ite_eq_left validRange, sr]
      simp [aBuf, aCnt, maxRwCount]
    have quietAll : Quiet y.machine.external :=
      quietOfCurrentAndOnly curBefore call.alone quietBefore
    have noHidden : NoHiddenCompletions y.machine :=
      noHiddenOfPending call.alone foundTask taskPhase (quietBefore.task curBefore foundTask).toTaskQuiet
    have buildRule : ∀ (answers : List Answer) (val : BitVec 64) (k' : KernelData),
        (∀ cpu, Syscalls.execute y.machine.external 0 (callArguments captured) answers cpu =
          .ok ⟨.returns val, k', []⟩) →
        Errno.restartCode? val = none →
        k'.current = y.machine.external.current →
        k'.tasks = y.machine.external.tasks →
        (∃ c, Ladder.completedSyscall P y.machine answers = some c ∧ c.result = some val.toInt) ∧
        replyRule (y.machine, .reply answers) := by
      intro answers val k' execAll restart kcur ktasks
      have execE : ∀ cpu, Syscalls.execute y.machine.external (e.context.get .rax &&& 0xffffffff)
          (Engine.syscallArguments e.context) answers cpu = .ok ⟨.returns val, k', []⟩ := by
        intro cpu; rw [nrEq, numZero, argsEq]; exact execAll cpu
      obtain ⟨_, _, c, recd, ctid, cnum, cargs, cres⟩ :=
        Pipe.visible_return curBefore foundTask taskPhase quietAll noHidden execE restart kcur ktasks
      refine ⟨⟨c, recd, cres⟩, ?_⟩
      intro pair hpair
      simp [callAt, recd] at hpair
      subst pair
      refine ⟨ctid ▸ curBefore, ?_⟩
      change Spec.Llama2c.TtyCallOk c.tid y.machine c
      have hn : c.number = 0 := by rw [cnum, nrEq, numZero]; rfl
      have hfd : c.arguments.arg1 = 0 := by rw [cargs, argsEq, fdZero]
      exact ⟨rfl, by rw [hn]; change Spec.Llama2c.fdIn c.arguments.arg1 [0, 3, 4] = true; rw [hfd]; decide,
        fun h => by simp [Spec.Llama2c.SYS_open, hn] at h⟩
    let R (val : BitVec 64) (k' : KernelData) : Prop :=
      ∃ copied bk,
        copied ≤ (q.peek 1024).length ∧
        bk.nextPage = y.machine.external.backing.nextPage ∧
        Pipe.applyWrites sp y.machine.external.backing
          (scatterWrites [⟨0x4177e8, 1024⟩] ((q.peek 1024).take copied)) = bk ∧
        (if q.isEmpty then copied = 0 ∧ val = 0 ∧ k' = y.machine.external
         else
           let used := q.consumedLength 1024 copied
           val = (if used == 0 then Errno.EFAULT.result else BitVec.ofNat 64 used) ∧
           k' = afterRead y.machine.external bk l.ports.source q used)
    have hMem : ∀ val k', R val k' →
        k'.current = y.machine.external.current ∧ k'.tasks = y.machine.external.tasks ∧
        k'.spaces = y.machine.external.spaces ∧
        (∀ space, y.machine.external.currentSpace? = some space → ∀ b ∈ image.code,
          Memory.byte space k'.backing b.1.toNat = Memory.byte space y.machine.external.backing b.1.toNat) := by
      rintro val k' ⟨copied, bk, hcop, _, hbk, hcase⟩
      split at hcase
      · obtain ⟨_, _, rfl⟩ := hcase
        exact ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
      · obtain ⟨_, rfl⟩ := hcase
        have f := afterRead_fields y.machine.external bk l.ports.source q (q.consumedLength 1024 copied)
        have hlen : ((q.peek 1024).take copied).length ≤ 1024 := by
          simp only [List.length_take, LinuxUser.Pipe.peek]; omega
        have hck := applyWrites_codeKept_currentSpace selSp bufWrBefore hlen
        have hbw : scatterWrites [⟨0x4177e8, 1024⟩] ((q.peek 1024).take copied) =
            bufferWrites 0x4177e8 ((q.peek 1024).take copied) := by
          simp [scatterWrites, List.take_of_length_le hlen]
        rw [hbw] at hbk
        refine ⟨f.1, f.2.1, f.2.2.1, fun space hsp b hmem => ?_⟩
        rw [f.2.2.2.2.2.2.1, ← hbk]
        exact hck space hsp b hmem
    have hProcs : ∀ val k', R val k' → k'.processes = y.machine.external.processes := by
      rintro val k' ⟨_, _, _, _, _, hcase⟩
      split at hcase
      · exact hcase.2.2 ▸ rfl
      · exact hcase.2 ▸ (afterRead_fields ..).2.2.2.1
    have hRestart : ∀ val k', R val k' → Errno.restartCode? val = none := by
      rintro val k' ⟨copied, _, _, _, _, hcase⟩
      split at hcase
      · rw [hcase.2.1]; decide
      · rw [hcase.1]
        by_cases z : q.consumedLength 1024 copied = 0
        · simp [z]; decide
        · simp only [beq_iff_eq, z, ↓reduceIte]
          exact restartCode?_ofNat (Nat.le_trans (consumed_le q 1024 copied).1 (by decide))
    have hArmed : ∀ val k', R val k' → armedCount k' ≤ armedCount y.machine.external := by
      rintro val k' ⟨_, _, _, _, _, hcase⟩
      split at hcase
      · rw [hcase.2.2]; exact Nat.le_refl _
      · rw [hcase.2, (afterRead_fields ..).2.2.2.2.2.2.2.2.2]; exact Nat.le_refl _
    have hEvery (answers : List Answer) :
        (∃ err, Syscalls.execute y.machine.external 0 (callArguments captured) answers profileCpu = .error (.input err)) ∨
        ∃ val k' copied bk,
          R val k' ∧
          copied ≤ (q.peek 1024).length ∧
          bk.nextPage = y.machine.external.backing.nextPage ∧
          Pipe.applyWrites sp y.machine.external.backing
            (scatterWrites [⟨0x4177e8, 1024⟩] ((q.peek 1024).take copied)) = bk ∧
          (readCount? answers).getD 0 = copied ∧
          (if q.isEmpty then copied = 0 ∧ val = 0 ∧ k' = y.machine.external
           else
             let used := q.consumedLength 1024 copied
             val = (if used == 0 then Errno.EFAULT.result else BitVec.ofNat 64 used) ∧
             k' = afterRead y.machine.external bk l.ports.source q used) ∧
          (∀ cpu, Syscalls.execute y.machine.external 0 (callArguments captured) answers cpu =
            .ok ⟨.returns val, k', []⟩) := by
      by_cases empty : q.isEmpty = true
      · cases answers with
        | nil =>
          have run (cpu : CpuInfo) :
              body.run ⟨y.machine.external, [], [], some [], cpu⟩ =
                .ok (.returns 0, ⟨y.machine.external, [], [], some [], cpu⟩) := by
            rw [via]; simp [sourceResult, empty]; rfl
          have exec (cpu : CpuInfo) :
              Syscalls.execute y.machine.external 0 (callArguments captured) [] cpu =
                .ok ⟨.returns 0, y.machine.external, []⟩ :=
            runOutcome_release_returns y.machine.external y.machine.external [] (growingStacks body) _
              (growths := none) (cpu' := cpu)
              (growingStacks_run_ok body ⟨y.machine.external, [], [], none, cpu⟩ _ _ (run cpu))
              plainBefore.allKvmReferenced callerPresent
          have hR : R 0 y.machine.external :=
            ⟨0, y.machine.external.backing, Nat.zero_le _, rfl,
              by simp [scatterWrites, bufferWrites, Pipe.applyWrites], by simp [empty]⟩
          exact .inr ⟨0, y.machine.external, 0, y.machine.external.backing, hR, Nat.zero_le _, rfl,
            by simp [scatterWrites, bufferWrites, Pipe.applyWrites], rfl, by simp [empty], exec⟩
        | cons hd tl =>
          have run : body.run ⟨y.machine.external, hd :: tl, [], some [], profileCpu⟩ =
              .ok (.returns 0, ⟨y.machine.external, hd :: tl, [], some [], profileCpu⟩) := by
            rw [via]; simp [sourceResult, empty]; rfl
          have bad := runOutcome_release_rest y.machine.external y.machine.external (hd :: tl) (hd :: tl)
            (growingStacks body) 0 (growths := none) (cpu' := profileCpu)
            (growingStacks_run_ok body ⟨y.machine.external, hd :: tl, [], none, profileCpu⟩ _ _ run)
            plainBefore.allKvmReferenced callerPresent
          simp only [List.cons_ne_nil, ↓reduceIte] at bad
          exact .inl ⟨.extra, bad⟩
      · have active : ((1024 == 0) || q.isEmpty) = false := by simpa using empty
        have slices := scalarWritableSlices selSp bufWrBefore mappedBefore noFileBefore (q.peek 1024).length
        rcases Pipe.scatter_answers_with_packet [⟨0x4177e8, 1024⟩] (q.peek 1024) answers
            callerTask spTask slices with
          ⟨err, code, stop⟩ | ⟨copied, bk, rest, hcop, hnp, hbk, hrc, hsc⟩
        · have bad : body.run ⟨y.machine.external, answers, [], some [], profileCpu⟩ = .error (.input err) := by
            rw [via]; simp only [sourceResult, active, Bool.false_eq_true, ↓reduceIte, stop]; rfl
          have ng : NotGrowth err := by rcases code with rfl | rfl <;> exact fun _ _ _ _ => nofun
          exact .inl ⟨err, runOutcome_release_error y.machine.external answers (growingStacks body) _
            (growingStacks_run_refused body ⟨y.machine.external, answers, [], none, profileCpu⟩ err ng bad)⟩
        · let used := q.consumedLength 1024 copied
          let val := if used == 0 then Errno.EFAULT.result else BitVec.ofNat 64 used
          let out := afterRead y.machine.external bk l.ports.source q used
          have eff := Pipe.read_effect y.machine.external bk l.ports.source q used queue plainBefore
          have outCur : out.currentTask?.isSome = true := by
            rw [(afterRead_fields ..).2.2.2.2.2.2.2.2.1]; exact callerPresent
          have run (cpu : CpuInfo) :
              body.run ⟨y.machine.external, answers, [], some [], cpu⟩ =
                .ok (.returns val, ⟨out, rest, [], some [], cpu⟩) := by
            rw [via]; simp only [sourceResult, active, Bool.false_eq_true, ↓reduceIte, hsc]; rfl
          cases rest with
          | nil =>
            have exec (cpu : CpuInfo) :
                Syscalls.execute y.machine.external 0 (callArguments captured) answers cpu =
                  .ok ⟨.returns val, out, []⟩ :=
              runOutcome_release_returns y.machine.external out answers (growingStacks body) val
                (growths := none) (cpu' := cpu)
                (growingStacks_run_ok body ⟨y.machine.external, answers, [], none, cpu⟩ _ _ (run cpu))
                eff.2.1.allKvmReferenced outCur
            have hR : R val out := ⟨copied, bk, hcop, hnp, hbk, by simp [empty, val, out, used]⟩
            exact .inr ⟨val, out, copied, bk, hR, hcop, hnp, hbk, hrc rfl,
              by simp [empty, val, out, used], exec⟩
          | cons hd tl =>
            have bad := runOutcome_release_rest y.machine.external out answers (hd :: tl)
              (growingStacks body) val (growths := none) (cpu' := profileCpu)
              (growingStacks_run_ok body ⟨y.machine.external, answers, [], none, profileCpu⟩ _ _ (run profileCpu))
              eff.2.1.allKvmReferenced outCur
            simp only [List.cons_ne_nil, ↓reduceIte] at bad
            exact .inl ⟨.extra, bad⟩
    have hSome : ∃ answers val k', R val k' ∧
        Syscalls.execute y.machine.external 0 (callArguments captured) answers profileCpu =
          .ok ⟨.returns val, k', []⟩ := by
      by_cases empty : q.isEmpty = true
      · rcases hEvery [] with ⟨_, bad⟩ | ⟨val, k', _, _, hR, _, _, _, _, _, exec⟩
        · exfalso
          have run : body.run ⟨y.machine.external, [], [], some [], profileCpu⟩ =
              .ok (.returns 0, ⟨y.machine.external, [], [], some [], profileCpu⟩) := by
            rw [via]; simp [sourceResult, empty]; rfl
          have ok : Syscalls.execute y.machine.external 0 (callArguments captured) [] profileCpu =
              .ok ⟨.returns 0, y.machine.external, []⟩ :=
            runOutcome_release_returns y.machine.external y.machine.external [] (growingStacks body) 0
              (growths := none) (cpu' := profileCpu)
              (growingStacks_run_ok body ⟨y.machine.external, [], [], none, profileCpu⟩ _ _ run)
              plainBefore.allKvmReferenced callerPresent
          rw [ok] at bad; cases bad
        · exact ⟨[], val, k', hR, exec profileCpu⟩
      · have active : ((1024 == 0) || q.isEmpty) = false := by simpa using empty
        by_cases hp : q.peek 1024 = []
        · -- The read takes the reply's count before the copy (`countedScatter`, lean-x86).
          rcases hEvery [.value 0] with ⟨_, bad⟩ | ⟨val, k', _, _, hR, _, _, _, _, _, exec⟩
          · exfalso
            have sc0 : (countedScatter [⟨0x4177e8, 1024⟩] (q.peek 1024)).run
                ⟨y.machine.external, [.value 0], [], some [], profileCpu⟩ =
                .ok (0, ⟨y.machine.external, [], [], some [], profileCpu⟩) := by
              have load : readCount.run (⟨y.machine.external, [.value 0], [], some [], profileCpu⟩ : Context) =
                  .ok (0, ⟨y.machine.external, [], [], some [], profileCpu⟩) := rfl
              simp [countedScatter_run, load, scatterWithCount, hp]; rfl
            let used := q.consumedLength 1024 0
            let val := if used == 0 then Errno.EFAULT.result else BitVec.ofNat 64 used
            let out := afterRead y.machine.external y.machine.external.backing l.ports.source q used
            have eff := Pipe.read_effect y.machine.external y.machine.external.backing l.ports.source q used queue plainBefore
            have outCur : out.currentTask?.isSome = true := by
              rw [(afterRead_fields ..).2.2.2.2.2.2.2.2.1]; exact callerPresent
            have run : body.run ⟨y.machine.external, [.value 0], [], some [], profileCpu⟩ =
                .ok (.returns val, ⟨out, [], [], some [], profileCpu⟩) := by
              rw [via]; simp only [sourceResult, active, Bool.false_eq_true, ↓reduceIte, sc0]; rfl
            have ok : Syscalls.execute y.machine.external 0 (callArguments captured) [.value 0] profileCpu =
                .ok ⟨.returns val, out, []⟩ :=
              runOutcome_release_returns y.machine.external out [.value 0] (growingStacks body) val
                (growths := none) (cpu' := profileCpu)
                (growingStacks_run_ok body ⟨y.machine.external, [.value 0], [], none, profileCpu⟩ _ _ run)
                eff.2.1.allKvmReferenced outCur
            rw [ok] at bad; cases bad
          · exact ⟨[.value 0], val, k', hR, exec profileCpu⟩
        · let n := (q.peek 1024).length
          have slices := scalarWritableSlices selSp bufWrBefore mappedBefore noFileBefore n
          have fit : n ≤ (([⟨0x4177e8, 1024⟩] : List UserBuffer).map (·.length)).sum := by
            simp only [n, LinuxUser.Pipe.peek, List.length_take, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, Nat.add_zero]
            exact Nat.min_le_left ..
          obtain ⟨bk, hsel⟩ := Pipe.scatter_selected [⟨0x4177e8, 1024⟩] (q.peek 1024) (copied := n)
            callerTask spTask slices hp (Nat.le_refl n) fit
          have ansRun := hsel (some []) profileCpu
          have hlt : ¬ n < (q.peek 1024).length := Nat.lt_irrefl _
          rw [ite_eq_right hlt] at ansRun
          rcases hEvery [.value n] with ⟨_, bad⟩ | ⟨val, k', _, _, hR, _, _, _, _, _, exec⟩
          · exfalso
            let used := q.consumedLength 1024 n
            let val := if used == 0 then Errno.EFAULT.result else BitVec.ofNat 64 used
            let out := afterRead y.machine.external bk l.ports.source q used
            have eff := Pipe.read_effect y.machine.external bk l.ports.source q used queue plainBefore
            have outCur : out.currentTask?.isSome = true := by
              rw [(afterRead_fields ..).2.2.2.2.2.2.2.2.1]; exact callerPresent
            have run : body.run ⟨y.machine.external, [.value n], [], some [], profileCpu⟩ =
                .ok (.returns val, ⟨out, [], [], some [], profileCpu⟩) := by
              rw [via]; simp only [sourceResult, active, Bool.false_eq_true, ↓reduceIte, ansRun]; rfl
            have ok : Syscalls.execute y.machine.external 0 (callArguments captured) [.value n] profileCpu =
                .ok ⟨.returns val, out, []⟩ :=
              runOutcome_release_returns y.machine.external out [.value n] (growingStacks body) val
                (growths := none) (cpu' := profileCpu)
                (growingStacks_run_ok body ⟨y.machine.external, [.value n], [], none, profileCpu⟩ _ _ run)
                eff.2.1.allKvmReferenced outCur
            rw [ok] at bad; cases bad
          · exact ⟨[.value n], val, k', hR, exec profileCpu⟩
    have prog : ReplyEvery K l.tid y := {
      some := by
        obtain ⟨answers, val, k', hR, hok⟩ := hSome
        obtain ⟨_, z, _, hret⟩ := call.pending.reply_memory_ok_currentSpace call.agrees quietBefore numZero
          hok (hRestart val k' hR) (hMem val k' hR) (hProcs val k' hR) syscall.func (by rfl) replyAddr10 handlerBefore
        exact ⟨answers, z, hret.step⟩
      every := fun answers => by
        rcases hEvery answers with ⟨_, bad⟩ | ⟨val, k', _, _, hR, _, _, _, _, _, execAll⟩
        · exact .inl (call.pending.reply_input quietBefore (numZero ▸ bad))
        · obtain ⟨_, z, _, hret⟩ := call.pending.reply_memory_ok_currentSpace call.agrees quietBefore numZero
            (execAll profileCpu) (hRestart val k' hR) (hMem val k' hR) (hProcs val k' hR)
            syscall.func (by rfl) replyAddr10 handlerBefore
          have harm : armedCount z.machine.external = armedCount k' := by
            obtain ⟨_, _, _, _, _, heq⟩ := hret.store
            simp only [armedCount, armedTimers, heq, KernelData.setTask]
          exact .inr ⟨z, _, hret.step, hret.running, hret.onlyTask (hMem val k' hR).2.1 call.alone,
            harm ▸ hArmed val k' hR, hret.store.processes.trans (hProcs val k' hR)⟩
    }
    refine ⟨prog, ?_⟩
    intro answers z u vmStep running
    rcases hEvery answers with ⟨err, bad⟩ | ⟨val, k', copied, bk, hR, hcop, hnp, hbk, hrc, hcase, execAll⟩
    · have rej := call.pending.reply_input (K := K) quietBefore (numZero ▸ bad)
      rw [rej] at vmStep; cases vmStep
    · obtain ⟨scope, z', retRegs, resume⟩ := call.pending.reply_memory_ok_currentSpace call.agrees quietBefore numZero
        (execAll profileCpu) (hRestart val k' hR) (hMem val k' hR) (hProcs val k' hR)
        syscall.func (by rfl) replyAddr10 handlerBefore
      cases resume.step.symm.trans vmStep
      have sameTh := running.thread_eq resume.running; subst u
      obtain ⟨rval, saved, rlen, rdst⟩ := ReadRequest.returned request retRegs
      have rdf : scope[22] = reader.args[22] :=
        (retRegs.2 22 (by decide) (by decide) (by decide) (by decide)).trans request.direction
      have restart := hRestart val k' hR
      have kMem := hMem val k' hR
      obtain ⟨callWitness, hrule⟩ := buildRule answers val k' execAll restart kMem.1 kMem.2.1
      have zPhase := resume.store
      have zMem := zPhase.memory (kMem.1.trans curBefore)
      have zEq := zPhase.eq_tasks
      have zCur : z.machine.external.current = some l.tid := zPhase.current.trans (kMem.1.trans curBefore)
      have zSpaces : z.machine.external.spaces = reader.mem.spaces :=
        (congrArg KernelData.spaces zEq).trans (kMem.2.2.1.trans beforeSpaces)
      have zProcs : z.machine.external.processes = reader.mem.processes :=
        (congrArg KernelData.processes zEq).trans ((hProcs val k' hR).trans beforeProcs)
      have zSelSp : z.machine.external.currentSpace? = some sp := by
        rw [zMem.1]
        split at hcase
        · rw [hcase.2.2]; exact selSp
        · rw [hcase.2, (afterRead_fields ..).2.2.2.2.2.2.2.1]; exact selSp
      have zViewEq : Memory.space z.machine.external = Memory.space reader.mem := by
        rw [← spEq]; simp [Memory.space, zSelSp]
      have zNextPage : z.machine.external.backing.nextPage = reader.mem.backing.nextPage := by
        rw [zMem.2]
        split at hcase
        · rw [hcase.2.2]; exact nextPageBefore
        · rw [hcase.2, (afterRead_fields ..).2.2.2.2.2.2.1, hnp]; exact nextPageBefore
      have zMapped : ∀ a p off, Memory.location (Memory.space z.machine.external) a = some (p, off) →
          p < z.machine.external.backing.nextPage := by
        intro a p off hloc; rw [zViewEq] at hloc; rw [zNextPage]; exact env.mapped a p off hloc
      have zNoFile : NoFilePages (Memory.space z.machine.external) 0x4177e8 1024 := zViewEq ▸ env.noFile
      have zInj : AllInjective z.machine.external := allInjective_of_space zViewEq env.inj
      have zBacking : z.machine.external.backing = applyWrites r.space y.machine.external.backing (sourceWrites r copied) := by
        have hsrc : pipeBytes y.machine l.ports.source = q.buffers.flatMap (·.bytes) := by
          simp [pipeBytes, queue]
        have fits : copied ≤ 1024 := by simp only [LinuxUser.Pipe.peek, List.length_take] at hcop; omega
        have swEq : sourceWrites r copied =
            scatterWrites [⟨0x4177e8, 1024⟩] ((q.peek 1024).take copied) := by
          simp only [sourceWrites, rBuffers, hsrc, LinuxUser.Pipe.peek, List.take_take, Nat.min_eq_left fits]
        rw [rSpace, swEq, hbk, zMem.2]
        split at hcase
        · obtain ⟨rfl, _, rfl⟩ := hcase
          simp [scatterWrites, bufferWrites, Pipe.applyWrites] at hbk
          exact hbk
        · rw [hcase.2, (afterRead_fields ..).2.2.2.2.2.2.1]
      have zData :
          val.toInt.toNat = q.consumedLength 1024 copied ∧
          (0 < val.toInt ∨ val.toInt = 0 ∨ (-4095 ≤ val.toInt ∧ val.toInt < 0)) ∧
          pipeBytes z.machine l.ports.source = (pipeBytes y.machine l.ports.source).drop val.toInt.toNat ∧
          z.machine.external.pipe? l.ports.sink = reader.mem.pipe? l.ports.sink ∧
          PipeFrame l z.machine ∧ CurrentQuiet z.machine.external ∧ NoKvm z.machine.external ∧
          ¬ HandlerAt z.machine.external l.tid 0x40efbf ∧
          z.machine.external.fileTables = reader.mem.fileTables ∧
          z.machine.external.ttys = reader.mem.ttys := by
        split at hcase
        · obtain ⟨rfl, rfl, rfl⟩ := hcase
          have zPipes : z.machine.external.pipes = y.machine.external.pipes :=
            by have := congrArg KernelData.pipes zEq; exact this
          have pAfter := pipeFrameAfterPhase (k := y.machine.external) (u := z.machine.external)
            ⟨pipesBefore.stdin, pipesBefore.stdout, pipesBefore.stderr, pipesBefore.identities,
              pipesBefore.source, pipesBefore.closed, pipesBefore.sink, pipesBefore.reader⟩ zPhase
          refine ⟨(Nat.eq_zero_of_le_zero (consumed_le q 1024 0).2).symm, .inr (.inl rfl),
            by simp [pipeBytes, KernelData.pipe?, zPipes],
            by simp [KernelData.pipe?, zPipes, beforePipes],
            ⟨pAfter.stdin, pAfter.stdout, pAfter.stderr, pAfter.identities,
              pAfter.source, pAfter.closed, pAfter.sink, pAfter.reader⟩,
            zPhase.currentQuiet quietBefore, zPhase.noKvm plainBefore,
            fun bad => handlerBefore (zPhase.handlerAt.mp bad),
            (congrArg KernelData.fileTables zEq).trans beforeFt,
            (congrArg KernelData.ttys zEq).trans beforeTtys⟩
        · obtain ⟨rfl, rfl⟩ := hcase
          let used := q.consumedLength 1024 copied
          have husedLe : used ≤ 1024 := (consumed_le q 1024 copied).1
          have husedMax : used ≤ maxRwCount := Nat.le_trans husedLe (by decide)
          have hvalNat : (if used == 0 then Errno.EFAULT.result else BitVec.ofNat 64 used).toInt.toNat = used := by
            by_cases z0 : used = 0
            · simp [z0]; decide
            · simp [z0, Pipe.signed_count husedMax]
          have hvalRange :
              0 < (if used == 0 then Errno.EFAULT.result else BitVec.ofNat 64 used).toInt ∨
              (if used == 0 then Errno.EFAULT.result else BitVec.ofNat 64 used).toInt = 0 ∨
              (-4095 ≤ (if used == 0 then Errno.EFAULT.result else BitVec.ofNat 64 used).toInt ∧
                (if used == 0 then Errno.EFAULT.result else BitVec.ofNat 64 used).toInt < 0) := by
            by_cases z0 : used = 0
            · simp [z0]; right; right; decide
            · left
              simp only [beq_iff_eq, z0, ↓reduceIte]
              have : (BitVec.ofNat 64 used).toInt = (used : Int) := by
                rw [BitVec.toInt_ofNat', Int.bmod_eq_of_le] <;> omega
              omega
          obtain ⟨phys, kPlain, kPipes⟩ := Pipe.read_effect y.machine.external bk l.ports.source q used queue plainBefore
          have srcK : (afterRead y.machine.external bk l.ports.source q used).pipe? l.ports.source =
              some (q.consume used) := by simp [KernelData.pipe?, kPipes]
          have sinkK : (afterRead y.machine.external bk l.ports.source q used).pipe? l.ports.sink =
              y.machine.external.pipe? l.ports.sink := by
            change (afterRead y.machine.external bk l.ports.source q used).pipes.get? l.ports.sink = _
            rw [kPipes, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
            simp [l.ok.distinct, KernelData.pipe?]
          have pMid : PipeFrame l { y.machine with external := afterRead y.machine.external bk l.ports.source q used } :=
            phys.frame pipesBefore ⟨_, srcK⟩ (sinkK ▸ pipesBefore.sink)
          have pAfter := pipeFrameAfterPhase (k := afterRead y.machine.external bk l.ports.source q used)
            (u := z.machine.external) ⟨pMid.stdin, pMid.stdout, pMid.stderr, pMid.identities,
              pMid.source, pMid.closed, pMid.sink, pMid.reader⟩ zPhase
          have zPipesEq : z.machine.external.pipes = (afterRead y.machine.external bk l.ports.source q used).pipes :=
            by have := congrArg KernelData.pipes zEq; exact this
          have zSrc : z.machine.external.pipe? l.ports.source = some (q.consume used) := by
            simp [KernelData.pipe?, zPipesEq]; exact srcK
          have zSink : z.machine.external.pipe? l.ports.sink = reader.mem.pipe? l.ports.sink := by
            have h1 : z.machine.external.pipe? l.ports.sink = y.machine.external.pipe? l.ports.sink := by
              simp [KernelData.pipe?, zPipesEq]; exact sinkK
            exact h1.trans (by simp [KernelData.pipe?, beforePipes])
          have qDrop : pipeBytes z.machine l.ports.source =
              (pipeBytes y.machine l.ports.source).drop
                (if used == 0 then Errno.EFAULT.result else BitVec.ofNat 64 used).toInt.toNat := by
            rw [hvalNat]
            simp only [pipeBytes, zSrc, queue, Option.map_some, Option.getD_some, Pipe.consume_bytes]
          have fK := afterRead_fields y.machine.external bk l.ports.source q used
          refine ⟨hvalNat, hvalRange, qDrop, zSink,
            ⟨pAfter.stdin, pAfter.stdout, pAfter.stderr, pAfter.identities,
              pAfter.source, pAfter.closed, pAfter.sink, pAfter.reader⟩,
            zPhase.currentQuiet (afterRead_currentQuiet bk l.ports.source q used quietBefore),
            zPhase.noKvm kPlain,
            fun bad => handlerBefore ((afterRead_handlerAt bk l.ports.source q used).mp (zPhase.handlerAt.mp bad)),
            (congrArg KernelData.fileTables zEq).trans (fK.2.2.2.2.1.trans beforeFt),
            (congrArg KernelData.ttys zEq).trans (fK.2.2.2.2.2.1.trans beforeTtys)⟩
      have hCopy : ReadCopy r answers z.machine q copied val.toInt :=
        ⟨queue, callWitness, by simpa [rBuffers] using hcop, hrc,
          by simpa [rBuffers] using zData.1, zBacking,
          (congrArg KernelData.spaces zEq).trans kMem.2.2.1, rSpace ▸ zSelSp⟩
      have phPreEx := phaseChanged_extra call.phase (call.phase.current.symm.trans curBefore)
      have phPostEx := phaseChanged_extra zPhase (kMem.1.trans curBefore)
      have prepSp : (ReadRequest.prepared reader 0x4177e8).currentSpace? = reader.mem.currentSpace? := by
        rw [eqPrep]; rfl
      have prepFs : (ReadRequest.prepared reader 0x4177e8).fileSystem = reader.mem.fileSystem := by
        rw [eqPrep]
      have prepProc : (ReadRequest.prepared reader 0x4177e8).currentProcess? = reader.mem.currentProcess? := by
        rw [eqPrep]; rfl
      have prepFt : (ReadRequest.prepared reader 0x4177e8).currentFileTable? = reader.mem.currentFileTable? := by
        rw [eqPrep]; rfl
      have prepOf : (ReadRequest.prepared reader 0x4177e8).openFiles = reader.mem.openFiles := by
        rw [eqPrep]
      have tFs : k.fileSystem = reader.mem.fileSystem := tFields.2.2.2.2.2.1.trans prepFs
      have tProc : k.currentProcess? = reader.mem.currentProcess? := tFields.2.2.2.2.2.2.1.trans prepProc
      have tFt : k.currentFileTable? = reader.mem.currentFileTable? := tFields.2.2.2.2.2.2.2.trans prepFt
      have zSpaceEq : z.machine.external.currentSpace? = reader.mem.currentSpace? :=
        zSelSp.trans (selSp.symm.trans (beforeMem.1.trans prepSp))
      have zExtra :
          z.machine.external.currentProcess? = reader.mem.currentProcess? ∧
          z.machine.external.currentFileTable? = reader.mem.currentFileTable? ∧
          z.machine.external.fileSystem = reader.mem.fileSystem ∧
          (Musl.NoSignalHandlers reader.mem → Musl.NoSignalHandlers z.machine.external) ∧
          (∀ id opened, reader.mem.openFiles.openFiles.get? id = some opened →
            Mallocng.StaticTarget opened.target → z.machine.external.openFiles.openFiles.get? id = some opened) ∧
          (ProvableZdr.Llama2c.MapWeights.TableQuiet reader.mem → ProvableZdr.Llama2c.MapWeights.TableQuiet z.machine.external) := by
        have nhBefore : Musl.NoSignalHandlers reader.mem → Musl.NoSignalHandlers y.machine.external := by
          intro nh
          have h0 : Musl.NoSignalHandlers (ReadRequest.prepared reader 0x4177e8) := by rw [eqPrep]; exact nh
          have h1 : Musl.NoSignalHandlers k := by
            have hk : ExpiryKeeps Musl.NoSignalHandlers := by
              intro u file _ st dl tm _ _ _ h t a hit
              exact h t a ((handlerAt_expiredKernel file st dl tm).mp hit)
            exact hk.along hReady h0
          exact phPreEx.2.2.2.2 h1
        have stBefore : ∀ id opened, reader.mem.openFiles.openFiles.get? id = some opened →
            Mallocng.StaticTarget opened.target → y.machine.external.openFiles.openFiles.get? id = some opened := by
          intro id opened hfound hst
          rw [phPreEx.2.2.2.1]
          exact Mallocng.timers_static_lookup hReady (prepOf.symm ▸ hfound) hst
        have tqBefore : ProvableZdr.Llama2c.MapWeights.TableQuiet reader.mem → ProvableZdr.Llama2c.MapWeights.TableQuiet y.machine.external := by
          intro tq
          have v0 : Output.VisitTimers reader.mem (ReadRequest.prepared reader 0x4177e8) :=
            Output.VisitTimers.afterWrites ⟨TimersExpired.refl reader.mem, tq⟩ (ReadRequest.frame reader 0x4177e8)
          have v1 := v0.afterExpiry hReady
          exact (v1.afterPhase call.phase (call.phase.current.symm.trans curBefore)).quiet
        split at hcase
        · obtain ⟨_, _, rfl⟩ := hcase
          refine ⟨phPostEx.2.1.trans (phPreEx.2.1.trans tProc),
            phPostEx.2.2.1.trans (phPreEx.2.2.1.trans tFt),
            phPostEx.1.trans (phPreEx.1.trans tFs),
            fun nh => phPostEx.2.2.2.2 (nhBefore nh),
            fun id opened hf hst => phPostEx.2.2.2.1.symm ▸ stBefore id opened hf hst,
            fun tq => ((Output.VisitTimers.afterPhase ⟨TimersExpired.refl y.machine.external, tqBefore tq⟩ zPhase curBefore)).quiet⟩
        · obtain ⟨_, rfl⟩ := hcase
          have ex := afterRead_extra y.machine.external bk l.ports.source q (q.consumedLength 1024 copied)
          refine ⟨phPostEx.2.1.trans (ex.2.1.trans (phPreEx.2.1.trans tProc)),
            phPostEx.2.2.1.trans (ex.2.2.1.trans (phPreEx.2.2.1.trans tFt)),
            phPostEx.1.trans (ex.1.trans (phPreEx.1.trans tFs)),
            fun nh => phPostEx.2.2.2.2 (fun t a hit => nhBefore nh t a ((afterRead_handlerAt bk l.ports.source q _).mp hit)),
            fun id opened hf hst => phPostEx.2.2.2.1.symm ▸ ex.2.2.2.1 id opened (stBefore id opened hf hst) hst,
            fun tq => ((Output.VisitTimers.afterPhase ⟨TimersExpired.refl (afterRead y.machine.external bk l.ports.source q (q.consumedLength 1024 copied)), ex.2.2.2.2 (tqBefore tq)⟩ zPhase (kMem.1.trans curBefore))).quiet⟩
      have zFaultProc : Llama2c.BuildTokenizer.FaultProcess reader.mem l.tid →
          Llama2c.BuildTokenizer.FaultProcess z.machine.external l.tid := by
        intro fp
        have fpBefore : Llama2c.BuildTokenizer.FaultProcess y.machine.external l.tid :=
          (faultProcessAfterTimers hReady (fp.kept (ReadRequest.frame reader 0x4177e8))).phase call.phase
        split at hcase
        · obtain ⟨_, _, rfl⟩ := hcase
          exact fpBefore.phase zPhase
        · obtain ⟨_, rfl⟩ := hcase
          have fpMid : Llama2c.BuildTokenizer.FaultProcess (afterRead y.machine.external bk l.ports.source q
              (q.consumedLength 1024 copied)) l.tid := by
            dsimp only [afterRead]
            split <;> exact fpBefore.ofTables rfl rfl rfl rfl
          exact fpMid.phase zPhase
      have zByteOut : ∀ x : BitVec 64, x.toNat < Memory.userLimit →
          (∀ w ∈ StackWords.ranges reader (ReadRequest.spills reader 0x4177e8) ++ [(0x4177e8, 1024)],
            Apart reader.mem x 1 w.1 w.2) →
          memByte z.machine.external x = memByte reader.mem x := by
        intro x hx hap
        have hOut : Memory.byte (Memory.space reader.mem) z.machine.external.backing x.toNat =
            Memory.byte (Memory.space reader.mem) y.machine.external.backing x.toNat := by
          apply hCopy.outside (Memory.space reader.mem) x.toNat
          intro w hw cell hW hX
          rw [rSpace, spEq] at hW
          have hBuf : Apart reader.mem x 1 0x4177e8 1024 :=
            hap (0x4177e8, 1024) (List.mem_append_right _ List.mem_cons_self)
          have fits : copied ≤ 1024 := by simp only [LinuxUser.Pipe.peek, List.length_take] at hcop; omega
          have hsrc : pipeBytes y.machine l.ports.source = q.buffers.flatMap (·.bytes) := by
            simp [pipeBytes, queue]
          have swMem : w ∈ bufferWrites 0x4177e8 ((q.peek 1024).take copied) := by
            have swEq : sourceWrites r copied = bufferWrites 0x4177e8 ((q.peek 1024).take copied) := by
              simp only [sourceWrites, rBuffers, hsrc, LinuxUser.Pipe.peek, List.take_take, Nat.min_eq_left fits,
                scatterWrites, List.take_of_length_le (show ((q.buffers.flatMap (·.bytes)).take copied).length ≤ 1024 by simp; omega),
                List.append_nil]
            rwa [swEq] at hw
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp swMem
          have jLt : j < 1024 := by simp [bufferWrites] at hj; omega
          have wEq : (bufferWrites 0x4177e8 ((q.peek 1024).take copied))[j].1 = 0x4177e8 + j := by
            simp [bufferWrites, List.getElem_zipIdx]
          have locJ : ((0x4177e8 : BitVec 64) + BitVec.ofNat 64 j).toNat = 0x4177e8 + j := by
            change (4290536 + j % 18446744073709551616) % 18446744073709551616 = 4290536 + j; omega
          rw [wEq, ← locJ] at hW
          exact hBuf 0 (by decide) j jLt cell (by simpa using hX) hW
        calc memByte z.machine.external x
            = Memory.byte (Memory.space reader.mem) z.machine.external.backing x.toNat := by
              rw [memByte_kernel _ _ hx, zViewEq]
          _ = Memory.byte (Memory.space reader.mem) (ReadRequest.prepared reader 0x4177e8).backing x.toNat := by
              rw [hOut, beforeMem.2]
          _ = memByte (ReadRequest.prepared reader 0x4177e8) x := by
              rw [memByte_kernel _ _ hx, (ReadRequest.frame reader 0x4177e8).space]
          _ = memByte reader.mem x :=
              (ReadRequest.frame reader 0x4177e8).bytes x hx (fun w hw => hap w (List.mem_append_left _ hw))
      have zZeroEmpty : val.toInt = 0 → pipeBytes y.machine l.ports.source = [] := by
        split at hcase
        · rename_i hEmpty
          intro _
          have hNil : q.buffers = [] := List.isEmpty_iff.mp hEmpty
          simp [pipeBytes, queue, hNil]
        · obtain ⟨rfl, _⟩ := hcase
          intro hz
          by_cases z0 : q.consumedLength 1024 copied = 0
          · simp [z0] at hz; exact ((show Errno.EFAULT.result.toInt ≠ 0 by decide) hz).elim
          · have husedLe : q.consumedLength 1024 copied ≤ 1024 := (consumed_le q 1024 copied).1
            simp only [beq_iff_eq, z0, ↓reduceIte] at hz
            have hInt : (BitVec.ofNat 64 (q.consumedLength 1024 copied)).toInt = (q.consumedLength 1024 copied : Int) := by
              rw [BitVec.toInt_ofNat', Int.bmod_eq_of_le] <;> omega
            omega
      have outcome : ScalarReadOutcome l reader y.machine answers scope z.machine e r q copied val.toInt :=
        ⟨rReading, rBuffers, hCopy,
          ⟨_, call.ready, call.phase⟩, curBefore, beforePipes, zData.2.2.1, zData.2.2.2.1,
          saved, rlen, rdst, rdf, by rw [rval], zData.2.1, zZeroEmpty, zInj, hrule,
          zData.2.2.2.2.1, zData.2.2.2.2.2.1, zData.2.2.2.2.2.2.1, zData.2.2.2.2.2.2.2.1,
          zSpaces, zProcs, zData.2.2.2.2.2.2.2.2.1, zData.2.2.2.2.2.2.2.2.2,
          zNextPage, zMapped, zNoFile, zCur, resume.onlyTask (hMem val k' hR).2.1 call.alone,
          zSpaceEq, zExtra.1, zExtra.2.1, zExtra.2.2.1, zExtra.2.2.2.1, zExtra.2.2.2.2.1,
          zExtra.2.2.2.2.2, zFaultProc, zByteOut⟩
      exact next y.machine answers scope z.machine e r q copied val.toInt outcome

end ProvableZdr.Llama2c.ChatLoop.Prompt
