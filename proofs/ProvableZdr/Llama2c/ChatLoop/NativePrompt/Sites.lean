import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Prefix
import ProvableZdr.Llama2c.Main.Exit.Write
import ProvableZdr.Llama2c.Pipe.Device

namespace ProvableZdr.Llama2c.Parts.Chat.NativePrompt
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio

open LinuxUser.Syscalls LinuxUser.Syscalls.Files Spec.Llama2c

/-- Operands from the pending VM call, linked to the task's syscall entry. -/
structure Capture (e : SyscallEntry) (regs : Regs) : Prop where
  number : e.context.get .rax &&& 0xffffffff = callNumber regs
  args : pipeArgs e = callArguments regs

theorem Capture.atPending {x : State Img.image} {tid fn site cont stack regs task e}
    (p : PendingCall x tid fn site cont stack regs)
    (found : x.machine.external.task? tid = some task) (phase : task.phase = .syscall e) : Capture e regs := by
  obtain ⟨_, _, found', phase', nr, args, _⟩ := p.entry
  cases Option.some.inj (found'.symm.trans found)
  cases phase'.symm.trans phase
  exact ⟨nr, args⟩

structure RefillSite (l : Launch) (x : State Img.image) (e : SyscallEntry)
    (reader : Call) (regs : Regs) (stack : Public.Frames) (sp : AddressSpace) : Prop where
  pending : PendingCall x l.tid "__stdio_read" 9 10 stack regs
  capture : Capture e regs
  request : ReadRequest.Request reader (FileKind.buffer Musl.Stdio.stdin .stdin) 0 True regs
  file : FileRep reader.mem Musl.Stdio.stdin .stdin
  space : Memory.space x.machine.external = Memory.space reader.mem
  selected : x.machine.external.currentSpace? = some sp
  mapped : ∀ a p off, Memory.location (Memory.space x.machine.external) a = some (p, off) →
    p < x.machine.external.backing.nextPage

/-- Pull the reader entry FILE representation across its spills and any timers
    while the kernel is still waiting. No reply decision occurs in this lemma. -/
theorem RefillSite.atPending {l x reader regs stack task e prior sp}
    (pending : PendingCall x l.tid "__stdio_read" 9 10 stack regs)
    (found : x.machine.external.task? l.tid = some task) (phase : task.phase = .syscall e)
    (env : Prompt.ScalarReadEnv l reader) (ready : TimersExpired (ReadRequest.prepared reader 0x4177e8) prior)
    (parked : PhaseChanged prior x.machine.external l.tid) (selected : x.machine.external.currentSpace? = some sp)
    (req : ReadRequest.Request reader (FileKind.buffer Musl.Stdio.stdin .stdin) 0 True regs) :
    RefillSite l x e reader regs stack sp := by
  have mem := parked.memory (parked.current.symm.trans pending.current)
  have view : Memory.space x.machine.external = Memory.space reader.mem :=
    (congrArg (·.getD {}) (mem.1.trans ready.memory.1)).trans (ReadRequest.frame reader 0x4177e8).space
  have pages : x.machine.external.backing.nextPage = reader.mem.backing.nextPage := by
    rw [mem.2.trans ready.memory.2.1]
    exact (ReadRequest.frame reader 0x4177e8).nextPage
  exact ⟨pending, .atPending pending found phase, req, env.file, view, selected,
    fun a p off loc => pages ▸ env.mapped a p off (view ▸ loc)⟩

theorem RefillSite.certificate {l x e c regs stack sp} (h : RefillSite l x e c regs stack sp) :
    ∃ r : PipeRequest l x.machine e, r.writing = false ∧ r.space = sp ∧ r.buffers = [⟨0x4177e8, 1024⟩] := by
  have nr : pipeNumber e = Spec.Llama2c.SYS_read := by rw [pipeNumber, h.capture.number, h.request.nr]; rfl
  have fd : (pipeArgs e).arg1 = 0 := h.capture.args ▸ h.request.descriptor
  have ptr : (pipeArgs e).arg2 = 0x4177e8 := h.capture.args ▸ h.request.base
  have len : (pipeArgs e).arg3 = 1024 := h.capture.args ▸ h.request.length
  have bs : scalarBuffers e = [⟨0x4177e8, 1024⟩] := by rw [scalarBuffers, ptr, len]; rfl
  refine ⟨⟨sp, h.selected, false, scalarBuffers e, .read nr fd, ?_, by simp, by simp⟩, rfl, rfl, bs⟩
  rw [bs]
  refine ⟨?_, trivial⟩
  let n := min 1024 (pipeBytes x.machine l.ports.source).length
  have bound : n ≤ 1024 := Nat.min_le_left ..
  intro _
  change AddressSpace.isUserRange 0x4177e8 n = true ∧ sp.accessiblePrefix x.machine.external.backing .write 0x4177e8 n = n
  constructor
  · simp only [AddressSpace.isUserRange, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by decide, Nat.le_trans bound (by decide)⟩
  · have writable : Writable Img.code x.machine.external (0x4177e8 : BitVec 64) 1024 :=
      ⟨h.file.bufWrite.1, Accessible.of_space' h.space h.file.bufWrite.2.1,
        fun a ha => Apart.of_space' h.space (h.file.bufWrite.2.2 a ha)⟩
    have part := writable.sub (b := (0x4177e8 : BitVec 64)) (k := n) (Nat.le_refl _) (Nat.add_le_add_left bound _)
    have full := accessiblePrefix_of_accessible x.machine.external (0x4177e8 : BitVec 64) n .Memory_Write
      (.inr rfl) part.2.1 part.1 h.mapped
    change (Memory.space x.machine.external).accessiblePrefix x.machine.external.backing .write 0x4177e8 n = n at full
    rwa [show Memory.space x.machine.external = sp from congrArg (·.getD {}) h.selected] at full

structure WriterSite (l : Launch) (x : State Img.image) (e : SyscallEntry)
    (c : Call) (regs : Regs) (stack : Public.Frames) (sp : AddressSpace) : Prop where
  pending : PendingCall x l.tid "__stdio_write" 11 12 stack regs
  capture : Capture e regs
  request : WriteRequest.Request c 1 (WriteRequest.iovAddr c) (WriteRequest.iovCount c)
    (WriteRequest.buffered c + WriteRequest.count c) regs
  buffers : WriteRequest.Buffers c x.machine.external sp (WriteRequest.outputBytes c)
  short : WriteRequest.byteCount c ≤ 4096
  credit : Nonempty (WriteCharge l x.machine e (WriteRequest.byteCount c))

/-- Recover the actual iovecs from the prepared writer store at block 11.
    The charge includes the other FILE's pending bytes before the writev reply. -/
theorem WriterSite.atPending {l x c regs stack task e sp prior}
    (pend : PendingCall x l.tid "__stdio_write" 11 12 stack regs)
    (found : x.machine.external.task? l.tid = some task) (phase : task.phase = .syscall e)
    (entry : PipeWrite.WriterEntry ⟨c, 1, l.ports.sink, sp, l.tid⟩)
    (time : TimersExpired (WriteRequest.prepared c) prior) (parked : PhaseChanged prior x.machine.external l.tid)
    (req : WriteRequest.Request c 1 (WriteRequest.iovAddr c) (WriteRequest.iovCount c)
      (WriteRequest.buffered c + WriteRequest.count c) regs)
    (paid : (pipeBytes x.machine l.ports.sink).length + stderrPending x.machine + WriteRequest.byteCount c ≤
      Spec.Llama2c.outMax) : WriterSite l x e c regs stack sp := by
  have capture := Capture.atPending pend found phase
  have fd : (pipeArgs e).arg1 = 1 := capture.args ▸ req.descriptor
  obtain ⟨buffers, _⟩ := entry.pipe.pending entry.source entry.input time parked pend.current req
  refine ⟨pend, capture, req, buffers, entry.pipe.short, ⟨0, WriteRequest.byteCount c, by simp, ?_⟩⟩
  simpa only [fd, ite_true, Nat.add_zero] using paid

theorem WriterSite.certificate {l x e c v st sp} (h : WriterSite l x e c v st sp)
    (phys : Parts.Chat.ChatPhysInv l x.machine) (pend : PendingPipe l x.machine e) :
    ∃ r : PipeRequest l x.machine e, r.writing = true ∧ r.space = sp ∧ r.buffers = WriteRequest.entries c := by
  obtain ⟨credit⟩ := h.credit
  obtain ⟨r, writing, buffers, _⟩ := Llama2c.Main.Exit.stdoutTurn (Llama2c.Pipe.device l) pend
    phys.pipe phys.safe phys.kernel.pipeQuiet h.buffers
    (by rw [pipeNumber, h.capture.number, h.request.number]; rfl)
    (h.capture.args ▸ h.request.descriptor) (h.capture.args ▸ h.request.iovec)
    (h.capture.args ▸ h.request.length) h.short credit
  exact ⟨r, writing, Option.some.inj (r.selected.symm.trans h.buffers.selected), buffers⟩

structure ProbeSite (l : Launch) (x : State Img.image) (e : SyscallEntry)
    (c : Call) (regs : Regs) (stack : Public.Frames) : Prop where
  pending : PendingCall x l.tid "__stdout_write" 2 3 stack regs
  capture : Capture e regs
  operands : StdoutWrite.Operands c regs

theorem ProbeSite.atPending {l x c orig regs stack task e}
    (pend : PendingCall x l.tid "__stdout_write" 2 3 stack regs)
    (found : x.machine.external.task? l.tid = some task) (phase : task.phase = .syscall e)
    (args : StdoutWrite.Operands c orig) (number : callNumber regs = callNumber orig)
    (live : ∀ i (hi : i < Reg.count), Live (Img.Fn.__stdout_write.live 2) i → regs[i] = orig[i]) :
    ProbeSite l x e c regs stack :=
  ⟨pend, .atPending pend found phase, args.capture number live⟩

inductive IOPath where | pure | input | output

def PipeSite (k : IOPath) (l : Launch) (x : State Img.image) (e : SyscallEntry) : Prop :=
  match k with
  | .pure => False
  | .input => ∃ c regs st sp, RefillSite l x e c regs st sp
  | .output => ∃ c regs st sp, WriterSite l x e c regs st sp

def OtherSite (k : IOPath) (l : Launch) (x : State Img.image) (e : SyscallEntry) : Prop :=
  match k with
  | .output => ∃ c regs st, ProbeSite l x e c regs st
  | _ => False

/-- Evidence for one accepted eventless run. Pure and syscall owners supply the
    original lifted instruction. A retry can instead supply its physical effect. -/
inductive RunCase (l : Launch) (x y : State Img.image) (u : Thread KernelData) : Prop where
  | next {v} (step : u.step Img.image = .next v)
  | syscall {args mem f F site cont stack}
      (step : u.step Img.image = .kernel args mem (.block f site cont stack))
      (siteProof : SysCall Img.image f F site cont)
  | residual (preserves : Parts.Chat.ChatPhysInv l x.machine → Parts.Chat.ChatPhysInv l y.machine)

structure Inspection (k : IOPath) (l : Launch) (x : State Img.image) : Prop extends Labels l x where
  pipe : ∀ e, PendingPipe l x.machine e → PipeSite k l x e
  other : ∀ e, ChatPending l x → ¬ PendingPipe l x.machine e →
    (∃ t, x.machine.external.task? l.tid = some t ∧ t.phase = .syscall e) → OtherSite k l x e
  decode : ChatDecode l x
  writes : ChatWrites l x
  phase : (∃ u, Running x l.tid u) ∨ ChatPending l x
  runCase : ∀ {u i y}, Running x l.tid u →
    (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y [] → RunCase l x y u

theorem Inspection.ofPure {k l x} (i : Inspection .pure l x) : Inspection k l x :=
  ⟨i.toLabels, fun e h => (i.pipe e h).elim, fun e h hn ht => (i.other e h hn ht).elim,
    i.decode, i.writes, i.phase, i.runCase⟩

theorem Inspection.source {k l x} (i : Inspection k l x) (phys : Parts.Chat.ChatPhysInv l x.machine) : Source l x := by
  have probe {e} (h : OtherSite k l x e) : ∃ c regs st, ProbeSite l x e c regs st := by
    cases k with
    | pure | input => exact False.elim h
    | output => exact h
  refine ⟨i.toLabels, ⟨?_, ?_⟩, i.decode, i.writes, i.phase, ?_, ?_⟩
  · intro e pend
    have h := i.pipe e pend
    cases k with
    | pure => exact False.elim h
    | input =>
      obtain ⟨_, _, _, _, r⟩ := h
      exact ⟨r.certificate.choose⟩
    | output =>
      obtain ⟨_, _, _, _, r⟩ := h
      exact ⟨(r.certificate phys pend).choose⟩
  · intro e pend notPipe reached
    obtain ⟨_, _, _, h⟩ := probe (i.other e pend notPipe reached)
    exact .ioctl (h.capture.number.trans h.operands.number)
      ((congrArg RawArguments.arg1 h.capture.args).trans h.operands.fd)
      ((congrArg RawArguments.arg2 h.capture.args).trans h.operands.command)
  · intro e pend notPipe reached nr
    obtain ⟨_, _, _, h⟩ := probe (i.other e pend notPipe reached)
    rw [h.capture.number, h.operands.number] at nr
    contradiction
  · intro u inputs y ag run noNext go
    cases i.runCase run go with
    | next step => exact (noNext _ step).elim
    | syscall step site =>
      obtain ⟨_, actual, _, changed, _, pending, _⟩ := ag.run_call Img.instrs run step site inputs
      rw [go] at actual
      cases actual
      obtain ⟨task, e, found, phase, _⟩ := pending.entry
      exact phys.of_phaseChanged run.current changed ⟨task, found, .inr ⟨e, phase⟩⟩
    | residual preserves => exact preserves phys

/-- A local segment exports the native operands at *each* pending prefix.
    The original heap and exact visit count are parameters of every live state. -/
abbrev Chunk (k : IOPath) (l : Launch) (ds : List Decision) (J : HeapState) (visits : Nat) :=
  ChatSlice l ds (fun p x => Cursor l ds J visits p x ∧ Inspection k l x)

theorem Chunk.ofPure {k l ds J visits dest p x} (seg : Chunk .pure l ds J visits dest p x) :
    Chunk k l ds J visits dest p x := by
  obtain ⟨live, start, step⟩ := seg
  exact ⟨live, start, fun h => ⟨⟨(step h).1.1, (step h).1.2.ofPure⟩, (step h).2⟩⟩

/-- A syscall owner also identifies its own call and return stack at waiting states. -/
abbrev ScopedChunk (k : IOPath) (l : Launch) (ds : List Decision) (J : HeapState) (visits : Nat)
    (site : State Img.image → Prop) :=
  ChatSlice l ds (fun p x => (Cursor l ds J visits p x ∧ Inspection k l x) ∧ site x)

theorem ScopedChunk.chunk {k l ds J visits site dest p x}
    (seg : ScopedChunk k l ds J visits site dest p x) : Chunk k l ds J visits dest p x := by
  obtain ⟨live, start, step⟩ := seg
  exact ⟨live, start, fun h => ⟨(step h).1.1, (step h).2⟩⟩

theorem covered {k l ds J visits dest p x H} (c : Chunk k l ds J visits dest p x)
    (cap : visits ≤ 512) (pureLocal : ChatPureLocal) :
    Leg l ds H dest p x := by
  obtain ⟨live, atStart, step⟩ := c
  refine ⟨live, atStart, fun h => ?_⟩
  obtain ⟨⟨cur, i⟩, go⟩ := step h
  exact ⟨cur.point (i.source cur.phys) cap pureLocal, go⟩

end ProvableZdr.Llama2c.Parts.Chat.NativePrompt
