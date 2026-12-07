import ProvableZdr.Llama2c.ChatLoop.NativePrompt.ReturnGuard

namespace ProvableZdr.Llama2c.Parts.Chat.NativePrompt
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio

open Llama2c.Main.BuildTokenizerSampler

/-- Evidence on the untimed instruction path. A file-backed data page is
    protected even when the file-system tree is unchanged by a store. -/
def PurePath (l : Launch) (a : Thread KernelData) (n : Nat) : Prop :=
  ∀ {i u v}, i < n → StepsN Img.image i a u → u.step Img.image = .next v →
    Certificates.ChatCode.RegisteredExt.chatAllocMember u.fn ∧ Certificates.ChatCode.ReachExt.chatReach u.fn u.label ∧
    ChatStack u.stack ∧ u.fn ≠ "main" ∧
    (∀ {base s}, ThreadAt Img.instrs base u s → MallocReach.ordinaryPC s.RIP = true) ∧
    Ladder.FileSystemUnchanged {l.initial with external := u.cursor.store} {l.initial with external := v.cursor.store}

def PureTransport (l : Launch) (ds : List Decision) : Prop :=
  ∀ {J visits p x a b n}, Cursor l ds J visits p x → Running x l.tid a →
    StepsN Img.image (n+1) a b → PurePath l a (n+1) →
    Chunk .pure l ds J visits (fun q y => Cursor l ds J visits q y ∧
      Running y l.tid (b.withStore y.machine.external) ∧ TimersExpired b.cursor.store y.machine.external) p x

/-- The same prefix log and same physical RET are used by the callee post. -/
def Callee (mode : IOPath) (l : Launch) (ds : List Decision) (J : HeapState)
    (fn : String) (c : Call) (post : Public.Out → Public.Replies → Prop)
    (site : Public.Frames → State Img.image → Prop := fun _ _ => True) : Prop :=
  ∀ {visits p x st t}, Cursor l ds J visits p x → ChatStack st → ReturnGuard c st →
    Thread.enterFn Img.image fn c.args c.mem st = some t → Running x l.tid t →
    ScopedChunk mode l ds J visits (site st) (fun q y => ∃ o rs u,
      NativeReplies l (ds ++ p) (ds ++ q) rs ∧ post o rs ∧ Thread.ret Img.image st o = .next u ∧
      Running y l.tid u ∧ Cursor l ds J visits q y) p x

/-- All physical pages the callee can write are outside the file data pages. -/
def PrivateRanges (m : KernelData) (writes : List Range) : Prop :=
  ∀ r ∈ writes, ∀ a, r.1.toNat ≤ a → a < r.1.toNat + r.2 →
    ∀ page off, Memory.location (Memory.space m) a = some (page, off) → page ∉ m.fileSystem.pages

def Writer (l : Launch) (ds : List Decision) : Prop :=
  ∀ {J c sp}, let a : PipeWrite.Writer := ⟨c, 1, l.ports.sink, sp, l.tid⟩
    PipeWrite.WriterEntry a → WriteRequest.file c = Musl.Stdio.stdout →
    PrivateRanges c.mem (WriteRequest.footprint c) →
    (∀ prior k, TimersExpired (WriteRequest.prepared c) prior → PhaseChanged prior k l.tid →
      (Spec.Llama2c.pipeBytes {l.initial with external := k} l.ports.sink).length +
        stderrPending {l.initial with external := k} + WriteRequest.byteCount c ≤ Spec.Llama2c.outMax) →
    Callee .output l ds J "__stdio_write" c (PipeWrite.pipeWriteSpec.post a)
      (fun st y => ∀ e, PendingPipe l y.machine e → ∃ regs, WriterSite l y e c regs st sp)

def Probe (l : Launch) (ds : List Decision) : Prop :=
  ∀ {J c sp epoch}, let a : Output.FirstProbe.Context := ⟨c, l, sp, epoch⟩
    Output.FirstProbe.Room a → word c.args 7 = Musl.Stdio.stdout →
    PrivateRanges c.mem (StdoutWrite.writes c) →
    (∀ before m child, Output.FirstProbe.Probed a before m →
      StdoutWrite.Child c LinuxUser.Syscalls.Errno.ENOTTY.result m child →
      PrivateRanges child.mem (WriteRequest.footprint child) ∧
        ∀ prior k, TimersExpired (WriteRequest.prepared child) prior → PhaseChanged prior k l.tid →
          (Spec.Llama2c.pipeBytes {l.initial with external := k} l.ports.sink).length +
            stderrPending {l.initial with external := k} + WriteRequest.byteCount child ≤ Spec.Llama2c.outMax) →
    Callee .output l ds J "__stdout_write" c (Output.FirstProbe.spec.post a)
      (fun st y => ∀ task e, y.machine.external.current = some l.tid → y.machine.external.task? l.tid = some task → task.phase = .syscall e →
        ¬ PendingPipe l y.machine e → ∃ regs, ProbeSite l y e c regs st)

/-- Normalized guide, assistant and decoded-piece arguments for the same printf.
    Heap strings and tokenizer byte cells use the actual caller's CString. -/
structure PrintEntry (l : Launch) (entry : KernelState) (J : HeapState) (c : Call)
    (kind : GuidePrintfKind) (phase : ChatInputPhase) : Prop where
  abi : Print.Entry c
  format : word c.args 7 = kind.formatPtr
  text : ∀ ptr bs, kind = .piece ptr bs → word c.args 6 = ptr ∧ ptr ≠ 0 ∧
    CString c.mem ptr bs ∧ PieceSrcAway entry (Alloc.sp (chatCaller entry) - 8) ptr (bs.length + 1) ∧ bs.length ≤ 32
  fs : word c.args 53 = 0x418078
  df : c.args[22].get 1 = 0
  rsp : c.rsp = (mainBase entry + 968) - 3360
  persistent : ChatPersistent l entry c.mem
  stdio : PipeStdioInv l (FileHeap.owns J) [] {l.initial with external := c.mem}
  input : ChatInputAt l {l.initial with external := c.mem} phase
  task : CallsTaskEntry c.mem l.tid
  budget : Loop.pipeSpent l c.mem + kind.emitted.length ≤ Spec.Llama2c.outMax

structure Printed (l : Launch) (entry : KernelState) (J : HeapState) (c : Call)
    (kind : GuidePrintfKind) (phase : ChatInputPhase) (o : Public.Out) (rs : Public.Replies) : Prop where
  abi : c.Returns o
  df : o.values[22] = c.args[22]
  history : Public.history.holds rs
  persistent : ChatPersistent l entry o.store
  stdio : PipeStdioInv l (FileHeap.owns J) [] {l.initial with external := o.store}
  input : ChatInputAt l {l.initial with external := o.store} phase
  task : CallsTaskEntry o.store l.tid
  budget : Loop.pipeSpent l o.store ≤ Loop.pipeSpent l c.mem + kind.emitted.length
  kept : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) c.mem o.store
  space : o.store.currentSpace? = c.mem.currentSpace?
  fs : o.store.fileSystem = c.mem.fileSystem

def Printf (l : Launch) (ds : List Decision) : Prop :=
  ∀ {J c kind phase}, PrintEntry l (atPrefix l ds) J c kind phase →
    Callee .output l ds J "printf" c (Printed l (atPrefix l ds) J c kind phase)

/-- Enter block 9 with the scalar call's real operands. Stop at block 10
    with the reply record for this call, including a zero-byte or failed read. -/
def Scalar (l : Launch) (ds : List Decision) : Prop :=
  ∀ {J visits p x reader w regs stack}, Cursor l ds J visits p x → ChatStack stack →
    Prompt.ScalarReadEnv l reader → ReadRequest.Input reader (FileKind.buffer Musl.Stdio.stdin .stdin) 0 →
    let m := ReadRequest.prepared reader (FileKind.buffer Musl.Stdio.stdin .stdin)
    let t := ReadRequest.atSite true w m stack
    Running x l.tid t → t.blockStep Img.image = .kernel regs m (.block "__stdio_read" 9 10 stack) →
    ReadRequest.Request reader (FileKind.buffer Musl.Stdio.stdin .stdin) 0 True regs →
    ScopedChunk .input l ds J visits
      (fun y => ∀ e, PendingPipe l y.machine e → ∃ live sp, RefillSite l y e reader live stack sp ∧
        callNumber live = callNumber regs ∧
        ∀ i (hi : i < Reg.count), Live (Img.Fn.__stdio_read.live 9) i → live[i] = regs[i])
      (fun q y => ∃ before answers u e req pipe copied value,
      NativeReplies l (ds ++ p) (ds ++ q) [(before, .reply answers)] ∧
      Prompt.ScalarReadOutcome l reader before answers u y.machine e req pipe copied value ∧
      Running y l.tid ((ReadReply.fromKernel true u y.machine.external).withStack stack) ∧ Cursor l ds J visits q y) p x

end ProvableZdr.Llama2c.Parts.Chat.NativePrompt
