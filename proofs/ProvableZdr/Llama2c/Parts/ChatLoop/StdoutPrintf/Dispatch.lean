import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.ProbeTimers
import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.Leaf

namespace ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat Parts.Chat.NativePrompt
open Img ScratchDepth.Interior PipeWrite
set_option maxHeartbeats 800000

/-- The stderr contribution is charged at the actual pre-reply kernel store. -/
def CallbackCredit (l : Launch) (c : Call) : Prop :=
  ∀ prior k, TimersExpired (WriteRequest.prepared c) prior → PhaseChanged prior k l.tid →
    (Spec.Llama2c.pipeBytes {l.initial with external := k} l.ports.sink).length +
      stderrPending {l.initial with external := k} + WriteRequest.byteCount c ≤ Spec.Llama2c.outMax

private theorem creditTimers {l v m k} (time : TimersExpired m k)
    (h : CallbackCredit l ⟨v,m⟩) : CallbackCredit l ⟨v,k⟩ := by
  have eq : WriteRequest.byteCount ⟨v,k⟩ = WriteRequest.byteCount ⟨v,m⟩ := by
    clear h
    induction time with
    | refl => rfl
    | expire _ _ _ _ _ ih => exact ih
  intro prior z last phase
  rw [eq]
  exact h prior z (transTime (preparedTimers ⟨v,m⟩ time) last) phase

/-- Invoke the writer premise at the retimed native entry. Feed its return
    into the nominal renderer continuation, retaining the physical reply. -/
theorem writerThen {l ds J visits p x c st sp t entry rs dest}
    (writer : Writer l ds) (cur : Cursor l ds J visits p x)
    (log : NativeReplies l entry (ds ++ p) rs)
    (ready : WriterEntry ⟨c, 1, l.ports.sink, sp, l.tid⟩)
    (target : WriteRequest.file c = stdout) (credit : CallbackCredit l c)
    (time : TimersExpired c.mem x.machine.external) (stack : ChatStack st) (guard : ReturnGuard c st)
    (en : Thread.enterFn image "__stdio_write" c.args x.machine.external st = some t)
    (run : Running x l.tid t)
    (next : ∀ {q y o childLog u}, NativeReplies l entry (ds ++ q) (rs ++ childLog) →
      pipeWriteSpec.post ⟨c, 1, l.ports.sink, sp, l.tid⟩ o childLog →
      Thread.ret image st o = .next u → Running y l.tid u → Cursor l ds J visits q y →
      dest q y) :
    Chunk .output l ds J visits dest p x := by
  obtain ⟨v, m⟩ := c
  have actual := writerEntryTimers time ready
  have privateWrites := writerPrivate (l := l) actual cur.phys.kernel.filesApart
  apply mapEnd (ScopedChunk.chunk (writer actual target privateWrites (creditTimers time credit) cur stack (guardTimers (c := ⟨v, _⟩) time guard) en run))
  rintro q y ⟨o, childLog, u, records, post, ret, back, cursor⟩
  exact next (joinReplies log records) (writerPostBeforeTimers time post) ret back cursor

/-- Invoke the first-use probe at the live store, supplying a private
    footprint and a credit for every ENOTTY child that it can reach. -/
theorem probeThen {l ds J visits p x c st sp epoch t entry rs dest}
    (probe : Probe l ds) (cur : Cursor l ds J visits p x)
    (log : NativeReplies l entry (ds ++ p) rs)
    (ready : Output.FirstProbe.Room ⟨c, l, sp, epoch⟩)
    (target : word c.args 7 = stdout) (scratch : Writable code c.mem (c.rsp - 16) 8)
    (credit : ∀ before m child, Output.FirstProbe.Probed ⟨c, l, sp, epoch⟩ before m →
      StdoutWrite.Child c Syscalls.Errno.ENOTTY.result m child → CallbackCredit l child)
    (time : TimersExpired c.mem x.machine.external) (stack : ChatStack st) (guard : ReturnGuard c st)
    (en : Thread.enterFn image "__stdout_write" c.args x.machine.external st = some t)
    (run : Running x l.tid t)
    (next : ∀ {q y o childLog u}, NativeReplies l entry (ds ++ q) (rs ++ childLog) →
      Output.FirstProbe.spec.post ⟨c, l, sp, epoch⟩ o childLog →
      Thread.ret image st o = .next u → Running y l.tid u → Cursor l ds J visits q y →
      dest q y) :
    Chunk .output l ds J visits dest p x := by
  obtain ⟨v, initial⟩ := c
  have actual := probeRoomTimers time ready
  have view := congrArg (·.getD {}) time.memory.1
  have w : Writable code x.machine.external ((⟨v, initial⟩ : Call).rsp-16) 8 :=
    ⟨scratch.1, Accessible.of_space' view scratch.2.1, fun a ha => Apart.of_space' view (scratch.2.2 a ha)⟩
  have parent := probePrivate actual cur.phys.kernel.filesApart w
  apply mapEnd (ScopedChunk.chunk (probe actual target parent (fun before m child reached args =>
    ⟨probeChildPrivate actual cur.phys.kernel.filesApart reached args,
      credit before m child (probedBeforeTimers time reached) (childBeforeTimers args)⟩)
    cur stack (guardTimers (c := ⟨v, _⟩) time guard) en run))
  rintro q y ⟨o, childLog, u, records, post, ret, back, cursor⟩
  exact next (joinReplies log records) (probePostBeforeTimers time post) ret back cursor

end ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf
