import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Calls

namespace ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat
open Parts.Chat.NativePrompt

/-- Join the log of an inner callback onto the invocation log. The index of
    the first decision after the callback is its actual physical prefix. -/
theorem joinReplies {l a b c left right}
    (h : NativeReplies l a b left) (k : NativeReplies l b c right) :
    NativeReplies l a c (left ++ right) := by
  induction k with
  | start => simpa using h
  | step prev d ih =>
    have moved := ih.step d
    cases d <;> simpa only [replyAfter, List.append_assoc] using moved

/-- A pure slice can only have a running user thread at a live prefix. -/
theorem runningOfPure {l x} (i : Inspection .pure l x) :
    ∃ t, Running x l.tid t := by
  rcases i.phase with run | pend
  · exact run
  · obtain ⟨f, site, cont, stack, regs, call⟩ := pend
    obtain ⟨task, e, found, phase, _⟩ := call.entry
    by_cases hp : PendingPipe l x.machine e
    · exact False.elim (i.pipe e hp)
    · exact False.elim (i.other e ⟨f, site, cont, stack, regs, call⟩ hp ⟨task, found, phase⟩)

/-- Preserve the invocation's log through every ordinary decision of a pure
    slice. This includes timer expiries and schedules before the next call. -/
theorem pureWithLog {l ds J visits p x entry acc dest}
    (hist : NativeReplies l entry (ds ++ p) acc)
    (seg : Chunk .pure l ds J visits dest p x) :
    Chunk .output l ds J visits (fun q y => dest q y ∧ NativeReplies l entry (ds ++ q) acc) p x := by
  obtain ⟨live, start, go⟩ := seg
  refine ⟨fun q y => live q y ∧ NativeReplies l entry (ds ++ q) acc, ⟨start, hist⟩, ?_⟩
  rintro q y ⟨here, log⟩
  obtain ⟨⟨cur, i⟩, step⟩ := go here
  refine ⟨⟨cur, i.ofPure⟩, ?_⟩
  intro d z before moved eff
  have log' : NativeReplies l entry (ds ++ (q ++ [d])) acc := by
    obtain ⟨t, run⟩ := runningOfPure i
    cases d <;> try exact (List.append_assoc ..) ▸ log.step _
    case reply answers =>
      obtain ⟨task, found, user⟩ := run.user
      rw [vm_reject (engine_reply_user answers run.current found user)] at moved
      contradiction
  exact (step before moved eff).imp (fun h => ⟨h, log'⟩) (fun h => ⟨h, log'⟩)

/-- Lift a pure instruction path to a physical slice while retaining the log
    of every previously completed callback. -/
theorem transportWithLog {l ds J visits p x a b n entry acc}
    (pure : PureTransport l ds) (cur : Cursor l ds J visits p x)
    (run : Running x l.tid a) (path : StepsN Img.image (n+1) a b)
    (inspected : PurePath l a (n+1)) (log : NativeReplies l entry (ds ++ p) acc) :
    Chunk .output l ds J visits (fun q y =>
      (Cursor l ds J visits q y ∧ Running y l.tid (b.withStore y.machine.external) ∧
        TimersExpired b.cursor.store y.machine.external) ∧ NativeReplies l entry (ds ++ q) acc) p x :=
  pureWithLog log (pure cur run path inspected)

/-- Invoke a native callback under the formatter's stack and continue with
    the very output and return thread selected by that callback. -/
theorem calleeThen {l ds J visits p x c fn post site dest entry acc st t}
    (body : Callee .output l ds J fn c post site) (cur : Cursor l ds J visits p x)
    (stack : ChatStack st) (guard : ReturnGuard c st) (en : Thread.enterFn Img.image fn c.args c.mem st = some t)
    (run : Running x l.tid t) (log : NativeReplies l entry (ds ++ p) acc)
    (next : ∀ {q y o rs u}, NativeReplies l entry (ds ++ q) (acc ++ rs) → post o rs →
      Thread.ret Img.image st o = .next u → Running y l.tid u → Cursor l ds J visits q y →
      Chunk .output l ds J visits dest q y) :
    Chunk .output l ds J visits dest p x := by
  apply NativePrompt.bind (ScopedChunk.chunk (body cur stack guard en run))
  rintro q y ⟨o, rs, u, childLog, result, returned, atCaller, cur'⟩
  exact next (joinReplies log childLog) result returned atCaller cur'

end ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf
