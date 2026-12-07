import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.PurePath
import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.Segments
import ProvableZdr.Llama2c.Main.Exit.WriterCredit
import ProvableZdr.Llama2c.Musl.Stdio.PrintArrival

namespace ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat Parts.Chat.NativePrompt
open Img ScratchDepth.Interior

private theorem withCurrent (t : Thread KernelData) : t.withStore t.cursor.store = t := by
  cases t with
  | mk _ _ _ c _ => cases c; rfl

/-- Continue at the physical endpoint of an ordinary in-formatter path. A
    zero-length path uses the current cursor and consumes no decision. -/
theorem followSteps {l ds J visits p x t u n st entry rs dest}
    (pure : PureTransport l ds) (cur : Cursor l ds J visits p x)
    (log : NativeReplies l entry (ds ++ p) rs)
    (walk : StepsN image n t u) (member : t.fn ∈ functions)
    (reach : Certificates.ChatCode.ReachExt.chatReach t.fn t.label) (frames : Frames t.stack)
    (stack : ChatStack st) (run : Running x l.tid (t.withStack (t.stack ++ st)))
    (next : ∀ {q y}, Cursor l ds J visits q y → NativeReplies l entry (ds ++ q) rs →
      TimersExpired u.cursor.store y.machine.external →
      Running y l.tid ((u.withStack (u.stack ++ st)).withStore y.machine.external) →
      Chunk .output l ds J visits dest q y) :
    Chunk .output l ds J visits dest p x := by
  have rel := running_relation cur.agrees run
  have mem : t.cursor.store = x.machine.external := rel.store
  cases n with
  | zero =>
    cases walk
    apply next cur log (mem ▸ TimersExpired.refl _)
    rw [← mem]
    exact (withCurrent (t.withStack (t.stack ++ st))).symm ▸ run
  | succ n =>
    have checked : PurePath l (t.withStack (t.stack ++ st)) (n + 1) := (formatterPurePath (l := l) walk rel.boundary member reach frames stack
      (mem ▸ cur.phys.kernel.filesApart)).1
    apply NativePrompt.bind (transportWithLog pure cur run (walk.append st) checked log)
    rintro q y ⟨⟨here, atEnd, time⟩, records⟩
    exact next here records time atEnd

/-- Run the variadic entry up to the actual vfprintf call. Its register vector,
    original frame, elapsed timers and reply prefix refer to this invocation. -/
theorem printfEntryThen {l ds J visits p x c st t entry rs dest}
    (pure : PureTransport l ds) (cur : Cursor l ds J visits p x)
    (log : NativeReplies l entry (ds ++ p) rs) (abi : Print.Entry c)
    (stack : ChatStack st) (en : Thread.enterFn image "printf" c.args c.mem st = some t)
    (run : Running x l.tid t)
    (next : ∀ {q y inner u}, Print.Arrived c false inner → Cursor l ds J visits q y →
      NativeReplies l entry (ds ++ q) rs → TimersExpired inner.mem y.machine.external →
      Thread.enterFn image "vfprintf" inner.args y.machine.external (Print.frames false st) = some u →
      Running y l.tid u → Chunk .output l ds J visits dest q y) :
    Chunk .output l ds J visits dest p x := by
  obtain ⟨inner, arrived⟩ := Print.arrival abi false
  obtain ⟨a, b, start, child, n, _, walk⟩ := arrived.path
  change Thread.enterFn image "printf" c.args c.mem [] = some a at start
  have outer : a.stack = [] := Thread.enterFn_stack_eq start
  have innerStack := Thread.enterFn_stack_eq child
  have atEntry : a.withStack (a.stack ++ st) = t := by
    rw [outer, List.nil_append]
    rw [Thread.enterFn_stack (stack := []) st, start] at en
    exact Option.some.inj en
  have name : a.fn = "printf" := by
    obtain ⟨_, _, _, _, rfl⟩ := Thread.enterFn_eq_some start
    rfl
  apply followSteps pure cur log walk (name ▸ (by decide : "printf" ∈ functions))
    (by rw [name]; trivial) (by rw [outer]; simp [Frames]) stack (atEntry.symm ▸ run)
  intro q y here records time actual
  have entered : Thread.enterFn image "vfprintf" inner.args inner.mem (Print.frames false st) =
      some (b.withStack (b.stack ++ st)) := by
    rw [Thread.enterFn_stack (stack := Print.frames false []) (Print.frames false st), child, innerStack]
    rfl
  exact next arrived here records (Thread.enterFn_store child ▸ time) (Llama2c.Main.Exit.enterOn entered _) actual

end ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf
