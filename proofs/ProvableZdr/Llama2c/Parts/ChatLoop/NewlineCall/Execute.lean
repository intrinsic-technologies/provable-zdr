import ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall.Path
import ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall.Transport
import ProvableZdr.Llama2c.ChatLoop.Output.PureFileTimers
import ProvableZdr.Llama2c.Main.Exit.WriterCredit

namespace ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall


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

/-- Preserve the invocation's log through every ordinary decision of a pure
    slice. This includes timer expiries and schedules before the next call. -/
theorem pureWithLog {l ds J visits p x entry acc dest}
    (hist : NativeReplies l entry (ds ++ p) acc)
    (seg : Chunk .pure l ds J visits dest p x) :
    Chunk .output l ds J visits (fun q y => dest q y ∧ NativeReplies l entry (ds ++ q) acc) p x := by
  obtain ⟨live, here, step⟩ := (logPure seg).ofPure (k := .output)
  refine ⟨live, here, fun h => ⟨(step h).1, fun stop next eff => ?_⟩⟩
  apply ((step h).2 stop next eff).imp_right
  rintro ⟨end_, log⟩
  exact ⟨end_, by simpa only [List.append_nil] using joinReplies hist log⟩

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



open Img ScratchDepth.Interior

private theorem withCurrent (t : Thread KernelData) : t.withStore t.cursor.store = t := by
  cases t with
  | mk _ _ _ c _ => cases c; rfl

/-- Continue at the physical endpoint of an pure instruction path. A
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
    have checked : PurePath l (t.withStack (t.stack ++ st)) (n + 1) := (stdioPurePath (l := l) walk rel.boundary member reach frames stack
      (mem ▸ cur.phys.kernel.filesApart)).1
    apply NativePrompt.bind (transportWithLog pure cur run (walk.append st) checked log)
    rintro q y ⟨⟨here, atEnd, time⟩, records⟩
    exact next here records time atEnd

open Img ScratchDepth.Interior

theorem mapEnd {l ds point src dest p x} (h : ChatSlice l ds point src p x)
    (next : ∀ {q y}, src q y → dest q y) : ChatSlice l ds point dest p x := by
  obtain ⟨live, here, go⟩ := h
  exact ⟨live, here, fun z => ⟨(go z).1, fun before moved eff =>
    ((go z).2 before moved eff).imp_right next⟩⟩

/-- Run the local epilogue through the actual RET. Any timer delivery is
    retained in the returned store while the saved register values and tag
    still identify the original output. -/
theorem finishPureEnd {l ds J visits p x t st entry rs dest B o v}
    (pure : PureTransport l ds) (cur : Cursor l ds J visits p x)
    (log : NativeReplies l entry (ds ++ p) rs) (exec : ExecWithin image B t o)
    (member : t.fn ∈ functions) (reach : Certificates.ChatCode.ReachExt.chatReach t.fn t.label)
    (empty : t.stack = []) (stack : ChatStack st) (run : Running x l.tid (t.withStack st))
    (ret : Thread.ret image st o = .next v)
    (next : ∀ {q y u}, Cursor l ds J visits q y → NativeReplies l entry (ds ++ q) rs →
      TimersExpired o.store y.machine.external →
      Thread.ret image st {o with store := y.machine.external} = .next u →
      Running y l.tid u → dest q y) :
    Chunk .output l ds J visits dest p x := by
  obtain ⟨n, u, _, walked, returned⟩ := exec
  obtain ⟨lastEmpty, last⟩ := step_done_withStack returned st
  have steps : StepsN image (n+1) (t.withStack st) v := by
    have path := walked.append st
    rw [empty, lastEmpty, List.nil_append] at path
    exact path.trans (.succ (last.trans ret) (.zero _))
  have full : Running x l.tid (t.withStack (t.stack ++ st)) := by simpa only [empty, List.nil_append] using run
  have rel := running_relation cur.agrees full
  have mem : t.cursor.store = x.machine.external := rel.store
  have path : PurePath l (t.withStack st) (n+1) := by
    have h := stdioPurePath (l := l) walked rel.boundary member reach (by rw [empty]; simp [Frames])
      stack (mem ▸ cur.phys.kernel.filesApart)
    change PurePath l (t.withStack (t.stack ++ st)) n ∧ PurePath l (t.withStack (t.stack ++ st)) (n+1) at h
    rw [empty, List.nil_append] at h
    intro i a b hi prefixSteps moved
    exact h.2 hi prefixSteps moved
  apply mapEnd (transportWithLog pure cur run steps path log)
  rintro q y ⟨⟨here, actual, time⟩, records⟩
  exact next here records (ret_store ret ▸ time) (retWithStore ret stack _) actual



/-- Execute a buffered FILE operation through its guarded return to the caller. -/
theorem runPureFile {l ds J c fn} {S : FnSpec KernelData} {key : S.Ctx} {cost post}
    (pure : PureTransport l ds)
    (verified : SatisfiesWithin image fn S cost)
    (entry : S.pre key c.args c.mem)
    (abi : ∀ o, S.post key o → c.Returns o)
    (member : fn ∈ functions) (reachable : ∀ b, Certificates.ChatCode.ReachExt.chatReach fn b)
    (finish : ∀ o k, S.post key o → o.values[22] = c.args[22] →
      TimersExpired o.store k → post {o with store := k} []) :
    Callee .output l ds J fn c post := by
  intro visits p x st t cur stack tie en running
  obtain ⟨start, o, entered, walked, result⟩ := verified key c.args c.mem entry
  have empty := Thread.enterFn_stack_eq entered
  rw [Thread.enterFn_stack (stack := []) st, entered] at en
  cases Option.some.inj en
  have df : o.values[22] = c.args[22] := by
    obtain ⟨F, b, hF, hb, rfl⟩ := Thread.enterFn_eq_some entered
    exact Compute.Forward.Run.returnedDF ProvableZdr.Llama2c.Basic.Direction.frozen hF hb walked
  obtain ⟨u, ret⟩ := tie.next (abi o result)
  have name : start.fn = fn := by
    obtain ⟨F, b, hF, hb, rfl⟩ := Thread.enterFn_eq_some entered
    rfl
  obtain ⟨live, atStart, step⟩ := finishPureEnd pure cur (entry := ds ++ p) .start walked
    (name ▸ member) (name ▸ reachable _) empty stack running ret
    (dest := fun q y => ∃ out rs u, NativeReplies l (ds ++ p) (ds ++ q) rs ∧ post out rs ∧
      Thread.ret image st out = .next u ∧ Running y l.tid u ∧ Cursor l ds J visits q y)
    (fun here log elapsed returned actual => ⟨_, [], _, log, finish _ _ result df elapsed, returned, actual, here⟩)
  exact ⟨live, atStart, fun h => ⟨⟨(step h).1, trivial⟩, (step h).2⟩⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall
