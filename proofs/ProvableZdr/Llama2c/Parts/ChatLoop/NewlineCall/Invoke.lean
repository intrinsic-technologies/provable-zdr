import ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall.Callback

namespace ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat NativePrompt Img

abbrev ReturnedAt {l : Launch} {ds start : List Decision} {J : HeapState} {visits : Nat} {st : Public.Frames} (post : Public.Out → Public.Replies → Prop) : ChatPred :=
  fun q y => ∃ o rs u, NativeReplies l (ds ++ start) (ds ++ q) rs ∧ post o rs ∧
    Thread.ret image st o = .next u ∧ Running y l.tid u ∧ Cursor l ds J visits q y

theorem scope {l ds J visits dest p x} (s : Chunk .output l ds J visits dest p x) :
    ScopedChunk .output l ds J visits (fun _ => True) dest p x := by
  obtain ⟨live, start, step⟩ := s
  exact ⟨live, start, fun h => ⟨⟨(step h).1, trivial⟩, (step h).2⟩⟩

theorem finalReturn {l ds J visits start p x st c post t cost o rs u}
    (pure : PureTransport l ds) (cur : Cursor l ds J visits p x)
    (log : NativeReplies l (ds ++ start) (ds ++ p) rs)
    (ep : ExecWithin image cost t o) (member : t.fn ∈ functions)
    (reach : Certificates.ChatCode.ReachExt.chatReach t.fn t.label) (empty : t.stack = [])
    (stack : ChatStack st) (tie : ReturnGuard c st) (abi : c.Returns o)
    (back : t.withStack st = u)
    (run : Running x l.tid u)
    (ok : ∀ k, TimersExpired o.store k → post {o with store := k} rs) :
    Chunk .output l ds J visits (ReturnedAt (l := l) (ds := ds) (J := J) (visits := visits) (start := start) (st := st) post) p x := by
  obtain ⟨v, ret⟩ := tie.next abi
  apply finishPureEnd pure cur log ep member reach empty stack (back.symm ▸ run) ret
  intro q y u cursor history time last actual
  exact ⟨_, rs, u, history, ok _ time, last, actual, cursor⟩

/-- Follow the real call instruction, preserving its frame at the timed callback entry. -/
theorem callbackPrefix {l ds J visits p x fn st t a name k frames bound dest} {c inner : Call}
    (pure : PureTransport l ds) (cur : Cursor l ds J visits p x)
    (stack : ChatStack st) (en : Thread.enterFn image fn c.args c.mem st = some t) (run : Running x l.tid t)
    (initial : Thread.enterFn image fn c.args c.mem [] = some a)
    (called : Thread.enterFn image name inner.args inner.mem frames = some k)
    (path : StepsLe image bound a k) (member : fn ∈ functions) (reachable : ∀ b, Certificates.ChatCode.ReachExt.chatReach fn b)
    (next : ∀ {q y v}, Cursor l ds J visits q y → NativeReplies l (ds ++ p) (ds ++ q) [] →
      TimersExpired inner.mem y.machine.external →
      Thread.enterFn image name inner.args y.machine.external (frames ++ st) = some v →
      Running y l.tid v → Chunk .output l ds J visits dest q y) :
    Chunk .output l ds J visits dest p x := by
  obtain ⟨n, _, walk⟩ := path
  have empty := Thread.enterFn_stack_eq initial
  have name0 : a.fn = fn := by obtain ⟨_, _, _, _, rfl⟩ := Thread.enterFn_eq_some initial; rfl
  rw [Thread.enterFn_stack (stack := []) st, initial] at en
  cases Option.some.inj en
  apply followSteps pure cur (entry := ds ++ p) .start walk (name0 ▸ member) (name0 ▸ reachable _)
    (by rw [empty]; simp [Frames]) stack (by simpa only [empty,List.nil_append] using run)
  intro q y here hist time current
  apply next here hist (Thread.enterFn_store called ▸ time) _ current
  rw [Thread.enterFn_stack (stack := frames) (frames ++ st), Llama2c.Main.Exit.enterOn called, Thread.enterFn_stack_eq called]
  rfl

end ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall
