import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.Leaf
import ProvableZdr.Llama2c.Musl.Fmt.Print.Replay

namespace ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat Parts.Chat.NativePrompt
open Img ScratchDepth.Interior Musl.Fmt Musl.Fmt.Print

/-- Run a concrete write action at the store obtained after the format
    scanner's timer interval. The renderer supplies its real return guard. -/
def WriteActionRunner (l : Launch) (ds : List Decision) (J : HeapState) (d : Call)
    (fn : Sym) (post : Public.Out → Public.Replies → Prop)
    (frameOK : Public.Frames → Prop := fun _ => True) : Prop :=
  ∀ {visits p x st t}, Cursor l ds J visits p x → ChatStack st →
    TimersExpired d.mem x.machine.external →
    Thread.enterFn image fn d.args x.machine.external st = some t → Running x l.tid t →
    frameOK st → (∀ o rs, post o rs → ∃ u, Thread.ret image st o = .next u) →
    Chunk .output l ds J visits (fun q y => ∃ o rs u,
      NativeReplies l (ds ++ p) (ds ++ q) rs ∧ post o rs ∧
      Thread.ret image st o = .next u ∧ Running y l.tid u ∧ Cursor l ds J visits q y) p x

private theorem resumeLabel {frame : Frame KernelData} {o z}
    (fr : Frames [frame]) (back : Thread.ret image [frame] o = .next z) :
    z.fn ∈ functions ∧ Certificates.ChatCode.ReachExt.chatReach z.fn z.label := by
  obtain ⟨fn, b, tag, rfl, member, reach⟩ := fr _ List.mem_cons_self
  simp only [Thread.ret_call] at back
  split at back
  · obtain ⟨_, _, _, _, rfl⟩ := Thread.enter_eq_some (Thread.Outcome.ofOption_eq_next.mp back)
    exact ⟨member, reach⟩
  · contradiction

private theorem visitThen {l ds J visits p x entry acc st t kind d frame cost dest post}
    (pure : PureTransport l ds) (cur : Cursor l ds J visits p x)
    (log : NativeReplies l entry (ds ++ p) acc) (stack : ChatStack st)
    (member : t.fn ∈ functions) (reach : Certificates.ChatCode.ReachExt.chatReach t.fn t.label)
    (run : Running x l.tid (t.withStack st))
    (arrive : ReachesChild t d kind frame cost)
    (invoke : WriteActionRunner l ds J d kind.name post)
    (accept : ∀ o rs, post o rs → ∃ u, Thread.ret image (frame :: st) o = .next u)
    (next : ∀ {q y o rs u}, Frames [frame] → NativeReplies l entry (ds ++ q) (acc ++ rs) →
      post o rs → Thread.ret image (frame :: st) o = .next u →
      Running y l.tid u → Cursor l ds J visits q y → Chunk .output l ds J visits dest q y) :
    Chunk .output l ds J visits dest p x := by
  obtain ⟨kid, en, n, _, walk⟩ := arrive.path []
  have empty := arrive.start.empty
  have short : StepsN image n t kid := by simpa only [← empty, Thread.withStack_self] using walk
  have full : Running x l.tid (t.withStack (t.stack ++ st)) := by simpa only [empty, List.nil_append] using run
  have rel := running_relation cur.agrees full
  have mem : t.cursor.store = x.machine.external := rel.store
  have parent := Thread.enterFn_stack_eq en
  have frameOK : Frames [frame] := parent ▸ formatterFramesAtEnd short rel.boundary member reach
    (by rw [empty]; simp [Frames]) (mem ▸ cur.phys.kernel.filesApart)
  have enFull : Thread.enterFn image kind.name d.args d.mem (frame :: st) =
      some (kid.withStack (kid.stack ++ st)) := by
    rw [Thread.enterFn_stack (stack := [frame]) (frame :: st), en, parent]
    rfl
  apply followSteps pure cur log short member reach (by rw [empty]; simp [Frames]) stack full
  intro q y here records elapsed actual
  apply NativePrompt.bind (invoke here (frameOK.chatStack stack) (Thread.enterFn_store en ▸ elapsed)
    (Llama2c.Main.Exit.enterOn enFull _) actual trivial accept)
  rintro q' y' ⟨o, rs, u, child, post, ret, running, cursor⟩
  exact next frameOK (joinReplies records child) post ret running cursor

private theorem endThen {s writer limitCost f finish chunks t l ds J visits p x st entry acc dest}
    (end_ : LocalEnd s f finish chunks t limitCost) (pure : PureTransport l ds)
    (cur : Cursor l ds J visits p x) (log : NativeReplies l entry (ds ++ p) acc)
    (member : t.fn ∈ functions) (reach : Certificates.ChatCode.ReachExt.chatReach t.fn t.label)
    (stack : ChatStack st) (run : Running x l.tid (t.withStack st))
    (accept : ∀ o, finish o → ∃ u, Thread.ret image st o = .next u)
    (next : ∀ o rs, finish o → SuccessfulBytes s f chunks.flatten t.cursor.store o.store →
      ReturnTrace s writer f chunks o rs → ∀ {q y u}, Cursor l ds J visits q y →
      NativeReplies l entry (ds ++ q) (acc ++ rs) → TimersExpired o.store y.machine.external →
      Thread.ret image st {o with store := y.machine.external} = .next u →
      Running y l.tid u → Chunk .output l ds J visits dest q y) :
    Chunk .output l ds J visits dest p x := by
  obtain ⟨o, path, done_, bytes, stopped, _⟩ := end_.execution
  obtain ⟨v, ret⟩ := accept o done_
  apply NativePrompt.bind (dest := dest) (mid := Chunk .output l ds J visits dest) _ (fun seg => seg)
  apply finishPureEnd pure cur log path member reach end_.start.empty stack run ret
  intro q y u here records elapsed returned running
  exact next o [] done_ bytes ⟨[], chunks, rfl, .nil, stopped⟩ here (by simpa using records)
    elapsed returned running

/-- Replay the formatter's checked sequence of writer calls on the real chat
    stack. Both byte concatenation and the order of native replies follow the
    same WriteProgram. A sticky FILE error may end a nonempty suffix early. -/
theorem replayProgram {s writer limit cost f finish chunks t l ds J visits p x st entry acc dest}
    (program : WriteProgram s writer limit cost f finish chunks t) (pure : PureTransport l ds)
    (cur : Cursor l ds J visits p x) (log : NativeReplies l entry (ds ++ p) acc)
    (member : t.fn ∈ functions) (reach : Certificates.ChatCode.ReachExt.chatReach t.fn t.label)
    (stack : ChatStack st) (run : Running x l.tid (t.withStack st))
    (calls : ∀ (kind : WriteAction) (ctx : (kind.spec s writer).Ctx) d bytes prior,
      BeforeWrite s writer f chunks bytes prior → kind.bytes f bytes d →
      (kind.spec s writer).pre ctx d.args d.mem →
      WriteActionRunner l ds J d kind.name ((kind.spec s writer).post ctx))
    (accept : ∀ o, finish o → ∃ u, Thread.ret image st o = .next u)
    (next : ∀ o rs, finish o → SuccessfulBytes s f chunks.flatten t.cursor.store o.store →
      ReturnTrace s writer f chunks o rs → ∀ {q y u}, Cursor l ds J visits q y →
      NativeReplies l entry (ds ++ q) (acc ++ rs) → TimersExpired o.store y.machine.external →
      Thread.ret image st {o with store := y.machine.external} = .next u →
      Running y l.tid u → Chunk .output l ds J visits dest q y) :
    Chunk .output l ds J visits dest p x := by
  induction chunks generalizing t p x acc with
  | nil => exact endThen program pure cur log member reach stack run accept next
  | cons bytes tail ih =>
    rcases program with ended | ⟨kind, d, ctx, frame, visit, resume⟩
    · exact endThen ended pure cur log member reach stack run accept next
    apply visitThen pure cur log stack member reach run visit.reached
      (calls kind ctx d bytes [] ⟨[], tail, rfl, .nil⟩ visit.args visit.admitted)
    · intro o childLog post
      obtain ⟨_, u, _, back, _⟩ := resume o childLog post
      exact ⟨_, back st⟩
    · intro q y o childLog u fr records post ret actual here
      obtain ⟨effect, z, store, back, tailProgram⟩ := resume o childLog post
      obtain rfl := Thread.Outcome.next.inj (ret.symm.trans (back st))
      have label := resumeLabel fr (back [])
      apply ih tailProgram here records label.1 label.2 actual
      · intro k key kid bs prior trail args pre
        exact calls k key kid bs (childLog ++ prior) (trail.cons visit.args visit.admitted post) args pre
      · intro final rest done_ suffix trace q' y' u' cursor allRecords elapsed last running
        have suffix' : SuccessfulBytes s f tail.flatten o.store final.store := store ▸ suffix
        have bytes' := visit.quiet.append (effect.append suffix')
        exact next final (childLog ++ rest) done_ (by simpa using bytes')
          (trace.cons visit.args visit.admitted post) cursor (by simpa only [List.append_assoc] using allRecords)
          elapsed last running

end ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf
