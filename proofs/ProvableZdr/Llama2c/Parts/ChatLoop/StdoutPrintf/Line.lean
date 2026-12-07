import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.Direct
import ProvableZdr.Llama2c.ChatLoop.Output.FwritexLine

namespace ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat Parts.Chat.NativePrompt
open Img Fwritex PipeWrite Output Output.Fwritex StackWords

private theorem lineChildGuard {c n v m inner} (h : Fwritex.LineChild c n v m inner)
    (wr : Writable Img.code m (Fwritex.childSlot c) 8) : inner.ret = Fwritex.linePC := by
  unfold Call.ret
  rw [h.memory, h.stack]
  exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ wr

private theorem lineChildRetStep {c v n m inner o} (h : Fwritex.LineChild c n v m inner)
    (wr : Writable Img.code m (Fwritex.childSlot c) 8) (abi : inner.Returns o)
    (s : List (Frame KernelData)) :
    Thread.ret image (Fwritex.lineFrames s) o =
      .next (Fwritex.block 15 Fn.__fwritex.b15 o.values o.store s) := by
  have tag := abi.1.trans (congrArg (fun r : Ptr => some (⟨64, r⟩ : Value)) (lineChildGuard h wr))
  unfold Fwritex.lineFrames
  rw [Thread.ret_call, tag, ite_eq_left (by decide), Thread.enter_of_func Fwritex.lookup]
  rfl

private theorem lineChildResume {c v m n inner o} (h : Fwritex.LineChild c n v m inner)
    (r : Fwritex.Registers c v) (splitAt : word v 3 = n)
    (abi : inner.Returns o) (df : o.values[22] = inner.args[22]) :
    Fwritex.Registers c o.values ∧ word o.values 3 = n := by
  have k := h.saved.trans abi.2.2
  refine ⟨⟨?_, k.2.2.1.trans r.file, k.2.1.trans r.source, k.2.2.2.1.trans r.len,
    df.trans (h.df.trans r.df), k.2.2.2.2.2.1.trans r.high, k.2.2.2.2.2.2.trans r.ctrl⟩,
    k.1.trans splitAt⟩
  rw [abi.2.1, h.stack]; unfold Fwritex.childSlot StackWords.slot; dsimp; bv_omega

private theorem lineAfterWriter {a : DirectContext} {v inner mid rs}
    (h : LineReady a) (live : Fwritex.Registers a.caller v)
    (child : Fwritex.LineChild a.caller (Fwritex.lineLength a.caller) v (Fwritex.setup a.caller) inner)
    (body : if a.first then FirstProbe.spec.post (a.firstCtx inner) mid rs
            else pipeWriteSpec.post (a.regularCtx inner) mid rs) :
    inner.Returns mid ∧ mid.values[22] = inner.args[22] ∧
      (word mid.values 0 = 0 ∨ word mid.values 0 = Fwritex.lineLength a.caller) ∧
      Fwritex.ExitFrame a.caller mid.store ∧
      Memory.space mid.store = Memory.space a.caller.mem := by
  have push := KeptBytes.store (Fwritex.setup a.caller) (Fwritex.childSlot a.caller) Fwritex.linePC
  have link : KeptBytes (Fwritex.setup a.caller) inner.mem [(Fwritex.childSlot a.caller, 8)] :=
    child.memory ▸ push
  have setupView := (Fwritex.setupFrame a.caller).space
  have frame0 := (h.entry.exitSetup h.ret).kept link (by
    intro i hi w hw; obtain rfl := List.mem_singleton.mp hw
    exact Apart.of_space' setupView (h.entry.room.apart i 6 (by intro eq; subst i; contradiction)))
  have cb := h.callback v inner live child
  have sv := h.saved v inner live child
  cases hf : a.first with
  | false =>
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at body cb sv
    have body' := body
    obtain ⟨_, _, _, _, _, _, wMid, _, wPost, _, eqMid, _, df⟩ := body'
    obtain ⟨_, _, _, _, _, _, bnd⟩ := writerBoundaryAtReturn body cb.scratch
    have rc : word mid.values 0 = 0 ∨ word mid.values 0 = Fwritex.lineLength a.caller := by
      have r := wPost.returned.result
      rw [eqMid]; dsimp only; rw [r]
      split
      · exact .inl rfl
      · exact .inr child.count
    refine ⟨bnd.abi, df, rc, ⟨?_, ?_, frame0.low⟩, bnd.space.trans (link.space.trans setupView)⟩
    · intro i hi; exact ⟨(frame0.read i hi).1, Accessible.of_space' bnd.space (frame0.read i hi).2⟩
    · intro i hi
      exact (bnd.saved (StackWords.slot a.caller i) 64 (frame0.read i hi).1 (sv i hi)).trans (frame0.saved i hi)
  | true =>
    simp only [hf, ↓reduceIte] at body cb sv
    have body' := body
    obtain ⟨abi, df, _, _, deep0, mid0, _, _, _, _, _, sub0, pPost0, rax0, _, _, _⟩ := body'
    obtain ⟨_, _, _, _, _, _, mid2, _, wPost2, _, eqMid0, _, _⟩ := pPost0
    have rc : word mid.values 0 = 0 ∨ word mid.values 0 = Fwritex.lineLength a.caller := by
      rw [rax0, eqMid0]; dsimp only; rw [wPost2.returned.result]
      split
      · exact .inl rfl
      · exact .inr (sub0.count.trans child.count)
    obtain ⟨probeBefore, m0, deep, _, _, _, _, probed, _, sub, _, _, bnd⟩ := FirstProbe.boundary cb body
    refine ⟨abi, df, rc, ⟨?_, ?_, frame0.low⟩, bnd.space.trans (link.space.trans setupView)⟩
    · intro i hi; exact ⟨(frame0.read i hi).1, Accessible.of_space' bnd.space (frame0.read i hi).2⟩
    · intro i hi
      exact (bnd.saved (StackWords.slot a.caller i) 64 (frame0.read i hi).1 (sv probeBefore m0 deep probed sub i hi)).trans (frame0.saved i hi)

private theorem lineReturnV5 {a : DirectContext} {v inner mid rs}
    (h : LineReady a) (r : Fwritex.Registers a.caller v) (idx : word v 3 = Fwritex.lineLength a.caller)
    (child : Fwritex.LineChild a.caller (Fwritex.lineLength a.caller) v (Fwritex.setup a.caller) inner)
    (body : if a.first then FirstProbe.spec.post (a.firstCtx inner) mid rs
            else pipeWriteSpec.post (a.regularCtx inner) mid rs) :
    ∃ native, ExecWithin image (4 * (Fwritex.count a.caller).toNat + 32)
        (Fwritex.block 15 Fn.__fwritex.b15 mid.values mid.store) native ∧
      a.caller.Returns native ∧ native.values[22] = a.caller.args[22] ∧
      Output.Fwritex.LineResult a.caller mid native := by
  obtain ⟨abi, midDf, amount, frame, view⟩ := lineAfterWriter h r child body
  obtain ⟨restore, cut⟩ := lineChildResume child r idx abi midDf
  obtain ⟨w, test, wr, rax, bx⟩ := Fwritex.lineTest restore []
  rw [cut] at test
  rcases amount with zero | sent
  · have lt' : (word mid.values 0).toNat < (Fwritex.lineLength a.caller).toNat := by
      rw [zero, Output.Fwritex.lineNat]; exact Nat.pos_of_ne_zero h.nonempty
    rw [ite_eq_left lt'] at test
    obtain ⟨native, path, ret, val, store⟩ := Fwritex.finish frame wr.sp wr.high wr.ctrl
    have chain : ExecWithin image (4 * (Fwritex.count a.caller).toNat + 32)
        (Fwritex.block 15 Fn.__fwritex.b15 mid.values mid.store) native :=
      ((StepsLe.blockAt Fwritex.lookup test (by decide : max 1 (Fn.__fwritex.counts 15).length ≤ 2)).exec path).mono (by omega)
    have dfOut : native.values[22] = mid.values[22] :=
      Compute.Forward.Run.returnedDF ProvableZdr.Llama2c.Basic.Direction.frozen Fwritex.lookup
        (b := 15) (body := Fn.__fwritex.b15 place___fwritex) rfl chain
    have dfAll : native.values[22] = a.caller.args[22] :=
      dfOut.trans (midDf.trans (child.df.trans r.df))
    exact ⟨native, chain, ret, dfAll, .failed zero (val.trans (rax.trans zero)) store⟩
  · rw [sent, ite_eq_right (Nat.lt_irrefl _)] at test
    have geom := h.suffix v inner mid rs r child body sent
    have tail := geom.tail h.entry frame view
    obtain ⟨x, go, dst, src, len, total, file, sp, df, high, ctrl⟩ :=
      Fwritex.suffix wr (bx.trans cut) tail.file []
    obtain ⟨native, path, post⟩ :=
      Fwritex.copyReturn tail (df ▸ h.direction) sp file total src dst len high ctrl
    have chain0 := ((StepsLe.blockAt Fwritex.lookup test (by decide : max 1 (Fn.__fwritex.counts 15).length ≤ 2)).trans
      (StepsLe.blockAt Fwritex.lookup go (by decide : max 1 (Fn.__fwritex.counts 16).length ≤ 5))).exec path
    have chain : ExecWithin image (4 * (Fwritex.count a.caller).toNat + 32)
        (Fwritex.block 15 Fn.__fwritex.b15 mid.values mid.store) native := by
      refine chain0.mono ?_
      unfold Memcpy.bound; rw [Output.Fwritex.leftNat]; omega
    have dfOut : native.values[22] = mid.values[22] :=
      Compute.Forward.Run.returnedDF ProvableZdr.Llama2c.Basic.Direction.frozen Fwritex.lookup
        (b := 15) (body := Fn.__fwritex.b15 place___fwritex) rfl chain
    have dfAll : native.values[22] = a.caller.args[22] :=
      dfOut.trans (midDf.trans (child.df.trans r.df))
    exact ⟨native, chain, post.abi, dfAll, .sent sent post⟩

/-- Follow the callback's concrete RET through the status test and optional
    suffix copy, retaining the prefix writer's reply log at the outer RET. -/
private theorem finishLine {a : DirectContext} {l ds J visits p x st entry v inner mid rs u}
    (pure : PureTransport l ds) (ready : LineReady a) (regs : Fwritex.Registers a.caller v)
    (idx : word v 3 = lineLength a.caller)
    (child : LineChild a.caller (lineLength a.caller) v (setup a.caller) inner)
    (post : if a.first then FirstProbe.spec.post (a.firstCtx inner) mid rs
      else pipeWriteSpec.post (a.regularCtx inner) mid rs)
    (cur : Cursor l ds J visits p x) (log : NativeReplies l entry (ds ++ p) rs)
    (stack : ChatStack st) (ret : Thread.ret image (lineFrames st) mid = .next u)
    (run : Running x l.tid u)
    (accept : ∀ o log, Output.Fwritex.LinePost a o log → ∃ z, Thread.ret image st o = .next z) :
    Chunk .output l ds J visits (fun q y => ∃ o log z, NativeReplies l entry (ds ++ q) log ∧
      Output.Fwritex.LinePost a o log ∧ Thread.ret image st o = .next z ∧ Running y l.tid z ∧
      Cursor l ds J visits q y) p x := by
  have wr := (setupFrame a.caller).writable (ready.entry.room.write 6 (by decide))
  have abi := (lineAfterWriter ready regs child post).1
  obtain rfl := Thread.Outcome.next.inj (ret.symm.trans (lineChildRetStep child wr abi st))
  obtain ⟨native, exec, result, df, effect⟩ := lineReturnV5 ready regs idx child post
  have done_ (k) (t : TimersExpired native.store k) : Output.Fwritex.LinePost a {native with store := k} rs :=
    ⟨result, df, effect.amount, v, inner, mid, native, regs, idx, child, post, effect, rfl, t⟩
  obtain ⟨z, back⟩ := accept native rs (done_ _ (.refl _))
  apply finishPureEnd pure cur log exec (by decide : "__fwritex" ∈ functions)
    (by trivial) rfl stack run back
  exact fun here records time returned running =>
    ⟨_, rs, _, records, done_ _ time, returned, running, here⟩

theorem lineRunner {a : DirectContext} {ds J}
    (pure : PureTransport a.launch ds) (writeBody : Writer a.launch ds) (probeBody : Probe a.launch ds)
    (ready : LineReady a) (file : fp a.caller = stdout)
    (funds : ∀ v inner, Registers a.caller v → LineChild a.caller (lineLength a.caller) v (setup a.caller) inner →
      CallbackFunds a inner) :
    WriteActionRunner a.launch ds J a.caller "__fwritex" (Output.Fwritex.LinePost a) := by
  intro visits p x st t cur stack elapsed en run _ accept
  obtain ⟨start, w, initial, front, regs, _, idx⟩ := fittingEntry ready.toFitting []
  rw [ite_eq_left ⟨ready.line, ready.nonempty⟩] at front
  have wr := (setupFrame a.caller).writable (ready.entry.room.write 6 (by decide))
  have access := WriteRequest.fileAccessOfSpace ready.entry.file (setupFrame a.caller).space
  obtain ⟨inner, child, call⟩ := lineDispatch regs (idx ready.line) access a.first ready.target wr []
  obtain ⟨kid, childEn⟩ : ∃ kid, Thread.enterFn image (Fwritex.writer a.first) inner.args inner.mem (lineFrames []) = some kid := by
    cases a.first
    · rw [show Fwritex.writer false = "__stdio_write" from rfl, Thread.enterFn_of_func WriteRequest.lookup]
      exact ⟨_, rfl⟩
    · rw [show Fwritex.writer true = "__stdout_write" from rfl, Thread.enterFn_of_func StdoutWrite.lookup]
      exact ⟨_, rfl⟩
  rw [childEn] at call
  obtain ⟨n, _, walk⟩ := front.trans (StepsLe.blockAt Fwritex.lookup call (by decide : max 1 (Fn.__fwritex.counts 14).length ≤ 4))
  have empty := Thread.enterFn_stack_eq initial
  have callers := Thread.enterFn_stack_eq childEn
  have timed := Llama2c.Main.Exit.enterOn initial x.machine.external
  rw [Thread.enterFn_stack (stack := []) st, timed] at en
  cases Option.some.inj en
  have name : start.fn = "__fwritex" := by
    obtain ⟨_, _, _, _, rfl⟩ := Thread.enterFn_eq_some initial
    rfl
  have running : Running x a.launch.tid ((start.withStore x.machine.external).withStack (start.stack ++ st)) := by
    simpa only [empty, List.nil_append] using run
  apply followTimedSteps pure cur (entry := ds ++ p) .start walk
    (name ▸ (by decide : "__fwritex" ∈ functions)) (by rw [name]; trivial)
    (by rw [empty]; simp [Frames]) stack (Thread.enterFn_store initial ▸ elapsed) running
  intro q y here log time current
  have time' : TimersExpired inner.mem y.machine.external := Thread.enterFn_store childEn ▸ time
  have en' : Thread.enterFn image (Fwritex.writer a.first) inner.args y.machine.external (lineFrames st) =
      some ((kid.withStack (kid.stack ++ st)).withStore y.machine.external) := by
    rw [callers, Thread.enterFn_stack (stack := lineFrames []) (lineFrames st), Llama2c.Main.Exit.enterOn childEn]
    rfl
  have frames : Frames (lineFrames []) := by
    intro fr member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨_, _, _, rfl, by decide, by trivial⟩
  have stack' := frames.chatStack stack
  have tied := ReturnGuard.lineWriter child wr st
  have cb := ready.callback w inner regs child
  have paid := funds w inner regs child
  unfold CallbackFunds at paid
  apply NativePrompt.bind (mid := Chunk .output a.launch ds J visits _) _ (fun seg => seg)
  cases hf : a.first
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at cb paid en'
    apply writerThen writeBody here log cb (child.file.trans file) paid time' stack' tied en' current
    intro q' z mid rs u records post ret atCaller cursor
    exact finishLine (mid := mid) (rs := rs) pure ready regs (idx ready.line) child (by rw [ite_eq_right (by simp [hf])]; exact post) cursor records stack ret atCaller accept
  · simp only [hf, ↓reduceIte] at cb paid en'
    apply probeThen probeBody here log cb (child.file.trans file) paid.1 paid.2 time' stack' tied en' current
    intro q' z mid rs u records post ret atCaller cursor
    exact finishLine (mid := mid) (rs := rs) pure ready regs (idx ready.line) child (by rw [ite_eq_left hf]; exact post) cursor records stack ret atCaller accept

end ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf
