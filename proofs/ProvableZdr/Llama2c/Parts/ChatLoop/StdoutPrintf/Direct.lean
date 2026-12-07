import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.TimedWalk
import ProvableZdr.Llama2c.ChatLoop.FwritexDirect

namespace ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat Parts.Chat.NativePrompt
open Img Fwritex PipeWrite Output Output.Fwritex

private theorem tailChildReturned {c inner m} (h : TailChild c inner m) (e : ExitFrame c m) {o}
    (abi : inner.Returns o) : c.Returns o := by
  have pc : inner.ret = c.ret := by
    unfold Call.ret; rw [h.memory, h.stack]
    simpa [Fwritex.spills, StackWords.readSaved, StackWords.slot] using e.saved 0 (by decide)
  exact ⟨abi.1.trans (congrArg (fun p : Ptr => some (⟨64, p⟩ : Value)) pc),
    abi.2.1.trans (congrArg (· + 8) h.stack), h.saved.trans abi.2.2⟩

private theorem route {a : DirectContext} (h : DirectReady a) (s : List (Frame KernelData)) :
    ∃ t inner, Thread.enterFn image "__fwritex" a.caller.args a.caller.mem s = some t ∧
      TailChild a.caller inner (setup a.caller) ∧
      ∀ u, Thread.enterFn image (writer a.first) inner.args inner.mem s = some u → StepsLe image 55 t u := by
  obtain ⟨t, v, start, front, regs, rax⟩ := setupEntry h.entry h.allowed s
  have file := WriteRequest.fileAccessOfSpace h.entry.file (setupFrame a.caller).space
  obtain ⟨w, test, wr, _⟩ := choose regs file s
  rw [rax, ite_eq_left h.overflow] at test
  obtain ⟨inner, child, go⟩ := tail wr (h.entry.exitSetup h.ret) file a.first h.target s
  refine ⟨t, inner, start, child, ?_⟩
  intro u entered
  rw [entered] at go
  exact ((front.trans (StepsLe.blockAt lookup test (by decide : max 1 (Fn.__fwritex.counts 1).length ≤ 4))).trans
    (StepsLe.blockAt lookup go (by decide : max 1 (Fn.__fwritex.counts 10).length ≤ 10))).mono (by decide)

private theorem regularOutcome {a : DirectContext} {inner o rs} (h : DirectReady a)
    (hf : a.first = false) (child : TailChild a.caller inner (setup a.caller))
    (post : pipeWriteSpec.post (a.regularCtx inner) o rs) :
    DirectPost a o rs := by
  have post' := post
  obtain ⟨_, _, _, _, _, _, mid, _, pPost, _, eqO, _, df⟩ := post'
  have abi : inner.Returns o := eqO ▸ pPost.returned.abi
  have rc : word o.values 0 = 0 ∨ word o.values 0 = Fwritex.count a.caller := by
    have r := pPost.returned.result
    rw [eqO]; dsimp only
    rw [r]; split
    · exact .inl rfl
    · exact .inr child.count
  refine ⟨tailChildReturned child (h.entry.exitSetup h.ret) abi, df.trans child.df, rc, inner, child, ?_⟩
  simpa [hf] using post

private theorem firstOutcome {a : DirectContext} {inner o rs} (h : DirectReady a)
    (ht : a.first = true) (child : TailChild a.caller inner (setup a.caller))
    (post : FirstProbe.spec.post (a.firstCtx inner) o rs) :
    DirectPost a o rs := by
  have post' := post
  obtain ⟨abi, df, _, _, inner2, mid, _, _, _, _, _, sub, pPost, rax, _, _, _⟩ := post'
  obtain ⟨_, _, _, _, _, _, mid2, _, wPost, _, eqMid, _, _⟩ := pPost
  have rc : word o.values 0 = 0 ∨ word o.values 0 = Fwritex.count a.caller := by
    rw [rax, eqMid]; dsimp only
    rw [wPost.returned.result]; split
    · exact .inl rfl
    · exact .inr (sub.count.trans child.count)
  refine ⟨tailChildReturned child (h.entry.exitSetup h.ret) abi, df.trans child.df, rc, inner, child, ?_⟩
  simpa [ht] using post

/-- Extra physical facts at a reached stdout callback. For the first-use
    path, the actual ENOTTY reply selects the inner writer and its byte count. -/
def CallbackFunds (a : DirectContext) (inner : Call) : Prop :=
  if a.first then
    Writable code inner.mem (inner.rsp-16) 8 ∧
    ∀ before m child, FirstProbe.Probed (a.firstCtx inner) before m →
      StdoutWrite.Child inner Syscalls.Errno.ENOTTY.result m child → CallbackCredit a.launch child
  else CallbackCredit a.launch inner

/-- The overflow branch tail-calls its selected callback. Thus the writer's
    actual RET resumes the formatter frame directly, with no additional
    __fwritex epilogue and the same native reply record. -/
theorem directRunner {a : DirectContext} {ds J}
    (pure : PureTransport a.launch ds) (writeBody : Writer a.launch ds) (probeBody : Probe a.launch ds)
    (ready : DirectReady a) (file : fp a.caller = stdout)
    (funds : ∀ inner, TailChild a.caller inner (setup a.caller) → CallbackFunds a inner) :
    WriteActionRunner a.launch ds J a.caller "__fwritex" (DirectPost a) (ReturnGuard a.caller) := by
  intro visits p x st t cur stack elapsed en run guard _
  obtain ⟨start, inner, initial, child, reach⟩ := route ready []
  obtain ⟨kid, childEn⟩ : ∃ kid, Thread.enterFn image (Fwritex.writer a.first) inner.args inner.mem [] = some kid := by
    cases hf : a.first
    · rw [show Fwritex.writer false = "__stdio_write" from rfl, Thread.enterFn_of_func WriteRequest.lookup]
      exact ⟨_, rfl⟩
    · rw [show Fwritex.writer true = "__stdout_write" from rfl, Thread.enterFn_of_func StdoutWrite.lookup]
      exact ⟨_, rfl⟩
  obtain ⟨n, _, walk⟩ := reach kid childEn
  have empty := Thread.enterFn_stack_eq initial
  have kidEmpty := Thread.enterFn_stack_eq childEn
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
  have en' : Thread.enterFn image (Fwritex.writer a.first) inner.args y.machine.external st =
      some ((kid.withStack (kid.stack ++ st)).withStore y.machine.external) := by
    rw [kidEmpty, List.nil_append, Thread.enterFn_stack (stack := []) st, Llama2c.Main.Exit.enterOn childEn]
    rfl
  have call := ready.callback inner child
  have paid := funds inner child
  unfold CallbackFunds at paid
  cases hf : a.first
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at call paid en'
    apply writerThen writeBody here log call (child.file.trans file) paid time' stack (ReturnGuard.tailWriter child (ready.entry.exitSetup ready.ret) guard) en' current
    intro q' z o rs u records post ret atCaller cursor
    exact ⟨o, rs, u, records, regularOutcome ready hf child post, ret, atCaller, cursor⟩
  · simp only [hf, ↓reduceIte] at call paid en'
    apply probeThen probeBody here log call (child.file.trans file) paid.1 paid.2 time' stack (ReturnGuard.tailWriter child (ready.entry.exitSetup ready.ret) guard) en' current
    intro q' z o rs u records post ret atCaller cursor
    exact ⟨o, rs, u, records, firstOutcome ready hf child post, ret, atCaller, cursor⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf
