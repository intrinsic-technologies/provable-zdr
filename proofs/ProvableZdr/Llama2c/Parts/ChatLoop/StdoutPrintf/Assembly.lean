import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.Returns

namespace ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat Parts.Chat.NativePrompt
open Img ScratchDepth.Interior

theorem runReadyPrintf {l : Launch} {ds J c kind phase} {first} {dry : FnSpec KernelData} {body : CallsSpec true}
    {B : dry.Ctx → Nat} {a : (wrapper (dry := dry) l.initial l.tid B body first).Ctx} {actual}
    (pure : PureTransport l ds) (same : a.caller = c)
    (pre : (wrapper (dry := dry) l.initial l.tid B body first).pre a c.args c.mem)
    (route : RenderPrefix (dry := dry) (body := body) B first l.initial l.tid a actual)
    (flag : Output.Formatter.CoreDirection body)
    (render : WriteActionRunner l ds J actual "printf_core" (body.post (a.formatter.render actual)))
    (post : ∀ o rs, (wrapper (dry := dry) l.initial l.tid B body first).post a o rs →
      CallsTaskEntry o.store l.tid → Printed l (atPrefix l ds) J c kind phase o rs) :
    Callee .output l ds J "printf" c (Printed l (atPrefix l ds) J c kind phase) := by
  subst c
  intro visits p x st t cur stack guard en run
  suffices result : Chunk .output l ds J visits (fun q y => ∃ o rs u,
      NativeReplies l (ds ++ p) (ds ++ q) rs ∧ Printed l (atPrefix l ds) J a.caller kind phase o rs ∧
      Thread.ret image st o = .next u ∧ Running y l.tid u ∧ Cursor l ds J visits q y) p x by
    obtain ⟨live, start, go⟩ := result
    exact ⟨live, start, fun h => ⟨⟨(go h).1, trivial⟩, (go h).2⟩⟩
  obtain ⟨t0, kid, n, initial, entered, walk⟩ := route.route
  have startStack := Thread.enterFn_stack_eq initial
  have kidStack := Thread.enterFn_stack_eq entered
  rw [Thread.enterFn_stack (stack := []) st, initial] at en
  obtain rfl := Option.some.inj en
  have name : t0.fn = "printf" := by obtain ⟨_, _, _, _, rfl⟩ := Thread.enterFn_eq_some initial; rfl
  apply followSteps pure cur (entry := ds ++ p) .start walk (name ▸ (by decide : "printf" ∈ functions))
    (by rw [name]; trivial) (by rw [startStack]; simp [Frames]) stack (by simpa only [startStack, List.nil_append] using run)
  intro q y here records elapsed active
  have frames : Frames (renderStack []) := by
    intro fr member
    rcases List.mem_cons.mp member with rfl | h
    · exact ⟨_, _, _, rfl, by decide, by trivial⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨_, _, _, rfl, by decide, by trivial⟩
  have ent : Thread.enterFn image "printf_core" actual.args y.machine.external (renderStack st) =
      some ((kid.withStack (kid.stack ++ st)).withStore y.machine.external) := by
    rw [kidStack, Thread.enterFn_stack (stack := renderStack []) (renderStack st), Llama2c.Main.Exit.enterOn entered]
    rfl
  have accept : ∀ o rs, body.post (a.formatter.render actual) o rs → ∃ u, Thread.ret image (renderStack st) o = .next u := by
    obtain ⟨d, checked, childD, dmem, dryCall, checkedPost, mem, footer⟩ := route.dryAndFooter
    obtain ⟨_, _, _, _, _, child, _, _, _⟩ := route.active
    have buf := (pre.2.2.2.1.2.checked d childD dmem dryCall checked checkedPost).2.1
    intro o rs ok
    exact ⟨_, Vfprintf.outputResume .buffered child mem buf.link (footer o rs ok).1 (Print.frames false st)⟩
  apply NativePrompt.bind (render here (frames.chatStack stack) (Thread.enterFn_store entered ▸ elapsed) ent active trivial accept)
  rintro q' z ⟨mid, rs, u, log, hp, ret, running, cursor⟩
  apply mapEnd (finishWrappers pure cursor (joinReplies records log) stack guard pre route flag hp ret running)
  rintro final y ⟨o, log, v, hist, ok, back, resumed, last⟩
  have store : o.store = y.machine.external := (ret_store back).symm.trans (running_relation last.agrees resumed).store
  exact ⟨o, log, v, hist, post o log ok (store.symm ▸ ⟨resumed.current, last.phys.only⟩), back, resumed, last⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf
