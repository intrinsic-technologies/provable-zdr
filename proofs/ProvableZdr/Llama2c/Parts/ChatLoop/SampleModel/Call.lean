import ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel.ForwardWalk
import ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel.ChatWalk

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Parts.Chat
open Parts.Chat.NativePrompt Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior Img ForwardSite

set_option maxRecDepth 16000

noncomputable abbrev forwardFrames (s : Compute.Greedy.Site) : List (Frame KernelData) :=
  [.call "chat" (s.label .temperature) (some ⟨64,pc s⟩)]

theorem Walk.running {n a b x tid} (w : Walk n a b) (ag : Agrees instrs.lifting x)
    (run : Running x tid a) : ∃ y, Agrees instrs.lifting y ∧ Running y tid b := by
  obtain ⟨y,_,after,agree⟩ := instrs.run_steps w.steps ag run (List.replicate n default) (by simp)
  exact ⟨y,agree,after⟩

theorem forwardPrefix {s v m t u k x tid}
    (model : Readable m (word v 4 + 24) 8) (push : Writable Img.code m (word v 4 - 8) 8)
    (enter : Thread.enterFn image "forward" (call s v m).args (call s v m).mem [] = some t)
    (path : StepsN image k t u) (ag : Agrees instrs.lifting x)
    (run : Running x tid ((block s v m).withStack mainCaller)) (sep : Basic.Space.FilesApart m) :
    let last := u.withStack (u.stack ++ (forwardFrames s ++ mainCaller))
    ∃ n, 0 < n ∧ Walk (n+k) ((block s v m).withStack mainCaller) last ∧
      Ordinary last ∧ BodyKeeps last.cursor.body := by
  intro last
  have first := setup s model push
  have entered : Thread.enterFn image "forward" (call s v m).args (call s v m).mem (forwardFrames s) =
      some (t.withStack (forwardFrames s)) := by
    rw [Thread.enterFn_stack (stack := []) (forwardFrames s),enter]
    rfl
  change (block s v m).blockStep image = .ofOption (Thread.enterFn image "forward" _ _ (forwardFrames s)) at first
  rw [entered] at first
  obtain ⟨n,le,setupWalk⟩ := setupBlock (u := t.withStack (forwardFrames s)) first
    (B := 8) (by cases s <;> decide) sep
  obtain ⟨_,ag',run'⟩ := setupWalk.running ag run
  let outer := forwardFrames s ++ mainCaller
  have empty := Thread.enterFn_stack_eq enter
  have base : ChatStack outer := ⟨forwardFrames s,rfl,by
    intro f h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨_,_,_,rfl,.inl (by decide),trivial⟩⟩
  have begin_ : forwardClosure.InFunction outer (t.withStack (t.stack ++ outer)) := by
    obtain ⟨_,_,_,_,rfl⟩ := Thread.enterFn_eq_some enter
    exact ⟨by change 0 < count "forward"; decide,.root⟩
  obtain ⟨more,ending⟩ := walkForward path base ag' (by simpa only [empty,List.nil_append,Thread.withStack_withStack,Thread.withStack_stack,outer,last] using run') begin_
  obtain ⟨_,ag'',lastRun⟩ := more.running ag' (by simpa only [empty,List.nil_append,Thread.withStack_withStack,Thread.withStack_stack,outer,last] using run')
  have body := forwardWrites.cursor (running_relation ag'' lastRun).boundary ending.fn
  have pos : 0 < n := by
    cases n with
    | zero =>
      have eqFn {a b : Thread KernelData} (walk : Walk 0 a b) : a.fn = b.fn := by cases walk; rfl
      obtain ⟨_,_,_,_,rfl⟩ := Thread.enterFn_eq_some enter
      exact False.elim ((by decide : "chat" ≠ "forward") (eqFn setupWalk))
    | succ => omega
  exact ⟨n,pos,setupWalk.trans (by simpa only [empty,List.nil_append,Thread.withStack_withStack,Thread.withStack_stack,outer,last] using more),
    ordinaryForward base ending,body⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel
