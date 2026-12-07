import ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel.Path
import ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel.Scope

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Parts.Chat
open Parts.Chat.NativePrompt Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior Img

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
private theorem stackLabels {outer stack} (base : ChatStack outer)
    (stacked : Callers forwardClosure.Member outer stack) : ChatStack stack := by
  induction stacked with
  | root => exact base
  | @call f k pc stack member _ ih =>
    obtain ⟨frames,rfl,labels⟩ := ih
    refine ⟨.call f k pc :: frames,rfl,?_⟩
    intro fr h
    rcases List.mem_cons.mp h with rfl | tail
    · exact ⟨f,k,pc,rfl,(scopeLabels member k).1,(scopeLabels member k).2.1⟩
    · exact labels fr tail

theorem ordinaryForward {outer a} (base : ChatStack outer)
    (scope : forwardClosure.InFunction outer a) : Ordinary a := by
  obtain ⟨member,reach,inner⟩ := scopeLabels scope.fn a.label
  refine ⟨member,reach,stackLabels base scope.callers,inner,?_⟩
  intro root s atPC
  obtain ⟨e,hit,pc⟩ := atPC.rip
  rw [pc]
  exact forwardClosure.addresses scope.fn hit _

/-- Run the frameless callee trace under its actual chat return. A RET of the outer
    frame is impossible before the end of the frameless trace. -/
theorem walkForward {n a b tid x} (path : StepsN image n a b) {outer}
    (base : ChatStack outer) (ag : Agrees instrs.lifting x)
    (run : Running x tid (a.withStack (a.stack ++ outer)))
    (scope : forwardClosure.InFunction outer (a.withStack (a.stack ++ outer))) :
    Walk n (a.withStack (a.stack ++ outer)) (b.withStack (b.stack ++ outer)) ∧
    forwardClosure.InFunction outer (b.withStack (b.stack ++ outer)) := by
  induction path generalizing x with
  | zero => exact ⟨.done _,scope⟩
  | @succ n a u b first tail ih =>
    have go := Thread.step_append_next first outer
    have rel := (running_relation ag run).boundary
    have before : ∀ o, ¬ ReturnThread image outer o (a.withStack (a.stack ++ outer)) := by
      rintro o ⟨F,found,last,stack,finish⟩
      have empty : a.stack = [] := by
        change a.stack ++ outer = outer at stack
        exact List.append_cancel_right (show a.stack ++ outer = [] ++ outer from stack)
      have ret : ReturnThread image [] o a := ⟨F,found,last,empty,finish⟩
      rw [ret.step] at first
      cases first
    have next := ClosureCertificate.nextFunction scope rel before go
    obtain ⟨y,_,ru,ay⟩ := instrs.run_step go ag run default
    obtain ⟨rest,endScope⟩ := ih ay ru next
    exact ⟨.step (ordinaryForward base scope) (forwardWrites.cursor rel scope.fn) go rest,endScope⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel
