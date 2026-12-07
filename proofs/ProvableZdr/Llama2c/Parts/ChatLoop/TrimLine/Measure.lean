import ProvableZdr.Llama2c.Parts.ChatLoop.TrimLine.Strlen
import ProvableZdr.Llama2c.Parts.ChatLoop.TrimLine.Walk

namespace ProvableZdr.Llama2c.Parts.ChatLoop.TrimLine
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete Llama2c.ChatLoop Llama2c.Main.BuildTokenizerSampler Parts.Chat Parts.Chat.NativePrompt GuideGateway
open Guide Guide.LineCall Img.Fn.chat
open ForwardSite (lookup)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

theorem measureCall {l} (s : Guide.Site) (u : Regs) (m : KernelData) (c : Strlen.Context)
    (args : Regs) (files : Basic.Space.FilesApart m)
    (call : (measuring s u m mainCaller).blockStep Img.image = .ofOption
      (Thread.enterFn Img.image "strlen" args (Guide.LineCall.pushed s u m)
        (.call "chat" (Strip.label s .length) (some ⟨64,pc s⟩) :: mainCaller)))
    (pre : Strlen.spec.pre c args (Guide.LineCall.pushed s u m)) :
    ∃ o, Strlen.spec.post c o ∧ ∀ t', Frame.accepts (some ⟨64,pc s⟩) o.tag = true →
      Thread.enter Img.image "chat" (Strip.label s .length) o.values o.store mainCaller = some t' →
      Walk l (max 1 ((counts (callLabel s)).length-0)+(5*c.length+18+1)) (measuring s u m mainCaller) t' := by
  obtain ⟨a,o,entry,⟨n,b,bound,path,done_⟩,post⟩ := Strlen.within c args (Guide.LineCall.pushed s u m) pre
  let fr : Public.Frames := .call "chat" (Strip.label s .length) (some ⟨64,pc s⟩) :: mainCaller
  have original := Thread.enterFn_stack_eq entry
  have lifted : Thread.enterFn Img.image "strlen" args (Guide.LineCall.pushed s u m) fr = some (a.withStack fr) := by
    rw [Thread.enterFn_stack (stack := []) fr,entry]; rfl
  rw [lifted] at call
  have block := StepsN.of_blockStep (t := measuring s u m mainCaller) lookup call
  let B := max 1 ((counts (callLabel s)).length-0)
  have front : Walk l B (measuring s u m mainCaller) (a.withStack fr) := by
    refine singleBlock ⟨B,Nat.le_refl _,block⟩ rfl mainStack ?_ ?_ files
    · change 0+B ≤ (counts (callLabel s)).length
      dsimp only [B]; cases s <;> decide
    · cases s <;> simp only [measuring,callBody]
      · check_file_body Img.Fn.chat.b90
      · check_file_body Img.Fn.chat.b110
      · check_file_body Img.Fn.chat.b28
  refine ⟨o,post,?_⟩
  intro t accept enter
  obtain ⟨empty,ret⟩ := step_done_withStack done_ fr
  have last : (b.withStack fr).step Img.image = .next t := by
    rw [ret]; dsimp only [fr]; rw [Thread.ret_call_of_accepts accept,enter]; rfl
  have steps := path.append fr
  rw [original,empty,List.nil_append] at steps
  have pure : PurePath l (a.withStack (a.stack ++ fr)) (n+1) := strlenRun (l := l) entry path (innerStack (Strip.label s .length) (some ⟨64,pc s⟩))
  rw [original,List.nil_append] at pure
  apply front.trans
  exact ⟨n+1,Nat.succ_le_succ bound,steps.trans (.succ last (.zero _)),pure⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.TrimLine
