import ProvableZdr.Llama2c.CallLegs.LinkedReentry
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ChatStreams
import ProvableZdr.Llama2c.ChatLoop.Prompt.FailedString
import ProvableZdr.Llama2c.Musl.Stdio.ReadBuffered
import ProvableZdr.Llama2c.Img.Instrs

namespace ProvableZdr.Llama2c.ChatLoop
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Concrete Musl.Stdio

/-- The guarded native caller resumes in main's block 26. -/
def mainCaller : List (Frame KernelData) := [.call "main" 26 (some ⟨64,0x401293⟩)]

private theorem mainCallerOk : Img.instrs.lifting.StackOk "chat" mainCaller := by
  have linked : Img.image.entry "main" = some ⟨Img.Fn.main.fn,Img.place_main⟩ := rfl
  exact ⟨_,(rfl : Img.image.entry "chat" = some ⟨Img.Fn.chat.fn,Img.place_chat⟩),
    .call linked rfl (by decide +kernel) (.nil (by decide +kernel))⟩

theorem enterChat {l s} (here : Here Concrete.carry l .chat s) :
    ∃ t, Thread.enterFn Img.image "chat" (argsOf (Machine.ThreadContext.capture s)) s.external mainCaller = some t ∧
      Agrees Img.instrs.lifting (launchThread Img.image s l.tid (some t)) ∧
      Running (launchThread Img.image s l.tid (some t)) l.tid t ∧ OnlyTask s l.tid := by
  obtain ⟨t,entered,agree,run,alone⟩ := enterCut here Img.instrs mainCaller mainCallerOk
    (by intro r hr; simp [mainCaller] at hr)
  refine ⟨t,?_,agree,run,alone⟩
  have fn : Img.image.func "chat" = some (Img.Fn.chat.ir Img.place_chat) := rfl
  rw [Thread.enterFn_of_func fn]
  exact entered

/-- Project the reached files and main's two last-byte sentinels onto
    the actual native call, including the physical stack pointer. -/
theorem entryStreamsAndPrompts {l ds H} (cut : CutState l .chat ds H) :
    let s := atPrefix l ds
    let c : Call := ⟨argsOf (Machine.ThreadContext.capture s),s.external⟩
    PipeStdioInv l (FileHeap.owns H) [] s ∧ Prompt.PromptsTerminated c := by
  let s := atPrefix l ds
  have slot : ChatSlot l H s := cut.extra
  refine ⟨Main.BuildTokenizerSampler.stdioAtChat cut.files slot.locals,?_⟩
  apply Prompt.PromptsTerminated.ofMain (B := mainBase s)
  · change word (argsOf (Machine.ThreadContext.capture s)) 4 = mainBase s-8
    have phys : word (argsOf (Machine.ThreadContext.capture s)) 4 = reg s .rsp := by
      simp only [word,argsOf_get]; rfl
    rw [phys,mainBase]; bv_omega
  · exact slot.locals.sentinels.1
  · exact slot.locals.sentinels.2

/-- The first prompt sees the entire launch input at the physical chat cut. -/
theorem firstInput {l ds H} (cut : CutState l .chat ds H) :
    ChatInputAt l (atPrefix l ds) .system := by
  have slot : ChatSlot l H (atPrefix l ds) := cut.extra
  have initial := slot.locals.pristine
  refine ⟨[], ⟨?_, by simp, by simp⟩, ?_⟩
  · simp [initial.empty]
  · simpa [ChatInputPhase.remaining] using initial.source

end ProvableZdr.Llama2c.ChatLoop
