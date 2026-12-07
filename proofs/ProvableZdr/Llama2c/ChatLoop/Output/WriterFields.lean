import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Fwrite
import ProvableZdr.Llama2c.Musl.Stdio.WriteFileFields

namespace ProvableZdr.Llama2c.ChatLoop.Output
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Musl.Stdio.WriteRequest

/-- Protect fflush's read cursors across an actual pipe callback, even when
    the write failed and musl marked the FILE and wrote errno. -/
theorem writerPreciseFields {c fd id tid s raw kernel resumed v out}
    (post : PipeWrite.Post c fd id tid s raw kernel resumed v out) (scratch : Scratch c) :
    ∀ p n, p.toNat+n/8 ≤ Memory.userLimit →
      (∀ w ∈ preciseWrites c, Apart c.mem p (n/8) w.1 w.2) → memLoad out.store p n = memLoad c.mem p n := by
  obtain ⟨prior,times,entered⟩ := post.entered
  have before := entered.memory (entered.current.symm.trans post.current)
  have after_ := post.phase.memory (post.effect.memory.1.trans post.current)
  have hs := after_.1.trans (post.effect.memory.2.2.2.2.2.2.trans (before.1.trans times.memory.1))
  have hb := after_.2.trans (post.effect.memory.2.2.2.2.1.trans (before.2.trans times.memory.2.1))
  have view : Memory.space resumed = Memory.space c.mem := (congrArg (·.getD {}) hs).trans (frame c).space
  have ranges := scratch.replyRanges post.loop.sp (congrArg Prod.fst post.loop.controls) hs hb
  intro p n bound away
  apply Eq.trans (post.returned.precise.load bound ?_)
  · exact (Musl.memLoad_of_memory hs hb p n).trans ((frame c).load bound
      (fun w hw => away w (List.mem_append_left _ (List.mem_append_left _ hw))))
  · intro w hw
    apply Apart.of_space' view
    apply away w
    rcases List.mem_append.mp hw with reply | field
    · exact List.mem_append_left _ (List.mem_append_right _ (ranges w reply))
    · exact List.mem_append_right _ field

end ProvableZdr.Llama2c.ChatLoop.Output
