import ProvableZdr.Llama2c.Parts.ChatLoop.FlushCall.Paths

namespace ProvableZdr.Llama2c.Parts.ChatLoop
open LinuxUser Composition Concrete Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt
open X86 X86Proofs X86Proofs.VM LinuxUserProofs LinuxUserProofs.VM Musl.Stdio

set_option maxHeartbeats 1200000 in
/-- Return from the empty, first-writer or installed-writer stdout flush. -/
theorem flushCall {l ds}
    (advance : Advance l ds)
    (pure : PureTransport l ds)
    (writer : Writer l ds)
    (probe : Probe l ds) :
    FileCall .flush l ds := by
  clear advance
  intro J p phase h
  intro visits turns x st t cur stack tie en run
  by_cases drained : Fflush.drained p.mem (Fflush.fp p)
  · obtain ⟨room, finish⟩ := FlushCall.empty h drained
    exact NewlineCall.runPureFile (c := p) (J := J) (post := FileReturn .flush l (atPrefix l ds) J p phase) (fn := "fflush") (S := Fflush.emptySpec) (key := p) pure Fflush.emptyWithin ⟨⟨rfl,rfl⟩,room⟩
      (fun _ post => post.1) (by decide) (by intro b; trivial)
      (fun o k post df time => finish _ [] ⟨rfl,df,o,post,rfl,time⟩) cur stack tie en run
  · have fp : Fflush.fp p = stdout := h.arg
    rcases h.stdio.staticOut.callbacks.2.2.2 with first | regular
    · exact FlushCall.firstPath pure probe h drained (by rw [fp]; exact first.trans (by decide)) cur stack tie en run
    · exact FlushCall.regularPath pure writer h drained (by rw [fp]; exact regular.trans (by decide)) cur stack tie en run

end ProvableZdr.Llama2c.Parts.ChatLoop
