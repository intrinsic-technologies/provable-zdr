import ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall.Paths

namespace ProvableZdr.Llama2c.Parts.ChatLoop
open LinuxUser Composition Concrete Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt
open X86 X86Proofs X86Proofs.VM LinuxUserProofs LinuxUserProofs.VM Musl.Stdio

set_option maxHeartbeats 1200000 in
/-- Give the buffered and overflow putchar paths one typed newline return. -/
theorem newlineCall {l ds}
    (advance : Advance l ds)
    (pure : PureTransport l ds)
    (writer : Writer l ds)
    (probe : Probe l ds) :
    FileCall .newline l ds := by
  clear advance
  intro J p phase h
  have callback (trigger : Putchar.line p ∨ Putchar.pos p = Putchar.last p)
      (send : ∀ c, Putchar.Tail p c → Overflow.flush c) :
      Callee .output l ds J "putchar" p (FileReturn .newline l (atPrefix l ds) J p phase) := by
    rcases h.stdio.staticOut.callbacks.2.2.2 with first | regular
    · exact NewlineCall.firstPath pure probe h trigger send (first.trans (by decide))
    · exact NewlineCall.regularPath pure writer h trigger send (regular.trans (by decide))
  intro visits turns x st t cur stack tie en run
  by_cases line : Putchar.line p
  · apply callback (.inl line) _ cur stack tie en run
    intro c tail
    obtain ⟨_, _, _, _, _, _, _, mode, _, _⟩ :=
      NewlineCall.overflowSetup h.alive h.stdio h.input h.current h.rsp tail
    right
    unfold Overflow.special Overflow.byte Overflow.fp
    rw [tail.file, mode, tail.arg]
    have byte : ((Putchar.value p).setWidth 8).setWidth 32 = (Putchar.byte p).setWidth 32 := by
      unfold Putchar.value Putchar.byte; bv_omega
    rwa [byte]
  by_cases full : Putchar.pos p = Putchar.last p
  · by_cases fresh : field p.mem stdout 32 64 = 0
    · obtain ⟨room, finish⟩ := NewlineCall.slowBuffered h line full fresh
      exact NewlineCall.runPureFile (c := p) (J := J) (post := FileReturn .newline l (atPrefix l ds) J p phase) (fn := "putchar") (S := Putchar.slowBufferSpec) (key := p) pure Putchar.slowBufferWithin ⟨⟨rfl,rfl⟩,room⟩
        (fun _ post => post.1) (by decide) (by intro b; trivial)
        (fun o k post df time => finish _ [] ⟨rfl,df,o,post,rfl,time⟩) cur stack tie en run
    · apply callback (.inr full) _ cur stack tie en run
      intro c tail
      obtain ⟨_, _, _, _, _, _, _, _, _, old⟩ :=
        NewlineCall.overflowSetup h.alive h.stdio h.input h.current h.rsp tail
      have oriented : ¬ Overflow.fresh c := by
        unfold Overflow.fresh Overflow.fp; rwa [tail.file, tail.memory]
      obtain ⟨pos, last⟩ := old oriented
      left
      unfold Overflow.full Overflow.pos Overflow.fp
      rwa [tail.file, pos, last]
  · obtain ⟨room, finish⟩ := NewlineCall.buffered h line full
    exact NewlineCall.runPureFile (c := p) (J := J) (post := FileReturn .newline l (atPrefix l ds) J p phase) (fn := "putchar") (S := Putchar.spec) (key := p) pure Putchar.within ⟨⟨rfl,rfl⟩,room⟩
      (fun _ post => post.abi) (by decide) (by intro b; trivial)
      (fun o k post df time => finish _ [] ⟨rfl,df,o,post,rfl,time⟩) cur stack tie en run

end ProvableZdr.Llama2c.Parts.ChatLoop
