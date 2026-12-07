import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Guides
import ProvableZdr.Llama2c.Parts.ChatLoop.FgetsLoop.Loop

namespace ProvableZdr.Llama2c.Parts.ChatLoop
open LinuxUser Composition Concrete Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt

/-- Walk buffered blocks and repeated refills until this fgets returns. -/
theorem fgetsLoop {l ds}
    (advance : Advance l ds)
    (pure : PureTransport l ds)
    (refill : Refill l ds) :
    Fgets l ds := by
  clear advance
  intro t g p x hGate
  have root := FgetsLoop.GatewayRoot.ofGatewayOf hGate
  obtain ⟨gw, mark, run⟩ := hGate
  rcases phaseRemaining_decomp l t.phase with hEmpty | ⟨body, nextPhase, hSplit, hLen, hNo0, hNo10⟩
  · exact FgetsLoop.emptyCase pure refill root mark run hEmpty
  · have hWin0 : Musl.Stdio.PipeInputWindow l { l.initial with external := Musl.Stdio.Fgets.pushed g.c }
        ((body ++ [10]) ++ nextPhase.remaining l) :=
      hSplit ▸ FgetsLoop.pipeInputWindow_of_ext rfl gw.gateway.window
    have hInit : FgetsLoop.LoopInv l ds t g nextPhase 0 [] body g.regs (Musl.Stdio.Fgets.pushed g.c) p x :=
      ⟨⟨rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim, mark, gw.memory.stdio, gw.memory.task,
        FgetsLoop.exitFrame0 gw, gw.gateway.regs, rfl,
        by simpa using gw.gateway.dest, by simpa using gw.gateway.capacity,
        gw.sentinel, FgetsBytesKept.refl _ _ _ _, rfl, rfl, rfl⟩,
        by omega, by simpa using hSplit, by simpa using hNo0, hNo10, run, hWin0⟩
    exact FgetsLoop.fgetsLoop_nonempty pure refill root body.length rfl hInit

end ProvableZdr.Llama2c.Parts.ChatLoop
