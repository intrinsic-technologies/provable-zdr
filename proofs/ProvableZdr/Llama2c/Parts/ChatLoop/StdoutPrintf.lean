import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.Assistant
import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.PieceAdmission
import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.PieceRender

namespace ProvableZdr.Llama2c.Parts.ChatLoop
open LinuxUser Composition Concrete Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt

/-- Run one stdout printf with its concrete literal or caller-owned piece and return post. -/
theorem stdoutPrintf {l ds}
    (advance : Advance l ds)
    (pure : PureTransport l ds)
    (writer : Writer l ds)
    (probe : Probe l ds) :
    Printf l ds := by
  intro J c kind phase entry
  cases kind with
  | assistant => exact StdoutPrintf.assistantPrintf pure writer probe entry
  | piece ptr bs =>
    exact StdoutPrintf.piecePrintfWith pure (fun window stream va items choice ready =>
      StdoutPrintf.pieceRenderer pure writer probe window stream va items choice ready) entry

end ProvableZdr.Llama2c.Parts.ChatLoop
