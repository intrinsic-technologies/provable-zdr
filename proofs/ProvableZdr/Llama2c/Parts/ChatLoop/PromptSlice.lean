import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Assembly
import ProvableZdr.Llama2c.Parts.Chat.AdvancePrefix
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix
import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutWriter
import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutProbe
import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf
import ProvableZdr.Llama2c.Parts.ChatLoop.ScalarRefill
import ProvableZdr.Llama2c.Parts.ChatLoop.DrainedRefill
import ProvableZdr.Llama2c.Parts.ChatLoop.FgetsLoop
import ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway
import ProvableZdr.Llama2c.Parts.ChatLoop.TrimLine
import ProvableZdr.Llama2c.Parts.ChatLoop.GuideEntries
import ProvableZdr.Llama2c.Parts.ChatLoop.RenderEncode
import ProvableZdr.Llama2c.Parts.ChatLoop.AssistantCount
import ProvableZdr.Llama2c.Parts.ChatLoop.SelectCountReturn
import ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall
import ProvableZdr.Llama2c.Parts.ChatLoop.FlushCall
import ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel
import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
import ProvableZdr.Llama2c.Parts.ChatLoop.LastPrintedHeap
import ProvableZdr.Llama2c.Parts.ChatLoop.TailFreeDispatch

namespace ProvableZdr.Llama2c.Parts.ChatLoop
open LinuxUser Composition Concrete Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt

private theorem outputCallbacks {l ds H} (cut : CutState l .chat ds H) (pureLocal : ChatPureLocal) :
    PureTransport l ds ∧ Writer l ds ∧ Probe l ds := by
  have advance : Advance l ds := Chat.advancePrefix cut
  have pure : PureTransport l ds := Chat.purePrefix advance pureLocal
  have write : Writer l ds := stdoutWriterCall advance pure
  exact ⟨pure, write, stdoutProbe advance pure write⟩

theorem promptSlice {l ds H} (again : Bool) (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds)) (pureLocal : ChatPureLocal)
    (encode : ChatEncodeConcreteFacts l ds) : StageSlice l ds H (if again then .again else .first) := by
  obtain ⟨pure, writer, probe⟩ := outputCallbacks cut pureLocal
  have advance : Advance l ds := Chat.advancePrefix cut
  have printf : Printf l ds := stdoutPrintf advance pure writer probe
  have refill : Refill l ds := drainedRefill advance pure (scalarRefill advance)
  obtain ⟨admits, next⟩ := guideEntries cut here pure
  intro p x
  exact promptStage again pureLocal admits next (guideGateway advance pure printf)
    (fgetsLoop advance pure refill) (trimLine pure) (renderEncode cut here pure encode)

theorem assistantWithPrintf {l ds H} (cut : CutState l .chat ds H) (pureLocal : ChatPureLocal) :
    StageSlice l ds H .assistant := by
  obtain ⟨pure, writer, probe⟩ := outputCallbacks cut pureLocal
  have printf : Printf l ds := stdoutPrintf (Chat.advancePrefix cut) pure writer probe
  intro p x
  exact assistantStage pureLocal (assistantCount cut pure printf) (selectCount pure)

theorem positionWithOutput {l ds H} (cut : CutState l .chat ds H) (pureLocal : ChatPureLocal)
    (model : ChatPositionModelAtPos l (atPrefix l ds)) (fault : FaultInputAtPos l (atPrefix l ds))
    (expiry : FaultExpiry l) : StageSlice l ds H .position := by
  obtain ⟨pure, writer, probe⟩ := outputCallbacks cut pureLocal
  have advance : Advance l ds := Chat.advancePrefix cut
  intro p x
  exact positionStage pureLocal (sampleModel cut pure model fault expiry)
    (sampleOutput cut pure (stdoutPrintf advance pure writer probe)
      (newlineCall advance pure writer probe) (flushCall advance pure writer probe))

theorem finishWithNewline {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds)) (pureLocal : ChatPureLocal)
    (alloc : AllocSlice l ds H) (tail : TailPoint l ds H (ChatReachedPoint l ds H)) :
    StageSlice l ds H .finish := by
  obtain ⟨pure, writer, probe⟩ := outputCallbacks cut pureLocal
  have newline : FileCall .newline l ds := newlineCall (Chat.advancePrefix cut) pure writer probe
  intro p x
  exact finishStage pureLocal (lastPrinted cut here pure newline) (tailDispatch cut here pure alloc tail)

end ProvableZdr.Llama2c.Parts.ChatLoop
