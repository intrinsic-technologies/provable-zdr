import ProvableZdr.Llama2c.Parts.ChatNativeRules
import ProvableZdr.Llama2c.ChatLoop.EncodeReady
import ProvableZdr.Llama2c.ChatLoop.PositionStep
import ProvableZdr.Llama2c.ChatLoop.ForwardFault

namespace ProvableZdr.Llama2c.Parts.Chat
open X86Proofs.VM LinuxUser LinuxUserProofs.VM Composition Concrete Mallocng Llama2c.ChatLoop

/-- Capture the faulting forward input at the same native selection as the
    normal model input, before either is converted into a CallsSegment. -/
def FaultInputAtPos (l : Launch) (entry : KernelState) : Prop :=
  ∀ {tokens site pos fresh regs k H phase epoch user},
    let c : Loop.Context := ⟨chatCaller entry,tokens,heapEnv l,chatSession l,[],l.tid,ChatVisitHeap l entry⟩
    Loop.Selected c site pos fresh regs k →
    Loop.ReservedPipeMemoryAt l c k H phase epoch user (pos+1) →
    ChatPersistent l entry k → pos < 512 → ¬ QuantBuffersNonNull k (mainBase entry + 80) →
    ForwardSite.FaultInput site regs k

abbrev StageSlice (l : Launch) (ds : List Decision) (H : HeapState) (s : ChatStage) :=
  ∀ {p x}, StageAt l ds H s p x → NativeSlice l ds H p x

end ProvableZdr.Llama2c.Parts.Chat
