import ProvableZdr.Llama2c.Parts.Chat.AdvancePrefix.Physical

namespace ProvableZdr.Llama2c.Parts.Chat
open LinuxUser Composition Concrete Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt

/-- Transport the physical prefix, exact census and closed log across one ordinary decision. -/
theorem advancePrefix {l ds H}
    (cut : CutState l .chat ds H) :
    Advance l ds := AdvancePrefix.advance cut

end ProvableZdr.Llama2c.Parts.Chat
