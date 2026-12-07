import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.Decode
import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.Path

namespace ProvableZdr.Llama2c.Parts.Chat
open LinuxUser Composition Concrete Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt

/-- Lift a positive pure instruction path, including timers at its internal cursors. -/
theorem purePrefix {l ds}
    (advance : Advance l ds)
    (pureLocal : ChatPureLocal) :
    PureTransport l ds :=
  PurePrefix.walk (fun ag run stage member step => PurePrefix.chatPureDecode ag run stage member step)
    advance pureLocal

end ProvableZdr.Llama2c.Parts.Chat
