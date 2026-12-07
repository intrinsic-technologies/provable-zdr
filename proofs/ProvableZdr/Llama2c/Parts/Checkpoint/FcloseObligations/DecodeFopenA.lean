import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Sites

namespace ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.Observe
open ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior.Observe

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem decodeFdopen : table ⟨Fn.__fdopen.fn, place___fdopen⟩ = true := by check_decodes

end ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.Observe
