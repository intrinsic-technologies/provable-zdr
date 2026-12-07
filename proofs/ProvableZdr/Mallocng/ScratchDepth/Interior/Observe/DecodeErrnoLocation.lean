import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Sites

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Observe
open ProvableZdr.Llama2c.Img
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem decodeErrnoLocation : table ⟨Fn.__errno_location.fn,place___errno_location⟩ = true := by check_decodes

end ProvableZdr.Mallocng.ScratchDepth.Interior.Observe
