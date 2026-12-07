import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Sites

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Observe
open ProvableZdr.Llama2c.Img
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem decodeLibcMallocImpl : table ⟨Fn.__libc_malloc_impl.fn,place___libc_malloc_impl⟩ = true := by check_decodes

end ProvableZdr.Mallocng.ScratchDepth.Interior.Observe
