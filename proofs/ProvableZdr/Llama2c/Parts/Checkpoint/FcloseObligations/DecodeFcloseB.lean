import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Sites

namespace ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.Observe
open ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior.Observe

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem decodeFflush : table ⟨Fn.fflush.fn, place_fflush⟩ = true := by check_decodes
theorem decodeAioClose : table ⟨Fn.__aio_close.fn, place___aio_close⟩ = true := by check_decodes
theorem decodeLseek : table ⟨Fn.__lseek.fn, place___lseek⟩ = true := by check_decodes
theorem decodeStdioClose : table ⟨Fn.__stdio_close.fn, place___stdio_close⟩ = true := by check_decodes
theorem decodeStdioSeek : table ⟨Fn.__stdio_seek.fn, place___stdio_seek⟩ = true := by check_decodes
theorem decodeUnlistLockedFile : table ⟨Fn.__unlist_locked_file.fn, place___unlist_locked_file⟩ = true := by check_decodes

end ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.Observe
