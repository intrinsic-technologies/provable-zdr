import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Sites

namespace ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.Observe
open ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior.Observe

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem decodeFopen : table ⟨Fn.fopen.fn, place_fopen⟩ = true := by check_decodes
theorem decodeFmodeflags : table ⟨Fn.__fmodeflags.fn, place___fmodeflags⟩ = true := by check_decodes
theorem decodeStrchrnul : table ⟨Fn.__strchrnul.fn, place___strchrnul⟩ = true := by check_decodes
theorem decodeOflAdd : table ⟨Fn.__ofl_add.fn, place___ofl_add⟩ = true := by check_decodes
theorem decodeOflLock : table ⟨Fn.__ofl_lock.fn, place___ofl_lock⟩ = true := by check_decodes
theorem decodeOflUnlock : table ⟨Fn.__ofl_unlock.fn, place___ofl_unlock⟩ = true := by check_decodes
theorem decodeStrchr : table ⟨Fn.strchr.fn, place_strchr⟩ = true := by check_decodes
theorem decodeStrlen : table ⟨Fn.strlen.fn, place_strlen⟩ = true := by check_decodes

end ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.Observe
