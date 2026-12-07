import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode.Core

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode
open ProvableZdr.Llama2c.Img
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem decodeToread : freadTable ⟨Fn.__toread.fn, place___toread⟩ = true := by check_fread_decodes

end ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode
