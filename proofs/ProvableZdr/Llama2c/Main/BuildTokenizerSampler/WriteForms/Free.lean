import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

certify_file_blocks free 1 as free
certify_file_blocks __libc_free 39 as libcFree
certify_file_blocks get_meta 28 as getMeta
certify_file_blocks nontrivial_free 68 as nontrivialFree

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms
