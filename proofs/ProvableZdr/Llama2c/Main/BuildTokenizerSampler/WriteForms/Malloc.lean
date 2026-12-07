import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

certify_file_blocks memcpy 8 as memcpy
certify_file_blocks malloc 1 as malloc
certify_file_blocks __libc_malloc_impl 72 as libcMalloc
certify_file_blocks __malloc_alloc_meta 47 as allocMeta
certify_file_blocks __mmap 16 as mmap
certify_file_blocks __mprotect 4 as mprotect

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms
