import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalTable
import ProvableZdr.Llama2c.Img.Fn.__stdio_write
import ProvableZdr.Llama2c.Img.Fn.__stdout_write
import ProvableZdr.Llama2c.Img.Fn.sn_write
import ProvableZdr.Llama2c.Img.Fn.memchr

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

checkpoint_locality __stdio_write 17
checkpoint_locality __stdout_write 7
checkpoint_locality sn_write 8
checkpoint_locality memchr 24

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality
