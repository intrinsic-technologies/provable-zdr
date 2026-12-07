import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalTable
import ProvableZdr.Llama2c.Img.Fn.read_checkpoint
import ProvableZdr.Llama2c.Img.Fn.__strchrnul
import ProvableZdr.Llama2c.Img.Fn.strchr
import ProvableZdr.Llama2c.Img.Fn.strlen

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

checkpoint_locality read_checkpoint 34
checkpoint_locality __strchrnul 15
checkpoint_locality strchr 2
checkpoint_locality strlen 12

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality
