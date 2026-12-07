import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalTable
import ProvableZdr.Llama2c.Img.Fn.__fdopen
import ProvableZdr.Llama2c.Img.Fn.fopen
import ProvableZdr.Llama2c.Img.Fn.__ofl_add

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

checkpoint_locality __fdopen 32
checkpoint_locality fopen 19
checkpoint_locality __ofl_add 5

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality
