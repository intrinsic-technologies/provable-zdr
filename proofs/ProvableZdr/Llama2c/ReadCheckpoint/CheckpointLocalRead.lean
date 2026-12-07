import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalTable
import ProvableZdr.Llama2c.Img.Fn.fread
import ProvableZdr.Llama2c.Img.Fn.__stdio_read
import ProvableZdr.Llama2c.Img.Fn.__toread
import ProvableZdr.Llama2c.Img.Fn.string_read

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

checkpoint_locality fread 22
checkpoint_locality __stdio_read 15
checkpoint_locality __toread 6
checkpoint_locality string_read 6

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality
