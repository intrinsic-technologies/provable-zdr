import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalTable
import ProvableZdr.Llama2c.Img.Fn.fseek
import ProvableZdr.Llama2c.Img.Fn.ftell
import ProvableZdr.Llama2c.Img.Fn.__fseeko_unlocked
import ProvableZdr.Llama2c.Img.Fn.__ftello_unlocked
import ProvableZdr.Llama2c.Img.Fn.__lseek
import ProvableZdr.Llama2c.Img.Fn.__stdio_seek

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

checkpoint_locality fseek 7
checkpoint_locality ftell 7
checkpoint_locality __fseeko_unlocked 14
checkpoint_locality __ftello_unlocked 10
checkpoint_locality __lseek 3
checkpoint_locality __stdio_seek 1

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality
