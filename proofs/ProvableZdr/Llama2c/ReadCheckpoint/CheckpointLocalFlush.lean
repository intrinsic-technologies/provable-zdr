import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalTable
import ProvableZdr.Llama2c.Img.Fn.fflush
import ProvableZdr.Llama2c.Img.Fn.__unlockfile
import ProvableZdr.Llama2c.Img.Fn.__lockfile

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

checkpoint_locality fflush 40
checkpoint_locality __unlockfile 8
checkpoint_locality __lockfile 15

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality
