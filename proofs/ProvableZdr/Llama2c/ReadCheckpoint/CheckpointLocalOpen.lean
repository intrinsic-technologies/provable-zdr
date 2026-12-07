import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalTable
import ProvableZdr.Llama2c.Img.Fn.open_
import ProvableZdr.Llama2c.Img.Fn.__syscall_cp
import ProvableZdr.Llama2c.Img.Fn.__syscall_cp_c

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

checkpoint_locality open_ 10
checkpoint_locality __syscall_cp 1
checkpoint_locality __syscall_cp_c 3

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality
