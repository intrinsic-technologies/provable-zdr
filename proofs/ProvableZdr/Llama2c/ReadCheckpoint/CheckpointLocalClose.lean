import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalTable
import ProvableZdr.Llama2c.Img.Fn.fclose
import ProvableZdr.Llama2c.Img.Fn.__stdio_close
import ProvableZdr.Llama2c.Img.Fn.__aio_close
import ProvableZdr.Llama2c.Img.Fn.__ofl_lock
import ProvableZdr.Llama2c.Img.Fn.__ofl_unlock
import ProvableZdr.Llama2c.Img.Fn.__unlist_locked_file

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

checkpoint_locality fclose 24
checkpoint_locality __stdio_close 5
checkpoint_locality __aio_close 1
checkpoint_locality __ofl_lock 2
checkpoint_locality __ofl_unlock 1
checkpoint_locality __unlist_locked_file 1

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality
