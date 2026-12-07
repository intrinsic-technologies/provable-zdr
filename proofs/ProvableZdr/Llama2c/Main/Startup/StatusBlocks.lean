import ProvableZdr.Llama2c.Main.Startup.StatusReplay
import ProvableZdr.Llama2c.Img.Instrs

namespace ProvableZdr.Llama2c.Main.Startup.Status
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

run_cmd Replay.function `ProvableZdr.Llama2c.Img.Fn.__init_ssp `ProvableZdr.Llama2c.Main.Startup.Status.Ssp

run_cmd Replay.function `ProvableZdr.Llama2c.Img.Fn.__init_libc `ProvableZdr.Llama2c.Main.Startup.Status.Libc
run_cmd Replay.function `ProvableZdr.Llama2c.Img.Fn.__init_tls `ProvableZdr.Llama2c.Main.Startup.Status.Tls
run_cmd Replay.function `ProvableZdr.Llama2c.Img.Fn.__copy_tls `ProvableZdr.Llama2c.Main.Startup.Status.Copy
run_cmd Replay.function `ProvableZdr.Llama2c.Img.Fn.memcpy `ProvableZdr.Llama2c.Main.Startup.Status.Memcpy
run_cmd Replay.function `ProvableZdr.Llama2c.Img.Fn._start `ProvableZdr.Llama2c.Main.Startup.Status.Start
run_cmd Replay.function `ProvableZdr.Llama2c.Img.Fn._start_c `ProvableZdr.Llama2c.Main.Startup.Status.StartC
run_cmd Replay.function `ProvableZdr.Llama2c.Img.Fn.__libc_start_main `ProvableZdr.Llama2c.Main.Startup.Status.StartMain
run_cmd Replay.function `LinuxUserProofs.Musl.SetThreadArea.Generated.Fn.__set_thread_area `ProvableZdr.Llama2c.Main.Startup.Status.Area

end ProvableZdr.Llama2c.Main.Startup.Status
