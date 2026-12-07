import ProvableZdr.Llama2c.Certificates.FileReader.Block
import LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.Instrs

namespace ProvableZdr.Llama2c.Certificates.FileReader.Tables.AioClose
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.FileReader.Block

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : FileBlockCertificate (LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.ir place___aio_close) "__aio_close" 0 (LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.instrs_b0 place___aio_close) := by
  file_stack_block [0, 0] ends file_return_edge 4 LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.t_b0 place___aio_close slots 58

/-- All generated blocks of `__aio_close`, in the order used by its image certificate. -/
theorem checked : FileSequence (LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.ir place___aio_close) "__aio_close" 0 (LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.instrs_from0 place___aio_close) :=
  .cons b0 (.nil)

end ProvableZdr.Llama2c.Certificates.FileReader.Tables.AioClose
