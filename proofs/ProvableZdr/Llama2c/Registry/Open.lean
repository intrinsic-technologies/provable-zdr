import ProvableZdr.Llama2c.Registry.Replay
import LinuxUserProofs.Musl.Open.Proof
import ProvableZdr.Llama2c.Img.Fn.open_

namespace ProvableZdr.Llama2c.Registry

open X86Proofs X86Proofs.VM LinuxUserProofs LinuxUserProofs.Musl ProvableZdr.Llama2c.Img

set_option Elab.async false
set_option maxRecDepth 8192

run_cmd do
  Replay.contract
    `LinuxUserProofs.Musl.open_satisfies `ProvableZdr.Llama2c.Registry.Proof.open
    [(`LinuxUserProofs.Musl.Open.Generated.Fn.open_, `ProvableZdr.Llama2c.Img.Fn.open_)] none [`fn, `ir, `live]

end ProvableZdr.Llama2c.Registry
