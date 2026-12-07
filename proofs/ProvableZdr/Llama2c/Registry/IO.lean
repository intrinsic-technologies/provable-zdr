import ProvableZdr.Llama2c.Registry.Core
import ProvableZdr.Llama2c.Registry.Open
import ProvableZdr.Llama2c.Img.Specs

namespace ProvableZdr.Llama2c.Registry

open X86Proofs X86Proofs.VM LinuxUserProofs LinuxUserProofs.Musl ProvableZdr.Llama2c.Img

set_option Elab.async false
set_option maxRecDepth 8192

run_cmd do
  Replay.contract
    `LinuxUserProofs.Musl.close_satisfies `ProvableZdr.Llama2c.Registry.Proof.close
    [(`LinuxUserProofs.Musl.Close.Generated.Fn.close, `ProvableZdr.Llama2c.Img.Fn.close)]

theorem open__satisfies (deployed : openEnv.Deployed image place_open_) :
    VM.SatisfiesCalls image "open" (openSpec image.code) :=
  Proof.open image place_open_ (Image.ofList_entry namesNodup (i := 36) rfl)
    placed_open_ ⟨⟨by decide +kernel, by decide +kernel, trivial⟩, trivial, trivial⟩
    ⟨⟨__syscall_cp_satisfies, __syscall_ret_satisfies, trivial⟩, deployed⟩

theorem close_satisfies (deployed : closeEnv.Deployed image place_close) :
    VM.SatisfiesCalls image "close" (closeSpec image.code) :=
  Proof.close image place_close (Image.ofList_entry namesNodup (i := 108) rfl)
    placed_close ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩, trivial, trivial⟩
    ⟨⟨Img.__aio_close_satisfies, __syscall_cp_satisfies, __syscall_ret_satisfies, trivial⟩, deployed⟩

end ProvableZdr.Llama2c.Registry
