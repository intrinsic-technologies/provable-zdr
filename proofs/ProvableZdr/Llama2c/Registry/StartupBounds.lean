import ProvableZdr.Llama2c.Registry.Startup
import LinuxUserProofs.Musl.InitTls.CopyBound

namespace ProvableZdr.Llama2c.Registry
open X86Proofs X86Proofs.VM LinuxUserProofs LinuxUserProofs.Musl ProvableZdr.Llama2c.Img

set_option Elab.async false
set_option maxRecDepth 8192

run_cmd do
  Replay.contract
    `LinuxUserProofs.Musl.initTlsDeployed_of_copyTls `ProvableZdr.Llama2c.Registry.Proof.tlsBudget
    [(`LinuxUserProofs.Musl.InitTls.Generated.Fn.__copy_tls, `ProvableZdr.Llama2c.Img.Fn.__copy_tls),
     (`LinuxUserProofs.Musl.Memcpy.Generated.Fn.memcpy, `ProvableZdr.Llama2c.Img.Fn.memcpy)]

/-- The bound on the linked TLS copy includes the actual assembly memcpy.
    Both placements resolve the same libc object. -/
theorem tlsDeployed : initTlsEnv.Deployed image place___init_tls :=
  Proof.tlsBudget image place___init_tls place___copy_tls place_memcpy
    (Image.ofList_entry namesNodup (i:=109) rfl) placed___copy_tls
    (Image.ofList_entry namesNodup (i:=98) rfl) rfl

run_cmd do
  Replay.contract
    `LinuxUserProofs.Musl.initSsp_bounded `ProvableZdr.Llama2c.Registry.Proof.sspBudget
    [(`LinuxUserProofs.Musl.LibcStartMain.Generated.Fn.__init_ssp, `ProvableZdr.Llama2c.Img.Fn.__init_ssp)]

/-- The frozen stack-protector hook returns in one instruction. -/
theorem libcDeployed : initLibcEnv.Deployed image libcPlacement :=
  ⟨1,Proof.sspBudget image place___init_ssp (Image.ofList_entry namesNodup (i:=29) rfl)⟩

/-- The frozen libc initializer needs only its input-state precondition. -/
theorem initLibc : VM.SatisfiesCalls image "__init_libc" (initLibcSpec image (InitLibcSyms.of libcPlacement)) :=
  __init_libc_satisfies tlsDeployed libcDeployed

end ProvableZdr.Llama2c.Registry
