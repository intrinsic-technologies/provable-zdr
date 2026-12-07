import ProvableZdr.Llama2c.Registry.Core
import ProvableZdr.Llama2c.Img.Specs

namespace ProvableZdr.Llama2c.Registry

open X86Proofs.Lift X86Proofs X86Proofs.VM LinuxUserProofs LinuxUserProofs.Musl ProvableZdr.Llama2c.Img

set_option Elab.async false
set_option maxRecDepth 8192

run_cmd do
  Replay.contract
    `LinuxUserProofs.Musl.initTls_satisfies `ProvableZdr.Llama2c.Registry.Proof.initTls
    [(`LinuxUserProofs.Musl.InitTls.Generated.Fn.__init_tls, `ProvableZdr.Llama2c.Img.Fn.__init_tls)]
    (some ⟨`ProvableZdr.Llama2c.Img.place___init_tls, `ProvableZdr.Llama2c.Img.place___init_tls⟩)

private theorem tlsPlaced : InitTls.Generated.Fn.__init_tls.code.Placed place___init_tls code :=
  ⟨codeRange_sub_section (s := load1Section) (.head _) 0xb8e0 495 (by decide +kernel)
     (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl,
   by decide +kernel, by decide +kernel⟩

theorem __init_tls_satisfies (deployed : initTlsEnv.Deployed image place___init_tls) :
    VM.SatisfiesCalls image "__init_tls" (initTlsSpec (InitTlsSyms.of place___init_tls) image.code) :=
  Proof.initTls image place___init_tls (Image.ofList_entry namesNodup (i := 110) rfl) tlsPlaced
    ⟨⟨by decide +kernel, by decide +kernel, trivial⟩, trivial, trivial⟩
    ⟨⟨__copy_tls_satisfies, Img.__set_thread_area_satisfies, trivial⟩, deployed⟩

end ProvableZdr.Llama2c.Registry
