import X86Proofs.Instructions.Add.Generated.AccImm32.Triple
import X86Proofs.Step.Decode.Legacy0
import X86Proofs.Step.FetchImm
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import Hkdf.Proofs.Common.SHA256.Compression.Support

set_option autoImplicit false

namespace Hkdf.Proofs.Common.SHA256.Compression

open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

theorem add_eax_imm32_effect_step [Bindings] (p : BitVec 64)
    (imm : BitVec 32) :
    StepEffect (σ := Ram) (fun s => s.RIP = p) (codeRange p (0x05 :: immBytes 32 imm))
      (addR32Imm32Effect p 5 0 imm) := by
  exact X86Proofs.add_eax_imm32_effect_step (σ := Ram) p imm

end Hkdf.Proofs.Common.SHA256.Compression
