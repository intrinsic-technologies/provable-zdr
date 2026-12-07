import X86Proofs.Step.Decode.Legacy0
import X86Proofs.Step.ReadyToStep

namespace Crypto.Compat

open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

/-- A flat 64-bit code segment suffices for the decoder at the new pin. -/
theorem mode_of_ready [Bindings] {s : RamState} (h : ReadyToStep s) : In64BitMode s :=
  in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma

end Crypto.Compat
