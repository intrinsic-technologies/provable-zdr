import P256.Proofs.SecretKeyWrapper.Interface
import P256.Proofs.Program.CallPre
import P256.Proofs.Program.State

set_option autoImplicit false

namespace P256.Proofs.SecretKeyWrapper

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

variable [bindings : Bindings] {s : RamState} {input : ByteArray} {slices : Array Input}

theorem input_size (h : ValidCallWithSlices secretKeyFromBytes s [input] slices) :
    input.size = 32 := by
  have ha := h.argumentsValid
  simpa [secretKeyFromBytes, Functions.secretKeyFromBytesArguments, Arith.slices, Arith.hasSize]
    using ha

end P256.Proofs.SecretKeyWrapper
