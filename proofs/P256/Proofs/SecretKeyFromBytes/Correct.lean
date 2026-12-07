import P256.Proofs.SecretKeyFromBytes.Scalar.Range
import P256.Proofs.SecretKeyFromBytes.Scalar.Finish
import P256.Proofs.ReadBe.Correct

set_option autoImplicit false

namespace P256.Proofs.SecretKeyFromBytes

open P256.Spec P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs
open P256.Proofs.Program P256.Proofs.SecretKeyWrapper Scalar

theorem inline_decode_correct (bindings : Bindings) : InlineDecodeContract bindings := by
  intro initial s input hb hm hc entry
  obtain ⟨u, decoded⟩ := scalar_decode_of_readbe hc hb hm entry
    (fun _ _ _ => ReadBe.read_be_correct)
  obtain ⟨v, compared⟩ := scalar_range hc hb hm decoded
  exact scalar_finish hc hb hm decoded.inputSize compared

end P256.Proofs.SecretKeyFromBytes
