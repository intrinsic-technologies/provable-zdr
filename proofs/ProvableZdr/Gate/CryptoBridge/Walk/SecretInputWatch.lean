import ProvableZdr.Gate.CryptoBridge.Walk.P256Payload
import ProvableZdr.Gate.CryptoBridge.Walk.SecretInput

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate P256.Proofs.Program P256.Spec.Program.Routines
open P256.Proofs.SecretKeyWrapper X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

/-- The wrapper loads the first pointer from the table at entry RDI into RSI.
That pointer names the 32 bytes observed by PID 1 at the call. -/
theorem secret_input_watched {s initial start input} (v : EntryView s initial) (fp : Footprint v .p256)
    (valid : secretOp.valid initial input) (observed : secretOp.observed s input)
    (entry : GuardedEntry initial start input) :
    ∀ j < 32, v.watch (start.regValue .rsi + BitVec.ofNat 64 j) := by
  intro j hj
  apply singletonPayloadWatch v fp valid.choose_spec observed.1.2.1 entry.sourceAddress (by rw [observed.2]; exact entry.sourceBounded)
  rwa [observed.2]

end ProvableZdr.Gate.CryptoBridge.P256Body
