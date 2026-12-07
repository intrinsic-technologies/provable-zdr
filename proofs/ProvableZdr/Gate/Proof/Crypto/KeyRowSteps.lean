import ProvableZdr.Gate.Proof.Crypto.KeyInvocation

namespace ProvableZdr.Gate.Proof.Crypto

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open CryptoBridge Spec Spec.Gate
attribute [local instance] bodyBindings

/-- Pair the ordinary-row results on the full and restricted bare states. Determinism
of the real Linux decision identifies their process successors, and both bare stores
use exactly the same evaluated decoder writes. -/
theorem KeyOwned.ofOrdinary {text} {table : BodyTable text} {row : LinkedRule text}
    {b watch flags shadowFlags inside r p k i t q u u'}
    (first : BodyTable.OrdinarySuccessor table row inside watch flags pid1 r t k u i)
    (second : BodyTable.OrdinarySuccessor table row inside watch shadowFlags pid1 p q k u' i)
    (found : table.lookup k.RIP.toNat = some row) (bytes : HoldsBytes r.external r.RIP.toNat row.bytes)
    (code : CodeIn (codeRange k.RIP row.bytes) k) (kr : ReadyToStepAt 0 false k) :
    KeyOwned table b watch inside r p k i t q u := by
  have eq := (Step.Result.next.inj (second.ordinary.step.symm.trans first.ordinary.step)).1
  subst u'
  exact ⟨first.bare, second.bare, first.ordinary, first.cpu, second.cpu, fun _ _ => first.kernelReady,
    ⟨row, found, bytes, code, .inl first.kernelHeld⟩, first.decoded ▸ first.ramMemory,
    second.decoded ▸ second.ramMemory, first.frame, readyCore_of_readyAt kr⟩

end ProvableZdr.Gate.Proof.Crypto
