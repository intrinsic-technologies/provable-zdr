import P256.Proofs.SecretKeyFromBytes.Scalar.Range
import ProvableZdr.Gate.CryptoBridge.Walk.SecretCompareRows
import ProvableZdr.Gate.CryptoBridge.Walk.SecretDecoded

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

/-- The actual branch, four scalar loads, and 42 instructions comparing the
input against the curve order end on the same compared RAM state at step 306. -/
theorem secret_compared {h e ret state initial input}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = secretOp.entry) (machine : MachineReady initial)
    (valid : secretOp.valid initial input) (obs : secretOp.observed e.after input) (fp : Footprint v .p256) :
    ∃ t, Advances (returnBoundary initial) 306 initial t ∧
      P256.Proofs.SecretKeyFromBytes.Scalar.ComparedState initial t input ∧ SecretAt v 306 0x101ba0 := by
  obtain ⟨_, _, run⟩ := Proof.Crypto.secretKeyFromBytes.1 initial input machine valid
  obtain ⟨_, _, src⟩ := keyCursorAtCall .secretKey input (by decide) v rc ep call machine valid fp run
  obtain ⟨u, path, decoded, pc⟩ := secret_decoded v rc ep call entry machine valid obs fp
  have limbs := secret_range_limbs_at_depth v rc ep call machine valid fp src pc path decoded
  have compared := secret_compare_order v rc ep call machine valid fp src limbs
  obtain ⟨t, toCompare, stateT⟩ := P256.Proofs.SecretKeyFromBytes.Scalar.scalar_range_exact valid machine.1 machine.2 decoded
  exact ⟨t,path.trans toCompare,stateT,compared⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
