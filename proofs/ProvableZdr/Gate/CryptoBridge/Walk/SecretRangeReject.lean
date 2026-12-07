import ProvableZdr.Gate.CryptoBridge.Walk.SecretRangeBranch
import ProvableZdr.Gate.CryptoBridge.Walk.SecretRestore

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec
attribute [local instance] bodyBindings

/-- A scalar at least as large as the curve order takes exactly 323 owned steps
from the measured wrapper entry through its first outer return. -/
theorem secret_out_of_range_return {h e ret state initial input}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = secretOp.entry) (machine : MachineReady initial)
    (valid : secretOp.valid initial input) (obs : secretOp.observed e.after input) (fp : Footprint v .p256)
    (rejected : Operations.domain.n ≤ Arith.uint input) : SecretReturned v 323 := by
  have key : (operation .secretKey).2.image ≠ .aesGcm := by decide
  obtain ⟨_,_,run⟩ := Proof.Crypto.secretKeyFromBytes.1 initial input machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .secretKey input key v rc ep call machine valid fp run
  obtain ⟨b,path,stage,ip,base,_⟩ := secret_range_branch v rc ep call entry machine valid obs fp
  rw [if_neg (Nat.not_lt.mpr rejected)] at ip base
  exact secret_reject v rc ep call machine valid fp src base path
    (P256.Proofs.SecretKeyWrapper.Epilogue.State.of_inline stage.toInlineState) ip

end ProvableZdr.Gate.CryptoBridge.P256Body
