import P256.Proofs.Ecdh.Interface
import ProvableZdr.Gate.CryptoBridge.Walk.NestedStack
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.NestedStack

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program.Routines P256.Proofs.Program
attribute [local instance] bodyBindings

/-- A DH interior call pushes into its verified 3464-byte reserve after allocating the 2056-byte frame. -/
theorem ecdh_dh_push {h e ret outer initial args f g n m before tick s t live pc target value}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before outer)
    (call : CryptoCall .p256 e ret) (machine : MachineReady initial) (valid : ecdhOp.valid initial args)
    (fp : Footprint v .p256) (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (enter : Advances (returnBoundary initial) before initial s) (past : before ≤ tick)
    (pre : P256.Proofs.Ecdh.Pre s (returnBoundary initial)) (start : stackPtr s = stackPtr initial-512)
    (path : Advances (returnBoundary initial) tick initial t) (state : P256.Proofs.Ecdh.Frame s t)
    (row : StackPush.Registered table pc target value) (base : EcdhAt v tick pc live) :
    EcdhAt v (tick+1) target live := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  exact (StackPush.pushWithin key v rc ep call machine valid fp cursor enter pre.stack
    (fun a hit bad => pre.avoids _ (by simp) a hit (.inr bad))
    (fun _ hit => nestedStackInsideEntry .ecdh v (stackOfValid .ecdh valid) (depth := 512) start (by decide) (by decide) hit)
    base (depth := 2056) (fun here => (show _root_.Crypto.RawPrefix (returnBoundary initial) initial tick
      (fun r => stackPtr r = stackPtr s-2056) from ⟨t,path,state.rsp⟩).atState here.rawAdvances.1)
    row past (by decide) (by decide)).1

end ProvableZdr.Gate.CryptoBridge.P256Body
