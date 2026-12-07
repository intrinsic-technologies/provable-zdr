import ProvableZdr.Gate.CryptoBridge.Walk.PublicReadBe
import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeFront

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

/-- The public-key wrapper reaches the first of the four decoder limbs. The
loop state, decoder arguments and paired prefix refer to the same call. -/
theorem publicLoopEntry {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = publicOp.entry) (machine : MachineReady initial)
    (valid : publicOp.valid initial input) (obs : publicOp.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    ∃ b t, Advances (returnBoundary initial) 48 initial b ∧ P256.Proofs.PublicKeyWrapper.State initial b 352 ∧
      P256.Proofs.ReadBe.Pre b (returnBoundary initial) ∧ b.regValue .rdi = stackPtr initial - 208 ∧
      b.regValue .rdx = stackPtr initial - 176 ∧ (returnBoundary b).rip = 0x101e2c ∧
      Advances (returnBoundary initial) 38 b t ∧ P256.Proofs.ReadBe.LoopState b t input 0 ∧ PublicAt v 86 0x11914e := by
  obtain ⟨b,path,called,pre,bytes,source,dest,retPC,start⟩ :=
    publicReadBeSaves v rc ep call entry machine valid obs fp src
  obtain ⟨t,delta,head,rows⟩ := readBeFront (w := .publicKey) rfl v rc ep call machine valid fp src
    path pre bytes start (fun _ hit => nestedStackInsideEntry .publicKey v (stackOfValid .publicKey valid)
      called.rsp (by decide) (by decide) hit)
  exact ⟨b,t,path,called,pre,source,dest,retPC,delta,head,rows⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
