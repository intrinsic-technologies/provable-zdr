import ProvableZdr.Gate.CryptoBridge.Walk.PublicRangeLoads
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarOrder
import P256.Proofs.PublicKeyWrapper.Compute.Tag.Range

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program
attribute [local instance] bodyBindings

theorem publicCompared {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (entry : e.after.RIP.toNat = publicOp.entry) (machine : MachineReady initial)
    (valid : publicOp.valid initial input) (obs : publicOp.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    ∃ t, Advances (returnBoundary initial) 306 initial t ∧
      P256.Proofs.PublicKeyWrapper.Compute.Tag.ComparedState initial t input ∧ PublicAt v 306 0x101ef3 := by
  obtain ⟨u,path,decoded,_⟩ := publicDecoded v rc ep call entry machine valid obs fp src
  obtain ⟨t,rest,compared⟩ := P256.Proofs.PublicKeyWrapper.Compute.Tag.scalar_range_exact valid.choose_spec decoded
    (outer_boundary valid.choose_spec machine.2 machine.1)
  refine ⟨t,path.trans rest,compared,?_⟩
  exact scalarOrder (w := .publicKey) rfl v rc ep call machine valid fp src (tick := 264)
    (pc := 0x101e54) (depth := 344) (.inr rfl) (publicRangeLoads v rc ep call entry machine valid obs fp src)
    (fun a ha hp => call_stack_avoids valid.choose_spec a ha (.inr hp)) (by decide) (by decide)

end ProvableZdr.Gate.CryptoBridge.P256Body
