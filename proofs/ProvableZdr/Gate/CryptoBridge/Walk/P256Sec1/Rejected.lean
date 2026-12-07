import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Tag
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Restore
import P256.Proofs.Sec1.Wrapper.DecoderReturn

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Sec1.Wrapper
attribute [local instance] bodyBindings

/-- A rejected decoder result takes the eight-instruction error exit,
including the first return to the caller. -/
theorem sec1_reject {h e ret state initial input f g n m tick s t}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (machine : MachineReady initial) (valid : sec1Op.valid initial input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (decoder : DecoderEntry initial s input (returnBoundary initial))
    (result : CalleeResult s t (returnBoundary initial) 80 3680) (path : Advances (returnBoundary initial) tick initial t)
    (base : Sec1At v tick (returnBoundary s).rip (fun _ => False))
    (tag : memLoad t.external (s.regValue .rdi) 64 = 1) : Sec1Returned v (tick+8) := by
  have stateT := decoder_return_state (stackOfValid .sec1 valid) decoder result
  rw [decoder.destination] at tag
  rw [decoder.decoderReturn] at base
  obtain ⟨u,toU,stU,ipU,atU⟩ := sec1_tag_branch (flag := false) v rc ep call machine valid fp src base path stateT
    tag (result.rip.trans decoder.decoderReturn)
  exact sec1_restore v rc ep call machine valid fp src atU toU stU ipU

end ProvableZdr.Gate.CryptoBridge.P256Body
