import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Accepted
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Rejected

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1.Wrapper
attribute [local instance] bodyBindings

/-- Either result of the concrete public-key decoder returns to the outer
caller. Invalid coordinates return through the eight-instruction rejection
path, while accepted coordinates pass through the serializer and output copy. -/
theorem sec1_finish_decoder {h e ret state initial input f g n m tick s t} (serializer : SerializerRows)
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (machine : MachineReady initial) (valid : sec1Op.valid initial input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (decoder : DecoderEntry initial s input (returnBoundary initial))
    (result : CalleeResult s t (returnBoundary initial) 80 3680) (path : Advances (returnBoundary initial) tick initial t)
    (base : Sec1At v tick (returnBoundary s).rip (fun _ => False))
    (decoded : P256.Proofs.Sec1.PublicKeyResultAt t (s.regValue .rdi) (P256.Spec.Points.decodePublicKey input)) :
    ∃ fuel, Sec1Returned v fuel := by
  cases model : P256.Spec.Points.decodePublicKey input with
  | none =>
    rw [model] at decoded
    exact ⟨_,sec1_reject v rc ep call machine valid fp src decoder result path base decoded⟩
  | some point =>
    obtain ⟨x,y,rfl⟩ := P256.Proofs.Sec1.decodePublicKey_some_affine model
    rw [model] at decoded
    exact sec1_accept serializer v rc ep call machine valid fp src decoder result path base model decoded

end ProvableZdr.Gate.CryptoBridge.P256Body
