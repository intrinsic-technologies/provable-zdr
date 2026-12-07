import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeLoop
import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeFinish
import P256.Proofs.SecretKeyFromBytes.Scalar.Decode

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.SecretKeyFromBytes.Scalar
attribute [local instance] bodyBindings

/-- Return from the measured big-endian decoder after consuming all four
limbs. The decoded scalar and the physical prefix use the same selected RAM. -/
theorem secret_decoded {h e ret state initial input}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = secretOp.entry) (machine : MachineReady initial)
    (valid : secretOp.valid initial input) (obs : secretOp.observed e.after input) (fp : Footprint v .p256) :
    ∃ u, Advances (returnBoundary initial) 258 initial u ∧ DecodedState initial u input ∧ SecretAt v 258 0x101ae5 := by
  obtain ⟨_, _, run⟩ := Proof.Crypto.secretKeyFromBytes.1 initial input machine valid
  obtain ⟨_, _, src⟩ := keyCursorAtCall .secretKey input (by decide) v rc ep call machine valid fp run
  obtain ⟨_, a, prior, inline, ten, stateA, _⟩ := secret_decoder_at_47 machine valid
  obtain ⟨b, one, held, pre, bytes, inputPtr, out⟩ := readBe_entry valid machine.1 machine.2 stateA
  obtain ⟨t, _, toHead, before⟩ := P256.Proofs.ReadBe.entry_with_checkpoints pre bytes
  have entrySP : stackPtr b = stackPtr initial - 224 := by
    have eq : stackPtr b = stackPtr a - 8 := held.writes.1
    rw [eq, stateA.rsp, BitVec.sub_sub]
    rfl
  have path := ((prior.trans ten).trans one).trans toHead
  have head := secret_read_be_loop_entry v rc ep call entry machine valid obs fp
  obtain ⟨last, limbs, afterLimbs, paired⟩ := readBe_loop v rc ep call machine valid fp src
    head path pre entrySP inputPtr out before
  obtain ⟨u, restored, result, doneRows⟩ := readBe_finish v rc ep call machine valid fp src
    paired (path.trans limbs) pre entrySP (callEffect_stack held).1 afterLimbs ⟨_,toHead.trans limbs⟩
  have full : Advances (returnBoundary initial) 258 initial u := (path.trans limbs).trans restored
  exact ⟨u, full, decoded_after_return valid stateA held result ⟨_,full⟩ inline.inputBytes.1,doneRows⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
