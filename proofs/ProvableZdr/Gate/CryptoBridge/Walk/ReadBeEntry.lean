import P256.Proofs.ReadBe.Entry
import ProvableZdr.Gate.CryptoBridge.Walk.SecretReadBe
import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeFront
import ProvableZdr.Gate.CryptoBridge.Walk.StackLoad

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.SecretKeyFromBytes.Scalar
attribute [local instance] bodyBindings

private abbrev inside (e : Edge) := Wrapper.secretKey.writeFootprint (CryptoImage.p256.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat
private abbrev atIP {e : Edge} {r} (v : EntryView e.after r) (tick : Nat) (pc : BitVec 64)
    (flags : StatusFlag → Prop := GuardOp.live) :=
  RegisterEffect.AtPC table (inside e) (returnBoundary r) v.watch r (runnerRAM v) e.after tick pc flags

/-- Through both untaken zero branches and the load of the four-limb count.
The carry selected by each CMOV comes from the measured preceding CMP. -/
theorem secret_read_be_loop_entry {h e ret state initial input}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = secretOp.entry) (machine : MachineReady initial)
    (valid : secretOp.valid initial input) (obs : secretOp.observed e.after input) (fp : Footprint v .p256) :
    atIP v 86 0x11914e := by
  obtain ⟨_, _, run⟩ := Proof.Crypto.secretKeyFromBytes.1 initial input machine valid
  obtain ⟨_, _, src⟩ := keyCursorAtCall .secretKey input (by decide) v rc ep call machine valid fp run
  obtain ⟨_, finish, prior, _, ten, decoded, _⟩ := secret_decoder_at_47 machine valid
  obtain ⟨b, one, held, pre, bytes, _⟩ := readBe_entry valid machine.1 machine.2 decoded
  have base : stackPtr b = stackPtr initial - 224 := by
    have push : stackPtr b = stackPtr finish - 8 := held.writes.1
    rw [push,decoded.rsp,BitVec.sub_sub]
    rfl
  have saves := secret_read_be_saves v rc ep call entry machine valid obs fp
  obtain ⟨_,_,_,paired⟩ := readBeFront (w := .secretKey) rfl v rc ep call machine valid fp src
    ((prior.trans ten).trans one) pre bytes ⟨saves.paired,fun here => (saves.position here).1⟩
    (fun _ hit => nestedStackInsideEntry .secretKey v (stackOfValid .secretKey valid) base (by decide) (by decide) hit)
  exact paired

end ProvableZdr.Gate.CryptoBridge.P256Body
