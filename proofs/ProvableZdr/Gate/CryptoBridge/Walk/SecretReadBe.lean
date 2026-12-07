import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeSaves
import ProvableZdr.Gate.CryptoBridge.Walk.SecretDecodeSetup
import P256.Proofs.SecretKeyFromBytes.Scalar.Decode

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Spec.Program.Routines P256.Proofs.SecretKeyFromBytes.Scalar
attribute [local instance] bodyBindings

def secretDecoderPushSites : List StackPush.Site :=
  ⟨0x101ae0, 0x119090, .imm 0x101ae5⟩ :: readBeSaves

/-- One decoder CALL followed by the pushes of RBP, R15, R14, R13, R12 and RBX. -/
theorem secretDecoderPushes : StackPush.Sequence table secretDecoderPushSites 0x101ae0 0x11909a :=
  .cons (StackPush.register rfl rfl rfl) readBeSaveRows

private theorem decoderPushStart {h e ret state initial input}
    (v : EntryView e.after initial) (reached : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = secretOp.entry) (machine : MachineReady initial)
    (valid : secretOp.valid initial input) (obs : secretOp.observed e.after input) (fp : Footprint v .p256) :
    StackPush.Located table (Wrapper.secretKey.writeFootprint (CryptoImage.p256.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after 47 GuardOp.live 0x101ae0 216 := by
  obtain ⟨_, finish, at37, _, ten, state, _⟩ := secret_decoder_at_47 machine valid
  have at47 := at37.trans ten
  refine ⟨secret_decode_setup v reached ep call entry machine valid obs fp, ?_⟩
  intro r p k here
  cases Option.some.inj (here.rawAdvances.1.symm.trans at47)
  exact ⟨state.rip, state.rsp⟩

theorem secret_read_be_saves {h e ret state initial input}
    (v : EntryView e.after initial) (reached : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = secretOp.entry) (machine : MachineReady initial)
    (valid : secretOp.valid initial input) (obs : secretOp.observed e.after input) (fp : Footprint v .p256) :
    StackPush.Located table (Wrapper.secretKey.writeFootprint (CryptoImage.p256.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after 54 GuardOp.live 0x11909a 272 := by
  obtain ⟨_, _, run⟩ := Proof.Crypto.secretKeyFromBytes.1 initial input machine valid
  obtain ⟨_, _, src⟩ := keyCursorAtCall .secretKey input (by decide) v reached ep call machine valid fp run
  apply StackPush.Sequence.run (w := .secretKey) (by decide) v reached ep call machine valid fp src
    secretDecoderPushes (tick := 47) (depth := 216)
    (decoderPushStart v reached ep call entry machine valid obs fp) _ (by decide) (by decide)
  obtain ⟨_, raw⟩ := valid
  exact fun a mem page => P256.Proofs.Program.call_stack_avoids raw a mem (.inr page)

end ProvableZdr.Gate.CryptoBridge.P256Body
