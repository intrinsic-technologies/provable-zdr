import ProvableZdr.Gate.CryptoBridge.Walk.PublicDecoderSetup
import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeSaves
import P256.Proofs.PublicKeyWrapper.Compute.Tag.Decode

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.PublicKeyWrapper
attribute [local instance] bodyBindings

/-- Enter the public wrapper's ReadBe invocation and execute all six saves on
both RAM backends and Linux. The entry RAM carries the same scalar bytes and
return word as the raw algorithm proof. -/
theorem publicReadBeSaves {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = publicOp.entry) (machine : MachineReady initial)
    (valid : publicOp.valid initial input) (obs : publicOp.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    ∃ b, Advances (returnBoundary initial) 48 initial b ∧ State initial b 352 ∧
      P256.Proofs.ReadBe.Pre b (returnBoundary initial) ∧ (registerRegion b .rdi 32).HasBytes b.external input ∧
      b.regValue .rdi = stackPtr initial - 208 ∧ b.regValue .rdx = stackPtr initial - 176 ∧
      (returnBoundary b).rip = 0x101e2c ∧ PublicAt v 54 0x11909a := by
  have key : (operation .publicKey).2.image ≠ .aesGcm := by decide
  obtain ⟨a,path,ready,atCall⟩ := publicDecoderSetup v rc ep call entry machine valid obs fp src
  have raw := valid.choose_spec
  obtain ⟨b,one,stateB,pre,bytes,source,dest,retPC⟩ :=
    Compute.Tag.readBe_entry raw (outer_boundary raw machine.2 machine.1) ready
  have located : StackPush.Located table _ _ _ _ _ _ 47 GuardOp.live 0x101e27 344 :=
    ⟨atCall.paired,fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans path)
      exact ⟨ready.rip,ready.rsp⟩⟩
  have pages : (Stack.region initial Wrapper.publicKey.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables :=
    fun a mem page => call_stack_avoids raw a mem (.inr page)
  have pushed := located.push key v rc ep call machine valid fp src (target := 0x119090) (value := .imm 0x101e2c)
    (StackPush.register rfl rfl rfl) pages (by decide) (by decide)
  have saved := StackPush.Sequence.run key v rc ep call machine valid fp src readBeSaveRows pushed pages (by decide) (by decide)
  exact ⟨b,path.trans one,stateB,pre,bytes,source,dest,retPC,saved.paired,fun here => (saved.position here).1⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
