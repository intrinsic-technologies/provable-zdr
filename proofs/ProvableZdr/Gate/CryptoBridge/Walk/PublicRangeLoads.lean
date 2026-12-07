import ProvableZdr.Gate.CryptoBridge.Walk.PublicDecoderReturn
import P256.Proofs.PublicKeyWrapper.Compute.Tag.Status

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.PublicKeyWrapper
attribute [local instance] bodyBindings

/-- After ReadBe succeeds, the public wrapper loads all four returned limbs
from its frame and reaches the comparison against the P-256 group order. -/
theorem publicRangeLoads {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = publicOp.entry) (machine : MachineReady initial)
    (valid : publicOp.valid initial input) (obs : publicOp.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    StackPush.Located table (p256Owned .publicKey e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after 264 GuardOp.live 0x101e54 344 := by
  have key : (operation .publicKey).2.image ≠ .aesGcm := by decide
  obtain ⟨u,path,decoded,base⟩ := publicDecoded v rc ep call entry machine valid obs fp src
  obtain ⟨a,checked,_,ip,agree⟩ := Compute.Tag.scalar_status
    (readyToStep decoded.machine decoded.bindingsSupported) decoded.loaded decoded.rip decoded.status
    (outer_boundary valid.choose_spec machine.2 machine.1)
  have cmp : PublicAt v 259 0x101e2e := base.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have accepted : PublicAt v 260 0x101e34 := cmp.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 5) 6 0x260) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl)
    ⟨a,path.trans checked,ip⟩
  have acceptedAt : StackPush.Located table _ _ _ _ _ _ 260 GuardOp.live 0x101e34 344 :=
    ⟨accepted.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (path.trans checked)))
      rw [eq]
      exact ⟨ip,(agree.read (n := 64) (r := 4) (by simp)).trans decoded.rsp⟩⟩
  have first := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    ⟨0x101e34,8,.sib 4 none 0 (.d32 168),64,15⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) acceptedAt
    (displacement := 168) (offset := 176) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have second := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    ⟨0x101e3c,8,.sib 4 none 0 (.d32 176),64,12⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) first
    (displacement := 176) (offset := 168) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have third := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    ⟨0x101e44,8,.sib 4 none 0 (.d32 184),64,13⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) second
    (displacement := 184) (offset := 160) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have fourth := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    ⟨0x101e4c,8,.sib 4 none 0 (.d32 192),64,5⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) third
    (displacement := 192) (offset := 152) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  exact fourth

end ProvableZdr.Gate.CryptoBridge.P256Body
