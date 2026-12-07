import ProvableZdr.Gate.CryptoBridge.Walk.StackOffsetStore
import ProvableZdr.Gate.CryptoBridge.Walk.SecretPrepared
import P256.Proofs.SecretKeyWrapper.Epilogue.State

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.SecretKeyWrapper
attribute [local instance] bodyBindings

/-- Pair the four zero stores and their four load/store copies on the successful
wrapper path. Every addressed byte lies in the original 560-byte stack budget. -/
theorem secret_scrub {h e ret state initial input f g n m tick t}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : secretOp.valid initial input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : SecretAt v tick 0x101c45) (path : Advances (returnBoundary initial) tick initial t)
    (st : Epilogue.State initial t) (ip : t.RIP = 0x101c45) : SecretAt v (tick+12) 0x101c9b := by
  have key : (operation .secretKey).2.image ≠ .aesGcm := by decide
  have p0 : StackPush.Located table _ _ _ _ _ _ tick GuardOp.live 0x101c45 216 :=
    ⟨base.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
      rw [eq]
      exact ⟨ip,st.rsp⟩⟩
  have pages : (Prelude.Stack.region initial 560).Avoids P256.Spec.Program.Routines.InPageTables := by
    obtain ⟨_,raw⟩ := valid
    exact fun a hit inTable => call_stack_avoids raw a hit (.inr inTable)
  have p1 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101c45,8,.sib 4 none 0 .none,64,.move (.imm 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p0
    (displacement := 0) (offset := 216) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p2 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101c4d,9,.sib 4 none 0 (.d8 40),64,.move (.imm 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p1
    (displacement := 40) (offset := 176) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p3 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101c56,9,.sib 4 none 0 (.d8 104),64,.move (.imm 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p2
    (displacement := 104) (offset := 112) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p4 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101c5f,9,.sib 4 none 0 (.d8 72),64,.move (.imm 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p3
    (displacement := 72) (offset := 144) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p5 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    ⟨0x101c68,4,.sib 4 none 0 .none,64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) p4
    (displacement := 0) (offset := 216) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have p6 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101c6c,8,.sib 4 none 0 (.d32 160),64,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p5
    (displacement := 160) (offset := 56) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p7 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    ⟨0x101c74,5,.sib 4 none 0 (.d8 40),64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) p6
    (displacement := 40) (offset := 176) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have p8 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101c79,8,.sib 4 none 0 (.d32 152),64,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p7
    (displacement := 152) (offset := 64) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p9 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    ⟨0x101c81,5,.sib 4 none 0 (.d8 104),64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) p8
    (displacement := 104) (offset := 112) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have p10 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101c86,8,.sib 4 none 0 (.d32 144),64,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p9
    (displacement := 144) (offset := 72) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p11 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    ⟨0x101c8e,5,.sib 4 none 0 (.d8 72),64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) p10
    (displacement := 72) (offset := 144) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have p12 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101c93,8,.sib 4 none 0 (.d32 136),64,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p11
    (displacement := 136) (offset := 80) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  exact ⟨p12.paired,fun here => (p12.position here).1⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
