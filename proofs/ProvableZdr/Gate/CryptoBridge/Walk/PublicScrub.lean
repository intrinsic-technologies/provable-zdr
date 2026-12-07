import ProvableZdr.Gate.CryptoBridge.Walk.PublicOutputCopy
import P256.Proofs.PublicKeyWrapper.Finish.Tail.ZeroRun

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Proofs.Program P256.Proofs.PublicKeyWrapper
attribute [local instance] bodyBindings

/-- Four zero stores and four load/store pairs scrub the wrapper's temporary scalar. -/
theorem publicScrub (point : PublicPointRows) (serializer : SerializerRows)
    {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (entry : e.after.RIP.toNat = publicOp.entry) (machine : MachineReady initial)
    (valid : publicOp.valid initial input) (obs : publicOp.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    ∃ j t, Advances (returnBoundary initial) j initial t ∧ Finish.Copied initial t input 0x102078 ∧ PublicAt v j 0x102078 := by
  have key : (operation .publicKey).2.image ≠ .aesGcm := by decide
  have raw := valid.choose_spec
  obtain ⟨j,s,path,copied,base⟩ := publicOutputCopy point serializer v rc ep call entry machine valid obs fp src
  obtain ⟨t,twelve,post⟩ := Finish.Tail.zero_run_exact (Finish.pre_of_call raw copied.bytes.1) copied
    (outer_boundary raw machine.2 machine.1)
  have pages : (Stack.region initial Wrapper.publicKey.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables :=
    fun a hit tab => call_stack_avoids raw a hit (.inr tab)
  have p0 : StackPush.Located table _ _ _ _ _ _ j GuardOp.live 0x10202b 344 :=
    ⟨base.paired,fun here => by
      have same := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
      rw [same]
      exact ⟨copied.rip,copied.rsp⟩⟩
  have p1 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x10202b,8,.sib 4 none 0 .none,64,.move (.imm 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p0
    (displacement := 0) (offset := 344) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p2 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x102033,9,.sib 4 none 0 (.d8 8),64,.move (.imm 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p1
    (displacement := 8) (offset := 336) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p3 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x10203c,9,.sib 4 none 0 (.d8 16),64,.move (.imm 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p2
    (displacement := 16) (offset := 328) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p4 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x102045,9,.sib 4 none 0 (.d8 24),64,.move (.imm 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p3
    (displacement := 24) (offset := 320) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p5 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    ⟨0x10204e,4,.sib 4 none 0 .none,64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) p4
    (displacement := 0) (offset := 344) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have p6 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x102052,5,.sib 4 none 0 (.d8 104),64,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p5
    (displacement := 104) (offset := 240) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p7 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    ⟨0x102057,5,.sib 4 none 0 (.d8 8),64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) p6
    (displacement := 8) (offset := 336) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have p8 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x10205c,5,.sib 4 none 0 (.d8 112),64,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p7
    (displacement := 112) (offset := 232) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p9 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    ⟨0x102061,5,.sib 4 none 0 (.d8 16),64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) p8
    (displacement := 16) (offset := 328) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have p10 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x102066,5,.sib 4 none 0 (.d8 120),64,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p9
    (displacement := 120) (offset := 224) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p11 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    ⟨0x10206b,5,.sib 4 none 0 (.d8 24),64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) p10
    (displacement := 24) (offset := 320) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have p12 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x102070,8,.sib 4 none 0 (.d32 128),64,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p11
    (displacement := 128) (offset := 216) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  exact ⟨j+12,t,path.trans twelve,post,⟨p12.paired,fun here => (p12.position here).1⟩⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
