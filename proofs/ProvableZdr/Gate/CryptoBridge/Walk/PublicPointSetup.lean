import ProvableZdr.Gate.CryptoBridge.Walk.PublicScalar
import P256.Proofs.PublicKeyWrapper.Compute.MovesRun

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Proofs.Program P256.Proofs.PublicKeyWrapper P256.Proofs.SecretKeyFromBytes.Scalar
attribute [local instance] bodyBindings

/-- Reorder the scalar's four words and set up the concrete public-point CALL. -/
theorem publicPointSetup {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (entry : e.after.RIP.toNat = publicOp.entry) (machine : MachineReady initial)
    (valid : publicOp.valid initial input) (obs : publicOp.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    ∃ t, Advances (returnBoundary initial) 398 initial t ∧ State initial t 344 ∧ t.RIP = 0x101fac ∧
      t.regValue .rsi = stackPtr initial-344 ∧ t.regValue .rdi = stackPtr initial-120 ∧
      t.regValue .r15 = stackPtr initial-120 ∧ Nat256At t (stackPtr initial-344) (Arith.uint input) ∧
      PublicAt v 398 0x101fac := by
  have key : (operation .publicKey).2.image ≠ .aesGcm := by decide
  obtain ⟨a,path,stage,ip,scalar,base⟩ := publicScalar v rc ep call entry machine valid obs fp src
  have raw := valid.choose_spec
  have bound := ((arguments_iff input).mp raw.argumentsValid).2.2
  obtain ⟨t,fifteen,post,target,source,dest,saved,words⟩ := Compute.prepare_scalar_exact raw stage
    (outer_boundary raw machine.2 machine.1) ip (Nat.lt_trans bound (show Operations.domain.n < 2^256 by decide +kernel))
    scalar.memLoad_limb
  have p0 : StackPush.Located table _ _ _ _ _ _ 383 GuardOp.live 0x101f60 344 :=
    ⟨base.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
      rw [eq]
      exact ⟨ip,stage.rsp⟩⟩
  have pages : (Prelude.Stack.region initial Wrapper.publicKey.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables :=
    fun a hit page => call_stack_avoids raw a hit (.inr page)
  have p1 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    ⟨0x101f60,5,.sib 4 none 0 (.d8 96),64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) p0
    (displacement := 96) (offset := 248) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have p2 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101f65,8,.sib 4 none 0 (.d32 128),64,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p1
    (displacement := 128) (offset := 216) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p3 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    ⟨0x101f6d,5,.sib 4 none 0 (.d8 88),64,1⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) p2
    (displacement := 88) (offset := 256) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have p4 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101f72,5,.sib 4 none 0 (.d8 120),64,.move (.reg 1)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p3
    (displacement := 120) (offset := 224) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p5 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    ⟨0x101f77,5,.sib 4 none 0 (.d8 72),64,2⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) p4
    (displacement := 72) (offset := 272) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have p6 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    ⟨0x101f7c,5,.sib 4 none 0 (.d8 80),64,6⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) p5
    (displacement := 80) (offset := 264) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have p7 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101f81,5,.sib 4 none 0 (.d8 112),64,.move (.reg 6)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p6
    (displacement := 112) (offset := 232) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p8 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101f86,5,.sib 4 none 0 (.d8 104),64,.move (.reg 2)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p7
    (displacement := 104) (offset := 240) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p9 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101f8b,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p8
    (displacement := 24) (offset := 320) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p10 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101f90,5,.sib 4 none 0 (.d8 16),64,.move (.reg 1)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p9
    (displacement := 16) (offset := 328) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p11 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101f95,5,.sib 4 none 0 (.d8 8),64,.move (.reg 6)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p10
    (displacement := 8) (offset := 336) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p12 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101f9a,4,.sib 4 none 0 .none,64,.move (.reg 2)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p11
    (displacement := 0) (offset := 344) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have atLea : PublicAt v 395 0x101f9e := ⟨p12.paired,fun here => (p12.position here).1⟩
  have held : PublicAt v 396 0x101fa6 := atLea.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have srcSet : PublicAt v 397 0x101fa9 := held.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have atCall : PublicAt v 398 0x101fac := srcSet.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  exact ⟨t,path.trans fifteen,post,target,source,dest,saved,words,atCall⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
