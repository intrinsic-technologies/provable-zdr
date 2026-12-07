import P256.Proofs.SecretKeyFromBytes.Scalar.Finish.Prepare
import ProvableZdr.Gate.CryptoBridge.Walk.SecretRangeBranch
import ProvableZdr.Gate.CryptoBridge.Walk.StackOffsetStore

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Proofs.Program P256.Proofs.SecretKeyFromBytes.Scalar
attribute [local instance] bodyBindings

/-- Store the scalar and zero comparison operand into two bounded stack buffers,
then pass their actual addresses and four-limb lengths to the equality helper. -/
theorem secret_prepared {h e ret state initial input}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = secretOp.entry) (machine : MachineReady initial)
    (valid : secretOp.valid initial input) (obs : secretOp.observed e.after input) (fp : Footprint v .p256)
    (range : Arith.uint input < Operations.domain.n) :
    ∃ t, Advances (returnBoundary initial) 326 initial t ∧ Finish.PreparedState initial t (Arith.uint input) ∧
      SecretAt v 326 0x101bf5 := by
  have key : (operation .secretKey).2.image ≠ .aesGcm := by decide
  obtain ⟨_,_,run⟩ := Proof.Crypto.secretKeyFromBytes.1 initial input machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .secretKey input key v rc ep call machine valid fp run
  obtain ⟨b,path,stage,ip,base,limb0,limb1,limb2,limb3⟩ := secret_range_branch v rc ep call entry machine valid obs fp
  rw [if_pos range] at ip base
  have bound : Arith.uint input < 2^256 := Nat.lt_trans range (by decide +kernel)
  obtain ⟨t,twelve,post⟩ := Finish.prepare_exact valid machine.1 machine.2 stage ip bound limb0 limb1 limb2 limb3
  have p0 : StackPush.Located table _ _ _ _ _ _ 314 GuardOp.live 0x101ba9 216 :=
    ⟨base.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
      rw [eq]
      exact ⟨ip,stage.rsp⟩⟩
  have pages : (Prelude.Stack.region initial 560).Avoids P256.Spec.Program.Routines.InPageTables := by
    obtain ⟨_,raw⟩ := valid
    exact fun a hit inTable => call_stack_avoids raw a hit (.inr inTable)
  have p1 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101ba9,5,.sib 4 none 0 (.d8 104),64,.move (.reg 15)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p0
    (displacement := 104) (offset := 112) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p2 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101bae,5,.sib 4 none 0 (.d8 112),64,.move (.reg 12)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p1
    (displacement := 112) (offset := 104) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p3 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101bb3,5,.sib 4 none 0 (.d8 120),64,.move (.reg 13)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p2
    (displacement := 120) (offset := 96) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p4 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101bb8,8,.sib 4 none 0 (.d32 128),64,.move (.reg 5)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p3
    (displacement := 128) (offset := 88) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p5 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101bc0,9,.sib 4 none 0 (.d8 24),64,.move (.imm 0)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p4
    (displacement := 24) (offset := 192) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p6 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101bc9,9,.sib 4 none 0 (.d8 16),64,.move (.imm 0)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p5
    (displacement := 16) (offset := 200) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p7 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101bd2,9,.sib 4 none 0 (.d8 8),64,.move (.imm 0)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p6
    (displacement := 8) (offset := 208) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p8 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101bdb,8,.sib 4 none 0 .none,64,.move (.imm 0)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p7
    (displacement := 0) (offset := 216) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have args : SecretAt v 322 0x101be3 := ⟨p8.paired,fun here => (p8.position here).1⟩
  have di : SecretAt v 323 0x101be8 := args.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have dx : SecretAt v 324 0x101beb := di.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have si : SecretAt v 325 0x101bf0 := dx.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have cx : SecretAt v 326 0x101bf5 := si.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  exact ⟨t,path.trans twelve,post,cx⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
