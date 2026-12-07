import ProvableZdr.Gate.CryptoBridge.Walk.PublicRangeBranch
import ProvableZdr.Gate.CryptoBridge.Walk.StackOffsetStore
import P256.Proofs.PublicKeyWrapper.Compute.Tag.Prepare

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Proofs.Program P256.Proofs.PublicKeyWrapper
attribute [local instance] bodyBindings

/-- Store the scalar and its zero comparator in caller stack slots, then
place both buffer addresses and both lengths in the equality helper's arguments. -/
theorem publicPrepared {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (entry : e.after.RIP.toNat = publicOp.entry) (machine : MachineReady initial)
    (valid : publicOp.valid initial input) (obs : publicOp.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    ∃ u, Advances (returnBoundary initial) 326 initial u ∧
      Compute.Tag.PreparedState initial u (Arith.uint input) ∧ PublicAt v 326 0x101f49 := by
  have key : (operation .publicKey).2.image ≠ .aesGcm := by decide
  obtain ⟨b,d,compared,path,stage,ip,preserved,base⟩ := publicRangeBranch v rc ep call entry machine valid obs fp src
  have raw := valid.choose_spec
  have bound := ((arguments_iff input).mp raw.argumentsValid).2.2
  obtain ⟨t,twelve,post⟩ := Compute.Tag.prepare_exact raw stage (outer_boundary raw machine.2 machine.1) ip
    (Nat.lt_trans bound (show Operations.domain.n < 2^256 by decide +kernel))
    ((preserved.read (n:=64) (r:=15) (by simp [Compute.Tag.choiceClobbers])).trans compared.limb0)
    ((preserved.read (n:=64) (r:=12) (by simp [Compute.Tag.choiceClobbers])).trans compared.limb1)
    ((preserved.read (n:=64) (r:=13) (by simp [Compute.Tag.choiceClobbers])).trans compared.limb2)
    ((preserved.read (n:=64) (r:=5) (by simp [Compute.Tag.choiceClobbers])).trans compared.limb3)
  have p0 : StackPush.Located table _ _ _ _ _ _ 314 GuardOp.live 0x101f00 344 :=
    ⟨base.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
      rw [eq]
      exact ⟨ip,stage.rsp⟩⟩
  have pages : (Stack.region initial Wrapper.publicKey.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables :=
    fun a hit page => call_stack_avoids raw a hit (.inr page)
  have p1 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101f00,5,.sib 4 none 0 (.d8 72),64,.move (.reg 15)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p0
    (displacement := 72) (offset := 272) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p2 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101f05,5,.sib 4 none 0 (.d8 80),64,.move (.reg 12)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p1
    (displacement := 80) (offset := 264) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p3 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101f0a,5,.sib 4 none 0 (.d8 88),64,.move (.reg 13)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p2
    (displacement := 88) (offset := 256) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p4 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101f0f,5,.sib 4 none 0 (.d8 96),64,.move (.reg 5)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p3
    (displacement := 96) (offset := 248) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p5 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101f14,9,.sib 4 none 0 (.d8 24),64,.move (.imm 0)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p4
    (displacement := 24) (offset := 320) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p6 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101f1d,9,.sib 4 none 0 (.d8 16),64,.move (.imm 0)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p5
    (displacement := 16) (offset := 328) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p7 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101f26,9,.sib 4 none 0 (.d8 8),64,.move (.imm 0)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p6
    (displacement := 8) (offset := 336) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p8 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x101f2f,8,.sib 4 none 0 .none,64,.move (.imm 0)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p7
    (displacement := 0) (offset := 344) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have args : PublicAt v 322 0x101f37 := ⟨p8.paired,fun here => (p8.position here).1⟩
  have di : PublicAt v 323 0x101f3c := args.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have dx : PublicAt v 324 0x101f3f := di.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have si : PublicAt v 325 0x101f44 := dx.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have cx : PublicAt v 326 0x101f49 := si.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  exact ⟨t,path.trans twelve,post,cx⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
