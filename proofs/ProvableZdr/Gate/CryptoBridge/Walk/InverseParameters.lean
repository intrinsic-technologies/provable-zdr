import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.ImageStackBlock
import ProvableZdr.Gate.CryptoBridge.Walk.NestedSaves
import P256.Proofs.Field.Inverse.Setup.Call

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field.Inverse Sec1
open scoped Sec1.StackBlock
attribute [local instance] bodyBindings

local macro "inverse_word " pc:num " disp " disp:num " addr " addr:num : tactic => `(tactic|
  apply ImageStackBlock.load ⟨$pc,7,.rip $disp,64,0⟩ $addr
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl (fun _ => rfl) (by decide) (by decide +kernel)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)

private theorem parameterRows : ImageStackBlock table 168 880 21 0x11409c 0x114119 := by
  inverse_word 0x11409c disp 0xeee9d addr 0x202f40
  apply ImageStackBlock.stack (n := 1) (next := 0x1140a8) (by
    stack_store ⟨0x1140a3,5,.sib 4 none 0 (.d8 0x40),64,.move (.reg 0)⟩ at 0x40
    exact .stop)
  inverse_word 0x1140a8 disp 0xeee89 addr 0x202f38
  apply ImageStackBlock.stack (n := 1) (next := 0x1140b4) (by
    stack_store ⟨0x1140af,5,.sib 4 none 0 (.d8 0x38),64,.move (.reg 0)⟩ at 0x38
    exact .stop)
  inverse_word 0x1140b4 disp 0xeee75 addr 0x202f30
  apply ImageStackBlock.stack (n := 1) (next := 0x1140c0) (by
    stack_store ⟨0x1140bb,5,.sib 4 none 0 (.d8 0x30),64,.move (.reg 0)⟩ at 0x30
    exact .stop)
  inverse_word 0x1140c0 disp 0xeee61 addr 0x202f28
  apply ImageStackBlock.stack (n := 3) (next := 0x1140da) (by
    stack_store ⟨0x1140c7,5,.sib 4 none 0 (.d8 0x28),64,.move (.reg 0)⟩ at 0x28
    stack_store ⟨0x1140cc,9,.sib 4 none 0 (.d8 0x68),64,.move (.imm 0xffffffffffffffff)⟩ at 0x68
    stack_reg 0x1140da
    exact .stop)
  inverse_word 0x1140da disp 0xeee87 addr 0x202f68
  apply ImageStackBlock.stack (n := 1) (next := 0x1140e6) (by
    stack_store ⟨0x1140e1,5,.sib 4 none 0 (.d8 0x48),64,.move (.reg 0)⟩ at 0x48
    exact .stop)
  inverse_word 0x1140e6 disp 0xeee83 addr 0x202f70
  apply ImageStackBlock.stack (n := 1) (next := 0x1140f2) (by
    stack_store ⟨0x1140ed,5,.sib 4 none 0 (.d8 0x50),64,.move (.reg 0)⟩ at 0x50
    exact .stop)
  inverse_word 0x1140f2 disp 0xeee7f addr 0x202f78
  apply ImageStackBlock.stack (n := 1) (next := 0x1140fe) (by
    stack_store ⟨0x1140f9,5,.sib 4 none 0 (.d8 0x58),64,.move (.reg 0)⟩ at 0x58
    exact .stop)
  inverse_word 0x1140fe disp 0xeee7b addr 0x202f80
  apply ImageStackBlock.stack (n := 4) (next := 0x114119) (by
    stack_store ⟨0x114105,5,.sib 4 none 0 (.d8 0x60),64,.move (.reg 0)⟩ at 0x60
    stack_reg 0x11410d
    stack_reg 0x114112
    stack_reg 0x114119
    exact .stop)
  exact .done

private abbrev inverseSaves : List StackPush.Site := [⟨0x114090,0x114091,.reg 5⟩,⟨0x114091,0x114092,.reg 3⟩]

private theorem inverseSaveRows : StackPush.Sequence table inverseSaves 0x114090 0x114092 := by
  unfold inverseSaves
  repeat' apply StackPush.Sequence.cons (StackPush.register rfl rfl rfl)
  exact .stop

theorem inverseParameters {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick s}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) tick initial s) (pre : Pre s (returnBoundary initial))
    (stack : ∀ a, (Stack.region s 880).Contains a → p256Owned w e a)
    (base : P256At image v tick 0x114090 (fun _ => False)) :
    P256At image v (tick+26) 0x111b70 (fun _ => False) := by
  let key := p256Key image
  have saved := StackPush.Sequence.runWithin key v rc ep call machine valid fp src entered pre.stack
    (fun a ha page => pre.avoids _ (by simp) a ha (.inr page)) stack
    (forWrapper image (fun tbl => StackPush.Sequence tbl inverseSaves 0x114090 0x114092) inverseSaveRows)
    base (depth := 0) (fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans entered); simp)
    (Nat.le_refl _) (by decide) (by decide)
  have alloc : P256At image v (tick+3) 0x114099 (fun _ => False) := saved.1.step key v rc ep call machine valid fp src
    (action := .write (fun _ => False)) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row))
    (fun _ h => h)
  have moved : P256At image v (tick+4) 0x11409c (fun _ => False) := alloc.step key v rc ep call machine valid fp src
    (action := .keep) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row)) (fun _ h => h)
  obtain ⟨a,four,_,_,_,sp,_⟩ := inverse_entry pre
  have copied := ImageStackBlock.run image v rc ep call machine valid fp src entered pre.stack stack
    (pre.avoids _ (by simp)) (by decide) (by decide)
    (forWrapper image (fun tbl => ImageStackBlock tbl 168 880 21 0x11409c 0x114119) parameterRows) (by omega)
    ⟨moved,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans (entered.trans four)); exact sp⟩
  have pushed := StackPush.pushWithin key v rc ep call machine valid fp src entered pre.stack
    (fun a ha page => pre.avoids _ (by simp) a ha (.inr page)) stack copied.atPC (depth := 168) copied.position
    (forWrapper image (fun tbl => StackPush.Registered tbl 0x114119 0x111b70 (.imm 0x11411e)) (StackPush.register rfl rfl rfl))
    (by omega) (by decide) (by decide)
  exact pushed.1

end ProvableZdr.Gate.CryptoBridge.P256Body
