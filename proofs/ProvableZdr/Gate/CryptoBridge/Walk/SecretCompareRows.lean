import ProvableZdr.Gate.CryptoBridge.Walk.StackRegisterBlock
import ProvableZdr.Gate.CryptoBridge.Walk.StackSubtract
import ProvableZdr.Gate.CryptoBridge.Walk.SecretRangeLoads

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program
attribute [local instance] bodyBindings

private abbrev dead : StatusFlag → Prop := fun _ => False

private abbrev inStack {e : Edge} {initial} (v : EntryView e.after initial) (tick : Nat) (pc : BitVec 64)
    (flags : StatusFlag → Prop) :=
  StackPush.Located table (Wrapper.secretKey.writeFootprint (CryptoImage.p256.output e.after)
    (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v)
    e.after tick flags pc 216

local macro "check_dead_row" : tactic =>
  `(tactic| exact RegisterEffect.deadRow rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => of_decide_eq_true rfl) rfl)
local macro "dead_step_to " addr:term : tactic =>
  `(tactic| apply RegisterEffect.DeadBlock.cons (next := $addr) (by check_dead_row))

private theorem lowBorrow : RegisterEffect.DeadBlock table 6 0x101b01 0x101b1b := by
  dead_step_to 0x101b0b
  dead_step_to 0x101b0e
  dead_step_to 0x101b11
  dead_step_to 0x101b14
  dead_step_to 0x101b17
  exact .last (by check_dead_row)

private theorem clearBorrow : RegisterEffect.DeadBlock table 3 0x101b1f 0x101b26 := by
  dead_step_to 0x101b22
  dead_step_to 0x101b24
  exact .last (by check_dead_row)

private theorem secondBorrow : RegisterEffect.DeadBlock table 8 0x101b2a 0x101b4b := by
  dead_step_to 0x101b2e
  dead_step_to 0x101b38
  dead_step_to 0x101b3b
  dead_step_to 0x101b3e
  dead_step_to 0x101b41
  dead_step_to 0x101b44
  dead_step_to 0x101b47
  exact .last (by check_dead_row)

private theorem thirdBorrow : RegisterEffect.DeadBlock table 7 0x101b53 0x101b6a := by
  dead_step_to 0x101b56
  dead_step_to 0x101b5a
  dead_step_to 0x101b5d
  dead_step_to 0x101b60
  dead_step_to 0x101b63
  dead_step_to 0x101b66
  exact .last (by check_dead_row)

private theorem highBorrow : RegisterEffect.DeadBlock table 8 0x101b72 0x101b93 := by
  dead_step_to 0x101b76
  dead_step_to 0x101b79
  dead_step_to 0x101b7c
  dead_step_to 0x101b86
  dead_step_to 0x101b89
  dead_step_to 0x101b8c
  dead_step_to 0x101b8f
  exact .last (by check_dead_row)

private abbrev saveBorrow (pc : BitVec 64) (reg : BitVec 5) : ScalarStore :=
  ⟨pc,4,.sib 4 none 0 .none,64,.move (.reg reg)⟩

section
variable {h e ret state initial input f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : secretOp.valid initial input) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp src in
private theorem storeBorrow {pc reg tick} (base : inStack v tick pc dead)
    (row : (saveBorrow pc reg).Registered table) (kept : RegisterEffect.PreservesStack table pc) :
    inStack v (tick+1) (pc+4) dead := by
  have key : (operation .secretKey).2.image ≠ .aesGcm := by decide
  have pos : SecretAt v tick pc dead := ⟨base.paired,fun here => (base.position here).1⟩
  apply RegisterEffect.AtPC.withStack src base _ kept
  apply RegisterEffect.AtPC.stackMoveAtReached key v rc ep call machine valid fp src (saveBorrow pc reg) pos
    row rfl rfl (offset := 216) _ _ (by decide) (by decide)
  · intro r p k here
    have slot : (saveBorrow pc reg).addr r = stackPtr r := BitVec.add_zero _
    exact slot.trans (base.position here).2
  · obtain ⟨_,raw⟩ := valid
    exact fun a hit inTable => call_stack_avoids raw a hit (.inr inTable)

include v rc ep call machine valid fp src in
/-- Compare the four decoded limbs with the curve order. Every temporary
borrow goes to the same eight-byte slot at current RSP. -/
theorem secret_compare_order {tick} (base : inStack v tick 0x101b01 GuardOp.live) :
    SecretAt v (tick+42) 0x101ba0 := by
  have key : (operation .secretKey).2.image ≠ .aesGcm := by decide
  have row0 := RegisterEffect.DeadBlock.run (tick := tick+0) key v rc ep call machine valid fp src lowBorrow base
  have row6 := storeBorrow v rc ep call machine valid fp src (reg := 1) row0
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have row7 := RegisterEffect.DeadBlock.run (tick := tick+7) key v rc ep call machine valid fp src clearBorrow row6
  have row10 := StackSubtract.atDepth (pc := 0x101b26) (dst := 2) key v rc ep call machine valid fp src row7
    (StackRow.register rfl rfl rfl) (by decide) (by decide)
  have row11 := RegisterEffect.DeadBlock.run (tick := tick+11) key v rc ep call machine valid fp src secondBorrow row10
  have row19 := storeBorrow v rc ep call machine valid fp src (reg := 2) row11
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have row20 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    ⟨0x101b4f,4,.sib 4 none 0 .none,64,2⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) row19
    (displacement := 0) (offset := 216) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have row21 := RegisterEffect.DeadBlock.run (tick := tick+21) key v rc ep call machine valid fp src thirdBorrow row20
  have row28 := storeBorrow v rc ep call machine valid fp src (reg := 6) row21
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have row29 := StackSubtract.atDepth (pc := 0x101b6e) (dst := 1) key v rc ep call machine valid fp src row28
    (StackRow.register rfl rfl rfl) (by decide) (by decide)
  have row30 := RegisterEffect.DeadBlock.run (tick := tick+30) key v rc ep call machine valid fp src highBorrow row29
  have row38 := storeBorrow v rc ep call machine valid fp src (reg := 6) row30
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have row39 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    ⟨0x101b97,4,.sib 4 none 0 .none,8,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) row38
    (displacement := 0) (offset := 216) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have loaded : SecretAt v (tick+40) 0x101b9b dead := ⟨row39.paired,fun here => (row39.position here).1⟩
  have bit : SecretAt v (tick+41) 0x101b9d := loaded.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  exact bit.step key v rc ep call machine valid fp src (action := .keep) (by check_register_row) (fun _ h => h)

end
end ProvableZdr.Gate.CryptoBridge.P256Body
