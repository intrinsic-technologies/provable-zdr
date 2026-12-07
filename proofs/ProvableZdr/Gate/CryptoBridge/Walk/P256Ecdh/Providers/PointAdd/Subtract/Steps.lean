import ProvableZdr.Gate.CryptoBridge.Walk.FieldAdditionSteps
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Subtract.Access

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field
attribute [local instance] bodyBindings

private abbrev subScratch (pc : BitVec 64) (dst : BitVec 5) : ScalarLoad :=
  ⟨pc,4,.sib 4 none 0 .none,64,dst⟩

section
variable {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m enter s}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) enter initial s) (pre : BinaryFieldPre s (returnBoundary initial) 0x113f20 24)
    (inside : ∀ a, (registerRegion s .rdi 32).Contains a ∨ (Stack.region s 24).Contains a → p256Owned w e a)

include rc ep call machine valid fp src path pre inside in
theorem subStep {tick pc target} (step : FieldAddStep pc target) (past : enter ≤ tick)
    (base : P256At image v tick pc fieldCarry) (orig : SubAddresses image v s tick) :
    P256At image v (tick+1) target fieldCarry := by
  let key := p256Key image
  have stack : ∀ a, (Stack.region s 24).Contains a → p256Owned w e a := fun a h => inside a (.inr h)
  cases step with
  | reg row supplies =>
    exact base.step key v rc ep call machine valid fp src
      (forWrapper image (fun b => RegisterEffect.Registered b _ _ _) row) supplies
  | carry eff row supplies ip flags writes =>
    exact base.carryStep key v rc ep call machine valid fp src eff _
      (forWrapper image (fun b => StackRow.Matched b _ _ _ _ _) row) rfl supplies ip flags writes
  | save row =>
    apply RegisterEffect.AtPC.storeCalleeSlot key v rc ep call machine valid fp src path past pre.stack stack _
      (forWrapper image (fun b => ScalarStore.Registered b _) row) rfl base _
      (pre.avoids _ (by simp)) (offset := 24) (by decide) (by show 64/8 ≤ 24+8; decide) (by show 0 < 64/8; decide)
    intro r p k here
    exact (BitVec.add_zero (stackPtr r)).trans (orig.values here).1
  | @sub pc dst row =>
    apply ArithmeticLoad.step key v rc ep call machine valid fp src
      (forWrapper image (fun b => ArithmeticLoad.Registered b _ .sub) row) (by decide) base
    intro r p k here
    have operand := calleeSlotOperand v fp src (keyResidentAtEntry w v rc ep call fp) here path past pre.stack stack
      (offset := 24) (size := 8) (by decide) (by decide)
    have addr : (subScratch pc dst).addr r = stackPtr s - 24 :=
      (BitVec.add_zero (stackPtr r)).trans (orig.values here).1
    rw [addr]
    exact operand
  | load row =>
    apply RegisterEffect.AtPC.loadCalleeSlot key v rc ep call machine valid fp src path past pre.stack stack _
      (forWrapper image (fun b => ScalarLoad.Registered b _) row) base _ (offset := 24) (by decide) (by show 64/8 ≤ 24+8; decide)
    intro r p k here
    exact (BitVec.add_zero (stackPtr r)).trans (orig.values here).1
  | output x row mv wide off fits addr =>
    exact subOutputStore image v rc ep call machine valid fp src path past pre orig
      (fun a h => inside a (.inl h)) x row mv wide off fits addr base

include rc ep call machine valid fp src path pre inside in
theorem subBlock {tick len pc stop} (block : FieldAddBlock len pc stop) (past : enter ≤ tick)
    (base : P256At image v tick pc fieldCarry) (orig : SubAddresses image v s tick) :
    P256At image v (tick+len) stop fieldCarry ∧ SubAddresses image v s (tick+len) := by
  induction block generalizing tick with
  | done => exact ⟨base,orig⟩
  | cons one kept _ tail =>
    have mid := subStep image v rc ep call machine valid fp src path pre inside one past base orig
    simpa only [Nat.add_succ, Nat.succ_add] using tail (Nat.le_succ_of_le past) mid (orig.next src base mid kept)

end
end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
