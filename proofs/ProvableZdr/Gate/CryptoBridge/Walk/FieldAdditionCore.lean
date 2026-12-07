import ProvableZdr.Gate.CryptoBridge.Walk.FieldAdditionSteps

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs
attribute [local instance] bodyBindings

local macro "add_keep" : tactic => `(tactic|
  exact ⟨_,rfl,fun _ => ⟨of_decide_eq_true rfl,of_decide_eq_true rfl⟩⟩)
local macro "add_gpr" : tactic => `(tactic| first
  | exact FieldAddStep.reg (act := .keep) (by check_register_row) (fun _ h => h)
  | apply FieldAddStep.reg (act := .write fieldCarry) _ (fun _ h => h)
    apply RegisterEffect.register rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ (fun _ => rfl) rfl
    intro r
    exact ⟨_,rfl,by intro f h; change f = .CF at h; subst f; rfl⟩)

/-- Sixty-four release rows from the carry at the end of the sum through the last output store. -/
theorem fieldAdditionCore : FieldAddBlock 64 0x113e30 0x113f15 := by
  apply FieldAddBlock.cons (middle := 0x113e34) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e37) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e3b) (FieldAddStep.carry (act := .keep) (setccR8Effect 0x113e37 4 6)
      (StackRow.register rfl rfl rfl) (fun _ h => h) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e3e) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e42) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e46) (FieldAddStep.save (src := 1) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e49) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e4c) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e4e) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e52) (FieldAddStep.sub (dst := 1) (ArithmeticLoad.register rfl rfl rfl rfl)) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e56) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e5a) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e64) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e67) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e6a) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e6d) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e71) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e75) (FieldAddStep.save (src := 8) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e78) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e7b) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e7f) (FieldAddStep.sub (dst := 8) (ArithmeticLoad.register rfl rfl rfl rfl)) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e83) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e86) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e89) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e8c) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e90) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e94) (FieldAddStep.save (src := 11) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e97) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e9a) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113e9e) (FieldAddStep.sub (dst := 11) (ArithmeticLoad.register rfl rfl rfl rfl)) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113ea2) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113ea6) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113eac) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113eaf) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113eb2) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113eb5) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113eb9) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113ebd) (FieldAddStep.save (src := 9) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113ec0) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113ec4) (FieldAddStep.sub (dst := 10) (ArithmeticLoad.register rfl rfl rfl rfl)) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113ec8) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113ecc) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113ed0) (FieldAddStep.carry (act := (.write fieldCarry)) (adcR64Imm8Effect 0x113ecc 10 0x0)
      (StackRow.register rfl rfl rfl) (fun _ h => h) (fun _ _ => rfl) (fun _ _ => ⟨_,rfl,by intro f h; change f = .CF at h; subst f; rfl⟩) (fun _ _ => rfl)) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113ed4) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113ed8) (FieldAddStep.save (src := 10) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113edb) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113edf) (FieldAddStep.load (dst := 6) (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl)) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113ee2) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113ee5) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113ee8) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113eeb) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113eed) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113ef0) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113ef3) (FieldAddStep.carry (act := .keep) (setccR8Effect 0x113ef0 3 3)
      (StackRow.register rfl rfl rfl) (fun _ h => h) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113ef6) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113ef9) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113efd) (FieldAddStep.carry (act := (.write fieldCarry)) (adcR64Imm8Effect 0x113ef9 10 0x0)
      (StackRow.register rfl rfl rfl) (fun _ h => h) (fun _ _ => rfl) (fun _ _ => ⟨_,rfl,by intro f h; change f = .CF at h; subst f; rfl⟩) (fun _ _ => rfl)) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113f00) (FieldAddStep.carry (act := (.write fieldCarry)) (adcR64R64Effect 0x113efd 3 8)
      (StackRow.register rfl rfl rfl) (fun _ h => h) (fun _ _ => rfl) (fun _ _ => ⟨_,rfl,by intro f h; change f = .CF at h; subst f; rfl⟩) (fun _ _ => rfl)) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113f03) (by add_gpr) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113f06) (FieldAddStep.carry (act := (.write fieldCarry)) (adcR64R64Effect 0x113f03 6 11)
      (StackRow.register rfl rfl rfl) (fun _ h => h) (fun _ _ => rfl) (fun _ _ => ⟨_,rfl,by intro f h; change f = .CF at h; subst f; rfl⟩) (fun _ _ => rfl)) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113f09) (FieldAddStep.output ⟨0x113f06,3,.base 7 .none,64,.move (.reg 9)⟩
      (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl rfl 0 (by decide) (fun _ => rfl)) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113f0d) (FieldAddStep.output ⟨0x113f09,4,.base 7 (.d8 8),64,.move (.reg 10)⟩
      (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl rfl 8 (by decide) (fun _ => rfl)) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113f11) (FieldAddStep.output ⟨0x113f0d,4,.base 7 (.d8 16),64,.move (.reg 3)⟩
      (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl rfl 16 (by decide) (fun _ => rfl)) (by add_keep)
  apply FieldAddBlock.cons (middle := 0x113f15) (FieldAddStep.output ⟨0x113f11,4,.base 7 (.d8 24),64,.move (.reg 6)⟩
      (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl rfl 24 (by decide) (fun _ => rfl)) (by add_keep)
  exact .done

end ProvableZdr.Gate.CryptoBridge.P256Body
