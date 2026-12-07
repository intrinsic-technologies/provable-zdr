import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Steps

namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

macro "point_keeps " target:num : tactic => `(tactic| (
  refine ⟨_,rfl,fun _ => ⟨of_decide_eq_true rfl,of_decide_eq_true rfl,?_⟩⟩
  first
  | exact fun _ => ⟨of_decide_eq_true rfl,of_decide_eq_true rfl⟩
  | intro h
    exact False.elim ((show ¬ needsRight $target by decide) h)))

macro "point_register " target:num : tactic => `(tactic|
  apply WorkSegment.cons (mid := $target) (WorkStep.reg (by check_register_row)) (by point_keeps $target))

macro "point_left " x:term ", " off:num ", " target:num : tactic => `(tactic|
  apply WorkSegment.cons (mid := $target) (WorkStep.left $x
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl $off (by decide) (fun _ => rfl)) (by point_keeps $target))

macro "point_right " x:term ", " off:num ", " target:num : tactic => `(tactic|
  apply WorkSegment.cons (mid := $target) (WorkStep.right $x
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl (by decide) $off (by decide) (fun _ => rfl)) (by point_keeps $target))

macro "point_stack_load " x:term ", " off:num ", " target:num : tactic => `(tactic|
  apply WorkSegment.cons (mid := $target) (WorkStep.loadStack $x
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl $off (by decide) (fun _ => rfl)) (by point_keeps $target))

macro "point_stack_store " x:term ", " off:num ", " target:num : tactic => `(tactic|
  apply WorkSegment.cons (mid := $target) (WorkStep.saveStack $x
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl rfl $off (by decide) (fun _ => rfl)) (by point_keeps $target))

macro "point_output " x:term ", " off:num ", " target:num : tactic => `(tactic|
  apply WorkSegment.cons (mid := $target) (WorkStep.output $x
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl rfl $off (by decide) (fun _ => rfl)) (by point_keeps $target))

end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
