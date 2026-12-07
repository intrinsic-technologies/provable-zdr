import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Double.PointBlock
import P256.Proofs.Projective.Double.Steps

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Projective.Double Sec1
open scoped StackBlock
attribute [local instance] bodyBindings

inductive SpanRows (off n stop : Nat) : Prop where
  | frame (rows : StackBlock table 728 1016 n (BitVec.ofNat 64 off) (BitVec.ofNat 64 stop))
  | point (external : off ∈ pointSpans) (rows : PointBlock n (BitVec.ofNat 64 off) (BitVec.ofNat 64 stop))

macro "point_frame " target:num " using " check:tactic : tactic => `(tactic| (
  apply PointBlock.cons (mid := $target) (PointStep.frame (by $check; exact .stop))
    ⟨_,rfl,fun _ => ⟨of_decide_eq_true rfl,of_decide_eq_true rfl⟩⟩))

macro "point_read " x:term " at " off:num " to " target:num : tactic => `(tactic| (
  apply PointBlock.cons (mid := $target) (PointStep.read $x (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl)
    rfl $off (by decide) (fun _ => rfl)) ⟨_,rfl,fun _ => ⟨of_decide_eq_true rfl,of_decide_eq_true rfl⟩⟩))

macro "point_write " x:term " at " off:num " to " target:num : tactic => `(tactic| (
  apply PointBlock.cons (mid := $target) (PointStep.write $x (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl rfl $off (by decide) (fun _ => rfl)) ⟨_,rfl,fun _ => ⟨of_decide_eq_true rfl,of_decide_eq_true rfl⟩⟩))

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
