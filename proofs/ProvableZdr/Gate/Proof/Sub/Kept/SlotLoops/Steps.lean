import ProvableZdr.Gate.Proof.Sub.Kept.BodyLength
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.StepsCore

/-! # Predecessor facts at a reachable state -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift CallSetup Census

theorem prev_step {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    {prev cur : Nat} (ip : s.RIP.toNat = cur) (ok : PrevOK (prev, cur) = true)
    {E : KernelState → KernelState → Prop} (stepE : OwnStep prev E) :
    ∃ pre e0 post w0, h = pre ++ e0 :: post ∧ Control.selected e0.before ∧
      e0.before.RIP.toNat = prev ∧ Invariant installed pre e0.before w0 ∧ E e0.before e0.after ∧
      Machine.ThreadContext.capture s = Machine.ThreadContext.capture e0.after :=
  prev_step_src inv inv.sourceFacts active ip ok stepE

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
