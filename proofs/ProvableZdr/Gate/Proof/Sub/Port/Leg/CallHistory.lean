import ProvableZdr.Gate.Proof.Sub.Port.Leg.Core

/-! # The way back from a call's continuation, for ANY direct call leg

`callLeg_activation` (Core) needs a certificate whose boundary is "the frame left the stack".
The weakest one, "the frame is still on the stack" (`FrameOn`), is a certificate for every call
leg: other decisions keep the call stack, and an own step either keeps the frame or removes it.
So `callLeg_history` gives, at any reached state at a call's continuation, the CALL edge, the
activation and the RET, with NO route or region for the activation: legs with system calls inside
and crypto calls are covered. A child may run during the activation only if it is gone by the
return: the landing state needs "no outstanding child" (`clear`). Facts along the activation are
then proved only on the parts that need them (e.g. DOC: after the last NSM ioctl). -/

namespace ProvableZdr.Gate.Proof.Leg
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup CryptoBridge

/-- A decision that is not PID 1's own instruction keeps PID 1's call stack. -/
theorem callStack_other {h : List Edge} {s : KernelState} {d : Decision} {u : KernelState} {es : List Event}
    (other : OtherStep s d) : callStack (h ++ [⟨s, d, u, es⟩]) = callStack h := by
  rw [callStack_snoc]
  have keep : stackChange ⟨s, d, u, es⟩ = .keep := by
    classical
    unfold stackChange
    cases d with
    | run i =>
      dsimp only
      rw [if_neg (fun both => other i rfl both.1)]
    | _ => rfl
  rw [keep]; rfl

end ProvableZdr.Gate.Proof.Leg
