import ProvableZdr.Gate.Proof.Sub.HandlerWalks.RetryNumbersCore
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitKinds
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.Close

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts

/-- Neither close nor kill can park its caller. In particular a retry cannot have inherited
one of these entries from an earlier launch or cleanup edge. -/
theorem close_kill_not_blocked {h s w t en wait n} (number : n = (3 : BitVec 64) ∨ n = 62)
    (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s) (hidden : ChildStepHiddenParentFrame)
    (inv : Invariant installed h s w) (found : s.external.task? pid1 = some t)
    (phase : t.phase = .blocked en wait) (nr : Engine.syscallNumber en.context = n) : False :=
  close_kill_not_blocked_when (BlockedQ.ofInv @machine hidden) number inv ⟨w, inv⟩ found phase nr

/-- Of the six post-fork numbers, only scalar read, wait4 and clock_nanosleep can retry. -/
theorem retry_numbers {h s w d u es c} (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (hidden : ChildStepHiddenParentFrame) (inv : Invariant installed h s w) (_mi : MachineInv s)
    (call : (Edge.mk s d u es).call = some c) (who : c.tid = pid1) (numbers : c.nr ∈ [0,3,57,61,62,230]) :
    ∀ tid a, d = .resume tid a → c.nr ∈ [0,61,230] :=
  retry_numbers_when (BlockedQ.ofInv @machine hidden) inv ⟨w, inv⟩ call who numbers

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
