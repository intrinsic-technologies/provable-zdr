import ProvableZdr.Gate.Proof.Pid1Prov.Open
import ProvableZdr.Gate.Proof.ScrubProgress
import ProvableZdr.Gate.Census.LiveCryptoDF

/-! # The PID-1 table carried in `pid1Frames`

`Pid1Table h s`: wherever `gateTable` has a row, it holds at each position PID 1 can occupy. It is
the last part of `Pid1Frames` (`Rsp.lean`), and boot and step are in `Table.lean`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census.Prov

namespace Sub.Pid1Stack

/-- The PID-1 table carried by the history induction: wherever `gateTable` has a row, it holds at
each position PID 1 can occupy — its live registers while it is selected, its parked context,
and the issuing `SYSCALL` of its pending, blocked or interrupted call. -/
def Pid1Table (h : List Edge) (s : KernelState) : Prop :=
  (Control.selected s → (gateTable (ThreadContext.capture s).RIP.toNat).isSome →
      HoldsAt gateTable h s (ThreadContext.capture s)) ∧
  ∀ task, s.external.task? pid1 = some task →
    (∀ ctx, task.phase = .parked ctx → (gateTable ctx.RIP.toNat).isSome →
      HoldsAt gateTable h s ctx) ∧
    (∀ entry, (task.phase = .syscall entry ∨ (∃ wait, task.phase = .blocked entry wait) ∨
        ∃ code, task.phase = .interrupted entry code) →
      (gateTable (Pid1Prov.savedIssueContext entry).RIP.toNat).isSome →
      HoldsAt gateTable h s (Pid1Prov.savedIssueContext entry))

end Sub.Pid1Stack
end ProvableZdr.Gate.Proof
