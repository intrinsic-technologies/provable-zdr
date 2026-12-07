import ProvableZdr.Gate.Proof.Sub.Kept.SlotCallsIssue
import ProvableZdr.Gate.Census.Prov.WordMemory

/-! # The output-pointer spill at the output read

`gate_phase` stores `%r15 = 0x5510f1` at `0x4038a3` into its frame slot `RSP + 0x1c8 = 0x447b98`.
The PID-1 table carries the word (`sealWord`) at every position of `sealSpillSites`, which
contains the output read's load at `0x405753`. `outputSpill` reads it off the selected-row clause
of the source facts. -/

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census Census.Prov

theorem reached_405753 : ReleasePC.reached 0x405753 = true := by decide +kernel

theorem seal_405753 : (0x405753 : Nat) ∈ sealSpillSites := by decide +kernel

/-- `OutputSpill` (`Sub.Kept.SlotCalls`): at `0x405753` the spill holds the output pointer. -/
theorem outputSpill : Sub.Kept.SlotCalls.OutputSpill := by
  intro h s w _ src on pc
  have ip : (ThreadContext.capture s).RIP.toNat = 0x405753 := by
    change s.RIP.toNat = 0x405753
    rw [pc]; rfl
  have facts : HoldsAt gateTable h s (ThreadContext.capture s) :=
    src.extra.pid1Frames.2.2.2.2.1 on (by simp [gateTable, ip, reached_405753])
  have word := sealWord_of_table (by rw [ip]; exact seal_405753) facts
  exact WordAt.memLoad_eq (addr := 0x447b98) (val := 0x5510f1) on word

end ProvableZdr.Gate.Proof.Pid1Prov
