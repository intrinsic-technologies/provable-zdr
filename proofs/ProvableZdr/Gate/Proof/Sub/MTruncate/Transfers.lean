import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept

/-! # Prior transfers from the machine invariant at earlier edges

The crypto operand proofs trace instructions backwards with `PriorTransfers`.
Each step of that history uses only the machine invariant at its source and
earlier sources. These facts are available from the kept-row proof archive.
-/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser CallSetup

theorem priorTransfers_of_machines {h s w} (inv : Invariant installed h s w)
    (machine : ∀ e ∈ h, MachineInv e.before) : PriorTransfers h := by
  cases reach : inv.reached with
  | boot => exact Coverage.transfers_boot
  | @snoc hist src d _ es _ step =>
    let last : Edge := ⟨src, d, s, es⟩
    obtain ⟨v, arch⟩ := inv.prefix hist.length last (by simp [last])
    have prior : Invariant installed hist src v := by simpa [last] using arch
    have earlier : ∀ e ∈ hist, MachineInv e.before :=
      fun e mem => machine e (List.mem_append_left _ mem)
    intro pre e post cut
    exact Census.transfers_step_local Coverage.retTransfer_of_machineStack
      Receive.pid1VisibleKept_closed prior (machine last (by simp [last])) earlier
      (priorTransfers_of_machines prior earlier) step cut
termination_by h.length
decreasing_by
  decreasing_tactic

end ProvableZdr.Gate.Proof.Sub.MTruncate
