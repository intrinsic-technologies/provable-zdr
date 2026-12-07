import ProvableZdr.Gate.Census.Prov.FixedTable
import ProvableZdr.Gate.Contracts.BootEntry

namespace ProvableZdr.Gate.Proof.Sub.Pid1Sites
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs
open ProvableZdr.Gate.Proof.Census.Prov

set_option maxRecDepth 8192 in
private theorem bootRow : (ReleasePC.reached 0x400000 && !needsSource 0x400000) = true := by
  decide +kernel

/-- Boot starts at the first reached gate instruction, so the fixed census row applies. -/
theorem boot_table_at_first_instruction {b s} (ok : BootOk installed gateElf b)
    (loaded : sBoot installed gateElf b = some s) :
    HoldsAt gateTable [] s (ThreadContext.capture s) := by
  obtain ⟨rip, _⟩ := GateContract.bootEntry ok loaded
  have pc : (ThreadContext.capture s).RIP.toNat = 0x400000 := by
    change s.RIP.toNat = _
    rw [rip]
    rfl
  have row := bootRow
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at row
  exact landing (pc ▸ row.1) (pc ▸ row.2)

end ProvableZdr.Gate.Proof.Sub.Pid1Sites
