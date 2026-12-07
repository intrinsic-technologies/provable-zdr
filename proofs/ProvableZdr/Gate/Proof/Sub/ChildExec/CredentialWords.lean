import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Sub.Kept

/-- Check the measured stores and incoming control flow separately for each live span. -/
local macro "check_config_row" : tactic => `(tactic|
  (refine Row.closed_of_live (by decide +kernel) (by decide +kernel) ?_
   conv => lhs; arg 1; simp only [row,engineRow,List.tail_cons]
   kept_spans))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gid_closed : (row 0x400af4 0x400aff 0x44e020).closed = true := by check_config_row

/-- PID 1 passes the release GID 65534 through the measured CONFIG boot store to fork. -/
theorem gid_at_fork : Sub.ChildExecPath.ForkWord 0x44e020 65534 := by
  apply at_fork (addr := 0x44e020) gid_closed (by decide) (by decide)
  intro h s w i u es inv sel pc step
  obtain ⟨eff,ext⟩ := Census.F400980P0.row400af4.step inv.endpoint.refined.machine sel
    (BitVec.eq_of_toNat_eq pc) step
  exact ⟨eff.writes,by unfold Control.selected; rw [ext]; exact sel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem uid_closed : (row 0x400aff 0x400b0a 0x44e028).closed = true := by check_config_row

/-- PID 1 passes the release UID 65534 through the measured CONFIG boot store to fork. -/
theorem uid_at_fork : Sub.ChildExecPath.ForkWord 0x44e028 65534 := by
  apply at_fork (addr := 0x44e028) uid_closed (by decide) (by decide)
  intro h s w i u es inv sel pc step
  obtain ⟨eff,ext⟩ := Census.F400980P0.row400aff.step inv.endpoint.refined.machine sel
    (BitVec.eq_of_toNat_eq pc) step
  exact ⟨eff.writes,by unfold Control.selected; rw [ext]; exact sel⟩

end ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
