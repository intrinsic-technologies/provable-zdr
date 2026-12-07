import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsWordRows

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.CredentialConfig
open Sub.Kept

/-- Check the measured stores and incoming control flow separately for each live span. -/
local macro "check_config_row" : tactic => `(tactic|
  (refine Row.closed_of_live (by decide +kernel) (by decide +kernel) ?_
   conv => lhs; arg 1; simp only [row,engineRow,List.tail_cons]
   kept_spans))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gid_closed : (row 0x400af4 0x400aff 0x44e020).closed = true := by check_config_row

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.CredentialConfig
