import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.PremiseTypes
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecRead

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

theorem fresh_credentials {v : ExecRead} {raw tid ip sp u} (holds : v.Holds raw tid ip sp u) :
    v.fresh.credentials = execCredentials v.task.credentials := by
  rw [holds.fresh]
  rfl

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
