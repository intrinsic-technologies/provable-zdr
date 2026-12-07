import ProvableZdr.Spec.Gate.Statements
import LinuxUserProofs.Process.EngineProjection

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude

def installed : Model := ⟨vsockAPI.get (by decide), nsmAPI.get (by decide), Loader.loadInit⟩
theorem installed_eq : installedModel = some installed := rfl

end ProvableZdr.Gate.Proof
