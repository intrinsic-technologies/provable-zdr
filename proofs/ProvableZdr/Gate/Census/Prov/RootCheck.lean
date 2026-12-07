import ProvableZdr.Gate.Census.Prov.RootStack

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser CallSetup

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem checkedRootRows : RootRows := by unfold RootRows; decide +kernel

set_option maxRecDepth 8192 in
theorem checkedRootContinuations : RootContinuations := by unfold RootContinuations; decide +kernel

end ProvableZdr.Gate.Proof.Census.Prov
