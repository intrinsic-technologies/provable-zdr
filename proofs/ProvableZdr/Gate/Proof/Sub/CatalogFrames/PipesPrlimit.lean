import ProvableZdr.Gate.Proof.Sub.CatalogFrames.Pipes

/-! # The pipe table across row 302 (`prlimit64`) -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

set_option maxHeartbeats 40000000 in
theorem pe_prlimit64 a : Walk.Act PipesEq (Prlimit64.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
