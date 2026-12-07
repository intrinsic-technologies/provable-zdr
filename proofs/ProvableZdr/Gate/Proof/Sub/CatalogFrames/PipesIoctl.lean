import ProvableZdr.Gate.Proof.Sub.CatalogFrames.KvmReads

/-! # The pipe table across row 16 (`ioctl`) -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

set_option maxHeartbeats 40000000 in
theorem pe_ioctl a : Walk.Act PipesEq (Ioctl.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
