import ProvableZdr.Gate.Proof.Sub.CatalogFrames.Pipes

/-! # The pipe table across rows 8 (`lseek`) and 41 (`socket`) -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

set_option maxHeartbeats 8000000 in
theorem pe_lseek a : Walk.Act PipesEq (Files.Lseek.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
/-- lean-x86: the socket create is `Socket.Create.execute`. -/
theorem pe_socket a : Walk.Act PipesEq (Socket.Create.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
