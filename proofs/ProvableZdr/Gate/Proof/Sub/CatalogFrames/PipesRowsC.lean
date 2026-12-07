import ProvableZdr.Gate.Proof.Sub.CatalogFrames.Pipes

/-! # The pipe table across the process, time and signal rows -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

set_option maxHeartbeats 8000000 in
theorem pe_pause : Walk.Act PipesEq (Pause.execute) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem pe_setresid k r : Walk.Act PipesEq (Setresid.execute k r) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem pe_archPrctl o a : Walk.Act PipesEq (ArchPrctl.execute o a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem pe_setTidAddress t : Walk.Act PipesEq (SetTidAddress.execute t) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem pe_clockGettime a : Walk.Act PipesEq (Time.ClockGettime.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem pe_nanosleep a : Walk.Act PipesEq (Time.Nanosleep.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem pe_getrandom a : Walk.Act PipesEq (Getrandom.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
