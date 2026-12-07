import ProvableZdr.Gate.Proof.Sub.CatalogFrames.Kept

/-! # wait4 (row 61) keeps the `.kept` frame

`Wait4.execute` reaps a zombie child or blocks; every kernel update on the way keeps the
tables (`Kept .kept`). The catalog runs it under `growingStacks`. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

set_option maxHeartbeats 8000000 in
theorem kept_wait4 raw : Walk.Act (Kept .kept) (Wait4.execute raw) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

theorem frame_61 : HandlerFrame 61 (fun raw => growingStacks (Wait4.execute raw)) :=
  handlerFrame_of_kept fun _ => kept_growing (kept_wait4 _)

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
