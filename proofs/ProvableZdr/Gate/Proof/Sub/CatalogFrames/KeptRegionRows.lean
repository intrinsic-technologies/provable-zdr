import ProvableZdr.Gate.Proof.Sub.CatalogFrames.KeptRegions

/-! # Rows 10 (`mprotect`), 11 (`munmap`) and 12 (`brk`) keep every table

Footprint `.kept`. Each handler changes only the caller's address space (and, for `brk`, maps
fresh zeroed pages), so each keeps `Kept .kept` by a walk whose kernel updates are the region
leaves of `KeptRegions`: `mprotect`'s permission change and endpoint splits, `munmap`'s removal and
splits, and `brk`'s removal, fresh pages, splits and break move. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

set_option maxHeartbeats 40000000 in
theorem kept_mprotect a : Walk.Act (Kept .kept) (Memory.Mprotect.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 40000000 in
theorem kept_munmap a : Walk.Act (Kept .kept) (Memory.Munmap.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 40000000 in
theorem kept_brk a : Walk.Act (Kept .kept) (Memory.Brk.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

/-! ## The rows -/

theorem frame_10 : HandlerFrame 10 (Handler.returning fun raw =>
    Memory.Mprotect.execute (Memory.Mprotect.Arguments.decode raw)) :=
  handlerFrame_of_kept fun _ => act_returning (kept_mprotect _)

theorem frame_11 : HandlerFrame 11 (Handler.returning fun raw =>
    Memory.Munmap.execute (Memory.Munmap.Arguments.decode raw)) :=
  handlerFrame_of_kept fun _ => act_returning (kept_munmap _)

theorem frame_12 : HandlerFrame 12 (Handler.returning fun raw =>
    Memory.Brk.execute (Memory.Brk.Arguments.decode raw)) :=
  handlerFrame_of_kept fun _ => act_returning (kept_brk _)

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
