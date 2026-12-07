import ProvableZdr.Gate.Proof.Machine.HistoryInduction

/-! # The seal and the footprint frame at every reached state (after the induction)

The forms of the seal (`sealed_reached_*`) and the footprint frame (`footprintFrameReached*`) that
take the source facts from `Invariant.sourceFacts`, and PID 1's `mmap` arguments from the archived
history facts (`reached_machineInv`, `Pid1Phase.prior_transfers`, `Invariant.prefixMachineInv`).
They need `Machine/Invariant.lean`, so they live here, after the induction. The carried forms
(`sealed_source*`, `footprintProjections`, `privateMmaps`, `handlerAlive`) take the source facts as
arguments and import nothing of `Machine/Invariant.lean`, so the main step may call them. -/

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- The seal at every state reached under the invariant (after the induction). -/
theorem sealed_reached_of (handlers : CatalogHandlerFrames) (mem : MemoryInodes) (cpu : CpuInodes)
    (rows : SealedFileRows) : ∀ {h s w}, Invariant installed h s w → FilePagesSealed s.external :=
  fun inv => sealed_source handlers mem cpu rows inv inv.sourceFacts

/-- The seal at every reached state from the raw handler frames, the kernel memory facts and the
file-changing rows. -/
theorem sealed_reached_cpu (handlers : CatalogHandlerFrames) (mem : MemoryInodes)
    (rows : SealedFileRows) : ∀ {h s w}, Invariant installed h s w → FilePagesSealed s.external :=
  sealed_reached_of handlers mem cpuInodes rows

/-- The seal at every reached state, after the induction (`Invariant.sourceFacts`). -/
theorem sealed_reached_final (handlers : CatalogHandlerFrames) (rows : SealedFileRows) :
    ∀ {h s w}, Invariant installed h s w → FilePagesSealed s.external :=
  sealed_reached_cpu handlers Handlers.memoryInodes rows

/-- **The footprint frame at a reached source**, from the catalog rows. -/
theorem footprintFrameReached (rows : RowFrames) : FootprintFrameReached :=
  fun inv step sealed free _ => footprintProjections rows inv inv.sourceFacts step sealed free

end ProvableZdr.Gate.Proof.Quiet
