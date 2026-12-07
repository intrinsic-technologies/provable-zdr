import ProvableZdr.Gate.Proof.Machine.Quiet.SealedCpu
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.MemoryInodes

/-! # The seal at the source of every edge

`FilePagesSealed` at every state reached under the invariant, from the raw handler frames and the
sealing lemmas of the handlers that may change the files (`write`, `open`, `mmap`, `writev`). The
CPU fact (`cpuInodes`), the kernel memory fact (`Handlers.memoryInodes`), PID 1's `mmap` site and the
machine invariant are discharged. The after-induction forms (`sealed_reached_final`) are in
`SealedAfterInduction.lean`. -/

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The seal at the source of every edge, as a carried fact: no `reached_machineInv`, so the main
step may call it with its source facts. -/
theorem sealed_source_final (handlers : CatalogHandlerFrames) (rows : SealedFileRows) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) : FilePagesSealed s.external :=
  sealed_source_cpu handlers Handlers.memoryInodes rows inv src

end ProvableZdr.Gate.Proof.Quiet
