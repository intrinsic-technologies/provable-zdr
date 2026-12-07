import ProvableZdr.Gate.Proof.Sub.KfFields.File7Sealed
import ProvableZdr.Gate.Proof.Machine.Quiet.SealedFinal
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealRows

/-! # `Fields.File7` across a resume, from the source facts

The retry walk keeps inode 7's tree, the writer limits and PID 1's space; only the tail bytes
need the file-page seal at the source (`file7_resume_of_sealed`). The seal is the carried
`Quiet.sealed_source_final`, the mapping owner is the `modelOwned` source fact. -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- `Files.File7` after a resume, from the source facts and the catalog's handler frames. -/
theorem file7_resume_of_source (handlers : Quiet.CatalogHandlerFrames) {h s w u es tid answers}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.resume tid answers) = .next u es) : Files.File7 u.external :=
  file7_resume_of_sealed inv src.machine src.extra.modelOwned
    (Quiet.sealed_source_final handlers Quiet.Handlers.sealedFileRows inv src) step

end ProvableZdr.Gate.Proof.Sub.KfFields
