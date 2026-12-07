import ProvableZdr.Gate.Proof.Sub.GenModel.StoreFacts
import ProvableZdr.Gate.Proof.Machine.Quiet.TranslatedStores
import ProvableZdr.Gate.Proof.Machine.Quiet.SealedMmaps

/-! # The generated CPU keeps the seal

`CpuInodes` from the generic theorem over the generated step
(`generatedStepRelation`, `saveFpAreaRelation`): `SealedInodes` is reflexive and
transitive, holds across `setTask`, and holds across a translated physical store
(`translatedPhysicalStoreAny`). This module imports `StoreFacts` (large olean), so
only the modules that build `CpuInodes` should import it. -/

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open ProvableZdr.Gate.Proof.Sub.GenModel

theorem storeSealed : LinuxUserProofs.Generated.Store.TranslatedStore SealedInodes :=
  fun tsc _ _ _ _ _ _ _ writing translated _ aligned count value _ ran =>
    translatedPhysicalStoreAny tsc writing translated aligned count value ran

theorem cpuInodes : CpuInodes where
  step := generatedStepRelation SealedInodes.refl (fun _ _ _ => SealedInodes.trans)
    (fun k tid _ _ _ _ _ => SealedInodes.setTask k tid _) storeSealed
  saveFp := saveFpAreaRelation SealedInodes.refl (fun _ _ _ => SealedInodes.trans) storeSealed

/-- The seal at the source of every edge (carried), with the CPU fact discharged. -/
theorem sealed_source_cpu (handlers : CatalogHandlerFrames) (mem : MemoryInodes)
    (rows : SealedFileRows) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    FilePagesSealed s.external :=
  sealed_source handlers mem cpuInodes rows inv src

end ProvableZdr.Gate.Proof.Quiet
