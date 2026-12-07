import ProvableZdr.Gate.Proof.Machine.Quiet.SealedBoot
import ProvableZdr.Gate.Proof.Machine.Carried

/-! # Sealed file pages at the source of every edge

`sealed_carried` supplies `FilePagesSealed` as a carried fact (`SourceFacts.carriedEdges`):
`sealed_boot` at boot, then one accepted edge at a time (`SealedStep`), from the source invariant,
the source facts and the `permitted` clause of the edge's archived facts. It reads no target
`MachineInv` and no `reached_machineInv`, so it can be called inside the main step. -/

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- One accepted edge keeps the seal, from the source invariant, the source facts and the
`permitted` clause of the edge. -/
def SealedStep : Prop :=
  ∀ {h s w d u es}, Invariant installed h s w → SourceFacts h s → Engine.step P s d = .next u es →
    (∀ c, (Edge.mk s d u es).call = some c → permittedCall installed ⟨s,d,u,es⟩ c) →
    FilePagesSealed s.external → FilePagesSealed u.external

/-- The seal at the source of every edge, as a carried fact. -/
theorem sealed_carried (step : SealedStep) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : FilePagesSealed s.external :=
  SourceFacts.carriedEdges (X := fun _ s => FilePagesSealed s.external)
    (fun _ loaded => sealed_boot loaded)
    (fun inv src sealed accepted facts => step inv src accepted facts.permitted sealed) inv src

end ProvableZdr.Gate.Proof.Quiet
