import ProvableZdr.Gate.Proof.EngineProjection.FilePosition
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.CatalogFull
import ProvableZdr.Gate.Proof.Machine.Quiet.FootprintReached
import ProvableZdr.Gate.Proof.Machine.Quiet.SealedFinal
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealRows

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
open Spec Spec.Gate LinuxUser

/-- A reply whose catalog row protects open descriptions inherits the source bound. -/
theorem keptReply {h s w answers u es tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (kept : (Quiet.footprint (Engine.syscallNumber call.entry.context).toNat).openFiles = false)
    (old : Bounded s.external.openFiles) : Bounded u.external.openFiles := by
  intro key f inode row target
  obtain ⟨current,_,_⟩ := pendingSyscall_lookup call
  have fp : (Quiet.edgeFootprint ⟨s,.reply answers,u,es⟩).openFiles = false := by
    simpa [Quiet.edgeFootprint,Edge.call,current,pending] using kept
  have handlers := Sub.CatalogFrames.catalogHandlerFrames
  have sealed := Quiet.sealed_source_final handlers Quiet.Handlers.sealedFileRows inv src
  have same := (Quiet.replyProjections (.of_handlers handlers) inv src step sealed src.machine.pid1.noKvm).2.2 fp
  rw [same] at row
  exact old row target

end ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
