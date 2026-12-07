import ProvableZdr.Gate.Proof.Files.MetadataEdge
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecCwd
import ProvableZdr.Gate.Proof.Machine.Quiet.FootprintReached
import ProvableZdr.Gate.Proof.Machine.Quiet.SealedFinal
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealRows
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.CatalogFull

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate LinuxUser

/-- Row 59 preserves the sealed inode tree and its backing bytes. -/
theorem execInodesOfSource {h s w u es answers tid}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (hit : executed ⟨s,.reply answers,u,es⟩ tid = true) : Files.InodeFrame s.external u.external := by
  obtain ⟨call,pending,number,_,_⟩ := ChildTrack.pending_at_exec src.machine hit
  have sealed := Quiet.sealed_source_final Sub.CatalogFrames.catalogHandlerFrames Quiet.Handlers.sealedFileRows inv src
  apply (Quiet.replyProjections (.of_handlers Sub.CatalogFrames.catalogHandlerFrames) inv src step sealed src.machine.pid1.noKvm).1
  have fp : Quiet.edgeFootprint ⟨s,.reply answers,u,es⟩ = Quiet.footprint (Engine.syscallNumber call.entry.context).toNat := by
    simp [Quiet.edgeFootprint,Edge.call,call.selected,pending]
  rw [fp,number]
  decide

/-- The model file used by the engine seed survives the committed exec. -/
theorem execFilesOfSource {h s w u es answers tid}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (hit : executed ⟨s,.reply answers,u,es⟩ tid = true) : OnlyModelFile ⟨s,.reply answers,u,es⟩ :=
  Quiet.onlyModelFile_of_inodeFrame inv (execInodesOfSource inv src step hit)

/-- Earlier model opens and writes preserve the launch metadata of inode 7.
A committed exec keeps the same metadata table. -/
theorem execModelFeatures {h s w u es answers tid}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (hit : executed ⟨s,.reply answers,u,es⟩ tid = true) : Files.modelFeatures u.external :=
  Files.modelFeatures_of_table
    (Files.model_features_history inv.reached (Files.metadata_edge_of_invariant inv).1)
    (congrArg FileSystem.metadata (execInodesOfSource inv src step hit).tree)

end ProvableZdr.Gate.Proof.Extra.EngineReplay
