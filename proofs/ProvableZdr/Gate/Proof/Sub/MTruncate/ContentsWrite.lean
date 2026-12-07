import ProvableZdr.Gate.Proof.Sub.MTruncate.ModelContents
import ProvableZdr.Gate.Proof.Sub.MTruncate.WriteSignal
import ProvableZdr.Gate.Proof.Files.MetadataEdge
import ProvableZdr.Gate.Proof.Files.WeightsDispatch

namespace ProvableZdr.Gate.Proof.Sub.MTruncate.ModelContents
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- Only the model writer can change this contents row. Its reply either
keeps the row or writes to the captured pages. -/
theorem writeReply {h s w u answers es c f} (inv : Invariant installed h s w)
    (old : ModelContents s.external.fileSystem)
    (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (file : (Edge.mk s (.reply answers) u es).callFile c = some f) (target : f.target = .file 7) :
    ModelContents u.external.fileSystem := by
  obtain ⟨g, looked, model, fd⟩ := Files.weights_reply_description call ⟨f, file, target⟩
  have active := (Files.actor_of_call call).trans (congrArg some pid)
  obtain ⟨r, dispatch, done_⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step call pid
  rw [nr] at dispatch
  obtain ⟨v, grown, last, returned, growth, body, tree, _, tasks, _⟩ :=
    Files.ModelWrite.model_write_dispatch model fd
      (Files.ModelWrite.size_signal_dropped inv.endpoint.pid1Process inv.endpoint.pid1Quiet active
        (Files.metadata_edge_of_invariant inv).2) dispatch
  have frame := Files.quiet_complete_frame returned (fun t found =>
    inv.endpoint.pid1Quiet.not_pending (by simpa only [KernelData.task?, tasks] using found)) done_
  rw [frame.filesystem, tree]
  have captured : ModelContents grown.fileSystem := growth.frame.1 ▸ old
  rcases body with ⟨_, same, _⟩ | ⟨sp, count, size, pages, _, _, _, _, _, _, written, _⟩
  · exact captured.of_row (congrArg (fun tree => Std.TreeMap.get? tree 7) same)
  · exact (captured.write 7 _ _).of_row (congrArg (fun tree => Std.TreeMap.get? tree 7) written)

end ProvableZdr.Gate.Proof.Sub.MTruncate.ModelContents
