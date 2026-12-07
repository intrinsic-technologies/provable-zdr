import ProvableZdr.Gate.Proof.EngineProjection.ReadvReplyStop
import ProvableZdr.Gate.Proof.EngineProjection.FileBacked
namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection Extra.EngineReplay
/-- Dispatch the vector read using the recorded checkpoint end and pending VM mapping facts. -/
theorem readvSafe {h s w i q run joint b req weights loaded past solo answers}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (rec : Recorded h i q run joint) (cur : Current h i q run.tid) (origin : Origin h s b)
    (launch : runqLaunch gateElf b req weights run loaded)
    (prefixSafe : Llama2c.PrefixSafe loaded run.tid soloPorts)
    (matched : ProjectionPrefix run joint loaded run.steps past solo)
    (noExit : ∀ e ∈ past, Ladder.exitStatus? e.events = none) (source : NextSource run past s solo)
    (image : EngineAt s run.tid) (call : KernelData.PendingSyscall s.external run.tid)
    (pending : s.external.pendingSyscall? run.tid = some call)
    (number : Engine.syscallNumber call.entry.context = Syscalls.Files.Readv.number) : Quiet.SafeResult (Engine.step P s (.reply answers)) :=
  readvSafe_of_backed inv src image prefixSafe matched.history.admitted noExit source call pending number
    (Sub.KfFields.archiveEnd_of_source inv src image rfl rec cur origin launch)
    (BackedFileMappings.of_pending image call (pendingFileBacked inv src rec cur origin launch prefixSafe matched noExit source image call pending))
end ProvableZdr.Gate.Proof.EngineProjectionCases
