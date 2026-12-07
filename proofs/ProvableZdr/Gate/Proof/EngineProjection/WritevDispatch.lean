import ProvableZdr.Gate.Proof.EngineProjection.WritevReplyStop
import ProvableZdr.Gate.Proof.EngineProjection.FileBacked
namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection Extra.EngineReplay
/-- Dispatch writev with the engine's pending address-space bound. -/
theorem writevSafe {h s w i q run joint b req weights loaded past solo answers}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (rec : Recorded h i q run joint) (cur : Current h i q run.tid) (origin : Origin h s b)
    (launch : runqLaunch gateElf b req weights run loaded)
    (prefixSafe : Llama2c.PrefixSafe loaded run.tid soloPorts)
    (matched : ProjectionPrefix run joint loaded run.steps past solo)
    (noExit : ∀ e ∈ past, Ladder.exitStatus? e.events = none) (source : NextSource run past s solo)
    (image : EngineAt s run.tid) (call : KernelData.PendingSyscall s.external run.tid)
    (pending : s.external.pendingSyscall? run.tid = some call)
    (number : Engine.syscallNumber call.entry.context = Syscalls.Files.Writev.number) : Quiet.SafeResult (Engine.step P s (.reply answers)) :=
  writevSafe_of_backed inv src image call pending number
    (ReadDestination.fileRegions_at_pending prefixSafe matched.history.admitted noExit source image call)
    (BackedFileMappings.of_pending image call (pendingFileBacked inv src rec cur origin launch prefixSafe matched noExit source image call pending))
end ProvableZdr.Gate.Proof.EngineProjectionCases
