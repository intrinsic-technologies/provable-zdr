import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Mmap

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs Extra.EngineReplay

/-- At a live pending syscall of the recorded engine, every file mapping in the
selected joint address space has a backing page. -/
theorem pendingFileBacked {h s w i q run joint b req weights loaded past solo}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (rec : Recorded h i q run joint)
    (cur : Current h i q run.tid) (origin : Origin h s b) (launch : runqLaunch gateElf b req weights run loaded)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts)
    (matched : ProjectionPrefix run joint loaded run.steps past solo)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none) (source : NextSource run past s solo)
    (image : EngineAt s run.tid) (call : KernelData.PendingSyscall s.external run.tid)
    (pending : s.external.pendingSyscall? run.tid = some call) :
    ∀ v m, (LinuxUserProofs.Memory.space s.external).mapping? v = some m → m.pastEnd = false := by
  have ordinary : run.tid.toProcessId ≠ .namespaceInit :=
    fun eq => (Nat.ne_of_gt launch.2.1.child.1) (congrArg ProcessId.val eq)
  exact FileBacked.fromRecord inv src rec cur launch safe matched live source call
    (FileBacked.pendingLayout safe ordinary (FileBacked.mmapLayout launch safe ordinary))

end ProvableZdr.Gate.Proof.EngineProjectionCases
