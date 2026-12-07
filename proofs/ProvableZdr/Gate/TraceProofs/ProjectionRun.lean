import ProvableZdr.Gate.TraceProofs.ProjectionWalk
import ProvableZdr.Gate.TraceProofs.CompletedRuns
import ProvableZdr.Gate.TraceProofs.GeneratedSyscall

/-! Replay an accepted child instruction up to Linux's distinct trap dispatch. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Machine LinuxUserProofs.Generated LinuxUserProofs.EngineProjection

/-- The two nontrapping outcomes carry the state the following child decision reads. -/
inductive RunSuccess (tid : Tid) (left right : PipeId) (facts : KernelData → KernelData → Prop)
    (j s : KernelState) : Prop where
  | user (entry : ProfileEntry tid left right ⟨false,false,true⟩ facts j s)
  | syscall (saved : SyscallEntry) (joint : (j.external.task? tid).map Task.phase = some (.syscall saved))
      (solo : (s.external.task? tid).map Task.phase = some (.syscall saved))
      (related : Rel (ChildExternal tid left right facts) Flags.none j s)

end ProvableZdr.Gate.FrameProofs
