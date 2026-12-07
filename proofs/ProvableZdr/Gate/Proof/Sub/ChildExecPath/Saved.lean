import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Pending
import ProvableZdr.Gate.Proof.Machine.Extra.ChildRegionIssue
import ProvableZdr.Gate.Proof.Machine.Extra.ChildNetwork
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Extra Extra.ChildTrack

/-- Observations that belong to the saved physical exec entry. -/
def SavedPath (s : KernelState) (tid : Tid) : Prop :=
  taskBytes s tid pathAddress (pathBytes ++ [0]) ∧
  ∃ call : KernelData.PendingSyscall s.external tid, (Engine.syscallArguments call.entry.context).arg1.toNat = pathAddress

theorem SavedPath.address {s tid} (held : SavedPath s tid) (call : KernelData.PendingSyscall s.external tid) :
    (Engine.syscallArguments call.entry.context).arg1.toNat = pathAddress := by
  obtain ⟨_,prior,addr⟩ := held
  obtain ⟨_,atPrior,ph⟩ := pendingSyscall_lookup prior
  obtain ⟨_,atCall,tag⟩ := pendingSyscall_lookup call
  have equal := congrArg Task.phase (Option.some.inj (atCall.symm.trans atPrior))
  exact Task.Phase.syscall.inj (tag.symm.trans (equal.trans ph)) ▸ addr

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
