import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.CredentialHistory
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.CredentialPacket
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.IdMaps
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.SetresAlone

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls

theorem setresStopped (kind : Setresid.Kind) : Stopped (ChildTrack.setresNumber kind) := by
  refine setresStopped_of_ready kind ?_ (fun inv src call turn nr => setresAlone inv src call turn nr)
  intro h s w tid inv src call _
  have known : KnownIds call.task.credentials := by
    by_cases parent : tid = pid1
    · subst tid
      rw [Sub.KfFields.Pid1Credentials.of_prefix inv src.prefixMachine call]
      exact knownIds_init
    · exact knownIds_at_pending inv src parent call
  obtain ⟨uidMap,gidMap⟩ := idMaps inv src
  exact ⟨uidMap,gidMap,by simp [Capabilities.setuid,known.uid],
    by simp [Capabilities.setgid,known.gid],known.saved⟩

theorem setresuidStopped : Stopped 117 := setresStopped .user

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
