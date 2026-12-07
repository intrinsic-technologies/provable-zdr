import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocketReply
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocketRetry

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- On an accepted reply or retry while PID 1 is parked, its descriptor keeps the
connected socket alive and the socket retains its original remote address. -/
theorem parkedSessionPeer : ParkedSessionPeer := by
  apply parkedSessionPeer_of_present
  intro h s w d u es ctx inv src which step shown _ ch live
  rcases which with ⟨answers,rfl⟩ | ⟨tid,answers,rfl⟩
  · exact ParkedSocket.reply inv src step shown live
  · exact ParkedSocket.retry src step live

end ProvableZdr.Gate.Proof.Sub.ParkedPid1
