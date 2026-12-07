import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdCalls
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdIssue
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdServing
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdPeerReply
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdPeerWaits
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdPeerIO
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdSocketExec

namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Sub.Kept Sub.Pid1OpenSites

/-- Every reply and every retry in the serving loop preserves the peer of a surviving
socket. The caller can be PID 1 or its child. -/
theorem servingPeers {h s w d u es} (inv : Invariant installed h s w) (src : ReadSrc h s)
    (on : OnRow h s) (step : Engine.step P s d = .next u es)
    (kind : (∃ a, d = .reply a) ∨ ∃ t a, d = .resume t a) : ConnectedSurvivors s.external u.external := by
  rcases kind with ⟨answers,rfl⟩ | ⟨tid,answers,rfl⟩
  · apply connected_reply inv src on step
    intro tid r call _ member execute
    have split : ∀ n ∈ remainingPeerCalls, n ∈ [0,1,19,20] ∨ n = 59 := by decide +kernel
    rcases split _ member with io | exec
    · exact PeerIO.dispatch src.parts.machine call io execute
    · exact SocketExec.dispatch src.parts.machine call (BitVec.eq_of_toNat_eq (y := 59#64) exec) execute
  · exact connected_resume src.parts.machine waitPeerRows step

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
