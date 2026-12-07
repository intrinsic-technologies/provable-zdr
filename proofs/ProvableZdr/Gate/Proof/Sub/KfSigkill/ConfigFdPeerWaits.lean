import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdPeerResume
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdPeerConnect
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdPeerPipe
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdSocketCalls
import ProvableZdr.Gate.Proof.Machine.ProcessResume

namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- A retry, interrupt or signal-only wake of a reached wait can reblock on the same
socket, but every surviving connected socket keeps its original peer. -/
theorem waitPeerRows : WaitPeerRows := by
  intro tid t entry w op c mid out gate chosen ready only ran
  have io {op : SysM Outcome} (keep : ∀ id peer, PeerIO.Action id peer op)
      (run : op.run c = .ok (out,mid)) : ConnectedSurvivors c.kernel mid.kernel :=
    fun id peer old _ => (keep id peer ⟨old,ready,only⟩ run).1
  cases w <;> try exact False.elim gate
  case pause =>
    cases chosen <;> rename_i eq <;> cases eq <;> cases ran <;> exact connected_of_sockets rfl
  case sleep =>
    obtain ⟨_, _, frame⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.ProcessResume
      ProvableZdr.Gate.Proof.Procs.sleep_body) chosen ran
    have sockets {k u : KernelData} (f : Procs.MemoryFrame k u) : u.sockets = k.sockets := by cases f; rfl
    exact connected_of_sockets (sockets frame)
  case child =>
    cases chosen with
    | signal eq => cases eq
    | interrupt eq => cases eq; cases ran; exact connected_of_sockets rfl
    | retry eq =>
      cases eq
      apply connected_of_sockets
      exact (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdSocketCalls
        ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.SocketTableFrame.waitScan) _ _ _ false rfl ran
  case pipeRead | pipeReadv =>
    cases chosen with
    | signal eq => cases eq
    | interrupt eq =>
      cases eq
      apply io _ ran
      intro id peer
      unfold Pipe.interruptRead
      repeat' first | with_reducible apply PeerIO.getPipe | with_reducible apply PeerIO.pipeOf | peer_io_walk
    | retry eq => cases eq; exact io (fun _ _ => PeerIO.pipeRead _ _ _) ran
  case pipeWrite | pipeWritev =>
    cases chosen with
    | signal eq => cases eq
    | interrupt eq =>
      cases eq
      apply io _ ran
      intro id peer
      unfold Pipe.interruptWrite
      repeat' first | with_reducible apply PeerIO.getPipe | with_reducible apply PeerIO.pipeOf
                    | with_reducible apply PeerIO.notifyWrite | peer_io_walk
    | retry eq => cases eq; exact io (fun _ _ => PeerIO.pipeWrite _ _ _ _) ran
  case socket sw =>
    cases sw <;> try exact False.elim gate
    rename_i wait
    cases wait <;> cases chosen <;> rename_i eq <;> cases eq <;>
      first | exact PeerConnect.connect _ _ ready only ran | exact VsockTransfer.resumeTransfer _ _ _ ready only ran

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
