import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdServing
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ReadEndsWindow
import ProvableZdr.Gate.Proof.Sub.ChildFit.Calm
import ProvableZdr.Gate.Proof.Sub.ReadParts.MachineBssRel
import ProvableZdr.Gate.Proof.Files.SocketClose

namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Sub.Kept Sub.Pid1OpenSites

/-- An existing connected socket that survives the handler has the same remote endpoint.
The receive and send queues may change, and the handler may release other sockets. -/
def ConnectedSurvivors (k u : KernelData) : Prop :=
  ∀ id peer, ReadParts.PeerAt k id peer → (u.socket? id).isSome = true → ReadParts.PeerAt u id peer

theorem connected_of_survivors {k u} (rows : Files.SocketSurvivors k u) : ConnectedSurvivors k u := by
  rintro id peer ⟨sock, q, prior, proto⟩ exists_
  obtain ⟨after, found⟩ := Option.isSome_iff_exists.mp exists_
  obtain rfl := Option.some.inj (prior.symm.trans (rows id after found))
  exact ⟨_, q, found, proto⟩

theorem connected_of_sockets {k u : KernelData} (same : u.sockets = k.sockets) : ConnectedSurvivors k u :=
  connected_of_survivors (fun id sock found => by simpa only [KernelData.socket?, same] using found)

theorem ConnectedSurvivors.finish {k m u} (rows : ConnectedSurvivors k m)
    (same : u.sockets = m.sockets) : ConnectedSurvivors k u := by
  simpa only [ConnectedSurvivors, ReadParts.PeerAt, KernelData.socket?, same] using rows

theorem peer_of_connected {s u ch} (files : Extra.KernelStop.usableFiles u.external)
    (row : ConnectedSurvivors s.external u.external) (held : SessionFile u ch) : PeerKept s u ch := by
  obtain ⟨opened, present, target⟩ := held
  have exists_ := files ch.ofd opened present
  rw [target] at exists_
  intro f ft seen
  rw [LinuxLemmas.peer_eq] at seen ⊢
  change (do
    let a ← s.external.socketForTarget? f.target
    let .connected remote _ ← a.vsockState? | none
    return (remote.cid.toNat, remote.port.toNat)) = some _ at seen
  change (do
    let a ← u.external.socketForTarget? f.target
    let .connected remote _ ← a.vsockState? | none
    return (remote.cid.toNat, remote.port.toNat)) = some _
  rw [ft] at seen ⊢
  simp only [KernelData.socketForTarget?] at seen ⊢
  cases found : s.external.socket? ch.socket with
  | none => simp [found] at seen
  | some sock =>
    cases proto : sock.protocolState with
    | vsock state =>
      cases state with
      | connected peer q =>
        obtain ⟨after, q', found', proto'⟩ := row ch.socket peer ⟨sock, q, found, proto⟩ exists_
        simpa [found', Socket.vsockState?, proto'] using
          (show peer.cid.toNat = 3 ∧ peer.port.toNat = 5000 by
            simpa [found, Socket.vsockState?, proto] using seen)
      | _ => simp [found, Socket.vsockState?, proto] at seen

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
