import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.Defs
import ProvableZdr.Gate.Proof.NetworkPeer
import ProvableZdr.Gate.LinuxLemmas.Fvpl

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs.EngineProjection

private theorem updateFresh {k id} (fresh : FreshSocket k id) (sid : SocketId) (f : Socket → Socket)
    (proto : sid = id → ∀ s, s.protocolState = .vsock .unconnected → (f s).protocolState = .vsock .unconnected) :
    FreshSocket (LinuxLemmas.Fvpl.networkUpdate k sid f) id := by
  obtain ⟨old,found,kind⟩ := fresh
  by_cases same : sid = id
  · exact ⟨f old, by simp [LinuxLemmas.Fvpl.networkUpdate_socket, same, found], proto same old kind⟩
  · exact ⟨old, by simp [LinuxLemmas.Fvpl.networkUpdate_socket, same, found], kind⟩

private theorem effectFresh (sock : Socket) (proto : sock.protocolState = .vsock .unconnected)
    (event : Socket.NetworkEvent) : (event.effect sock).protocolState = .vsock .unconnected := by
  rw [LinuxLemmas.Fvpl.effect_unconnected proto event]
  exact proto

private theorem resultFresh {k id} (live : FreshSocket k id) (sid : SocketId) (event : Socket.NetworkEvent) :
    FreshSocket (networkResult k sid event) id := by
  rw [LinuxLemmas.Fvpl.networkResult_eq]
  exact updateFresh live sid event.effect (fun _ s p => effectFresh s p event)

/-- Peer events cannot establish a connection before the gate issues its connect. -/
theorem FreshSocket.network {s u : KernelState} {id sid event es}
    (fresh : FreshSocket s.external id) (step : Engine.step P s (.network sid event) = .next u es) :
    FreshSocket u.external id := by
  obtain ⟨sock,lookup,enabled⟩ := network_enabled_of_step step
  obtain ⟨after,_⟩ := network_step lookup enabled step
  rw [after]
  exact resultFresh fresh sid event

end ProvableZdr.Gate.Proof.Boot
