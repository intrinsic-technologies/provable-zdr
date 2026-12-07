import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkSite
import ProvableZdr.Gate.LinuxLemmas.Fvpl

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkWrite
open Spec Spec.Gate LinuxUser LinuxUserProofs.EngineProjection

/-- A network decision changes only sockets. -/
theorem networkSockets {h s u id event events} (src : SourceFacts h s)
    (net : Engine.step P s (.network id event) = .next u events) :
    u = {s with external.sockets := u.external.sockets} := by
  obtain ⟨socket,found,enabled⟩ := network_enabled_of_step net
  rw [(network_step found enabled net).1]
  suffices hk : (networkResult s.external id event) = {s.external with sockets := (networkResult s.external id event).sockets} by
    exact congrArg (fun k : KernelData => {s with external := k}) hk
  apply LinuxLemmas.Fvpl.networkResult_preserves (P := fun k => k = {s.external with sockets := k.sockets})
    _ _ _ rfl
  intro k sid next same
  have tables := congrArg KernelData.openFiles same
  have kept := LinuxLemmas.Fvpl.network_openFiles k sid next
  rw [LinuxLemmas.Fvpl.network_frame,kept]
  exact congrArg (fun x : KernelData => {x with sockets := (LinuxLemmas.Fvpl.networkUpdate k sid next).sockets, openFiles := k.openFiles}) same |>.trans (by rw [tables])

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkWrite
