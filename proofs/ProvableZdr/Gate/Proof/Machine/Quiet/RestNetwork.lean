import ProvableZdr.Gate.Proof.Network
import ProvableZdr.Gate.Proof.NetworkControl
import ProvableZdr.Gate.Proof.NetworkWire
import ProvableZdr.Gate.Proof.Successor
import ProvableZdr.Gate.Contracts.Cleanup.PauseCuts
import ProvableZdr.Gate.Proof.Machine.Defs

/-! # `Refinement` across an accepted network decision

`GateContract.networkRefinement` and its use in `GateContract.networkFacts` (`Proof/Release.lean`)
sit above `Machine/Invariant.lean`. This file has the same proof below it, with the socket
protocols taken from `MachineInv.sockets` in place of `GateContract.vsockProtocols` and the socket
view from `EngineProjection.network_view`. -/

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs.EngineProjection

/-- The historical read/send/pipe witnesses persist across accepted peer traffic.
The network transition may change queue credit and reset every VSOCK stream. -/
theorem networkRefinement {h s w id event u es} (inv : Invariant installed h s w)
    (step : Engine.step P s (.network id event) = .next u es)
    (view : engineSocketView u = engineSocketView s)
    (empty : es = [])
    (crypto : Control.LiveCrypto h s → Control.LiveCrypto (h ++ [⟨s,.network id event,u,es⟩]) u)
    (scrub : Control.ScrubProgress (h ++ [⟨s,.network id event,u,es⟩]) u)
    (kill : KillCut installed (h ++ [⟨s,.network id event,u,es⟩]) u)
    (images : Control.ImageLayout (h ++ [⟨s,.network id event,u,es⟩]) u)
    (dispatcher : Control.DispatcherFrame u) (pages : Control.PrivateWrites u.external)
    (separate : Control.PrivateBacking u)
    (lifetime : ChildLifetime (h ++ [⟨s,.network id event,u,es⟩]) u) :
    Refinement installed (h ++ [⟨s,.network id event,u,es⟩]) u w := by
  have mon := (network_observations (h := h) (network_silent step empty) empty).2
  have same := congrArg EngineSocketView.machine view
  refine ⟨?_, ?_, ?_, kill, lifetime⟩
  · intro _
    have prior : h ≠ [] := by
      obtain ⟨sock,found,_⟩ := network_enabled_of_step step
      cases inv.reached with
      | boot _ loaded => rw [boot_socket_none loaded id] at found; contradiction
      | snoc prev _ => simp
    exact (inv.endpoint.refined.wire prior).network step empty
  · apply Successor.attempts_quiet (e := ⟨s,.network id event,u,es⟩) inv.endpoint.refined.attempts rfl
    · have stable := congrArg Monitor.attempts mon
      exact stable
    · rfl
    · intro tid
      rfl
    · intro tid _
      rfl
    · exact empty
    · intro tid
      have stable := congrArg (fun k : KernelState => k.external.task? tid) same
      exact stable
    · intro pid
      have stable := congrArg (fun k : KernelState => k.external.process? pid) same
      exact stable
  · apply Successor.machine_of_layout images scrub dispatcher pages separate
    · intro active
      have sel := congrArg Control.selected same
      change Control.selected u = Control.selected s at sel
      have setup := inv.endpoint.refined.machine.syscall (sel ▸ active)
      have star := congrArg (fun k : KernelState => k.IA32_LSTAR) same
      have sce := congrArg (fun k : KernelState => k.IA32_EFER.SCE) same
      exact ⟨star.trans setup.lstar,sce.trans setup.sce⟩
    · intro active
      have sel := congrArg Control.selected same
      change Control.selected u = Control.selected s at sel
      rcases inv.endpoint.refined.machine.control (sel ▸ active) with gate | live
      · exact .inl (gate.network view)
      · exact .inr (crypto live)

/-- `Refinement` at the successor of an accepted network decision. -/
theorem network_refined {h s w id event u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    Refinement installed (h ++ [⟨s,.network id event,u,es⟩]) u w := by
  have view := network_view step
  have empty := network_no_events mi.sockets step
  have mon := (network_observations (h := h) (network_silent step empty) empty).2
  exact networkRefinement inv step view empty
    (fun live => live.peer (by intro i impossible; contradiction) step)
    (Control.network_scrub_of_guard inv.endpoint.refined.machine.scrub view
      (fun guard => Cleanup.pause_guard_network guard mi.sockets step))
    (network_killCut inv.endpoint.refined.kill view mon)
    (Control.network_images inv.endpoint.refined.machine.images view)
    (Control.network_dispatcher inv.endpoint.refined.machine.dispatcher view)
    (Control.network_privateWrites inv.endpoint.refined.machine.privateWrites view)
    (Control.network_backingPages inv.endpoint.refined.machine.backingPages view)
    (network_lifetime inv.endpoint.refined.lifetime view)

end ProvableZdr.Gate.Proof.QuietRest
