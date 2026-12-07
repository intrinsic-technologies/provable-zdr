import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerBytes
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Run
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Schedule
import ProvableZdr.Gate.Proof.MachineProcsNetwork
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- Kernel effects indexed by the accepted decision and its event list. -/
def Step (s : KernelState) (d : Decision) (u : KernelState) (es : List Event) : Prop :=
  match d with
  | .run _ => Run s.external u.external
  | .resume t _ => ResumeFrame s.external u.external t
  | .reply answers => Reply s u answers es
  | .schedule _ => Schedule s.external u.external
  | .network id event => ∃ socket, s.external.socket? id = some socket ∧
      event.enabled socket = true ∧
      u = {s with external := EngineProjection.networkResult s.external id event} ∧
      es = []
  | .trigger .. | .externalPipeEnd .. | .reapExternal .. => False

theorem accepted {s u d es} (mi : MachineInv s) (step : Engine.step P s d = .next u es) :
    Step s d u es := by
  cases d with
  | run i => exact run mi step
  | resume t a => exact resume mi step
  | reply a => exact reply mi step
  | schedule t => exact schedule mi step
  | network id event =>
    obtain ⟨socket, found, enabled⟩ := EngineProjection.network_enabled_of_step step
    exact ⟨socket, found, enabled, EngineProjection.network_step found enabled step⟩
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨_, facts⟩ := mi.procs
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
    contradiction

theorem network_gateByte {p s u socket event es}
    (step : Engine.step p s (.network socket event) = .next u es) (addr : Nat) :
    Control.gateByte u addr = Control.gateByte s addr := by
  obtain ⟨tasks, spaces, backing, _⟩ := network_child_tables step
  simp only [Control.gateByte, KernelData.task?, KernelData.space?, tasks, spaces, backing]

end ProvableZdr.Gate.Proof.KernelFrame
