import ProvableZdr.Gate.Proof.Machine.Extra.OpenPipeBoot
import ProvableZdr.Gate.Proof.Machine.Quiet.FootprintReached
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Extra.OpenPipe
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Sub.HandlerWalks.Live

/-- Network delivery can update an epoll description. A pipe target survives that update. -/
theorem network {s u : KernelState} {sock event es}
    (step : Engine.step P s (.network sock event) = .next u es) : PipeFrame s.external u.external := by
  refine PipeFrame.of_parts (fun {id f p} opened target => ?_) (fun held => ?_)
  · obtain ⟨old, found, _, changed | same⟩ := (network_child_tables step).2.2.2.2.2 id f opened
    · obtain ⟨a, _, epoll, _⟩ := changed
      rw [epoll] at target
      cases target
    · exact ⟨id, old, found, same.symm.trans target⟩
  · rwa [(Quiet.network_frame step).2]

/-- The ordinary machine decisions preserve pipe liveness by their two table projections.
The syscall reply and retry cases supply their handler-specific facts at the same source. -/
theorem step_of_calls {s u : KernelState} {d es} (mi : MachineInv s) (old : PipesLive s.external)
    (reply : ∀ answers, d = .reply answers → PipesLive u.external)
    (resume : ∀ tid answers, d = .resume tid answers → PipesLive u.external)
    (step : Engine.step P s d = .next u es) : PipesLive u.external := by
  cases d with
  | run inputs =>
    obtain ⟨pipes, opened⟩ := Quiet.runEdits_tables (KernelFrame.run_edits mi step)
    exact (PipeFrame.same pipes (congrArg OpenFileTable.openFiles opened)).live old
  | schedule tid =>
    obtain ⟨pipes, opened⟩ := Quiet.stored_tables (KernelFrame.schedule mi step).stored
    exact (PipeFrame.same pipes (congrArg OpenFileTable.openFiles opened)).live old
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
    contradiction
  | network sock ev => exact (network step).live old
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨_, pipes, opened⟩ := Quiet.reapExternal_frame step
    exact (PipeFrame.same pipes opened).live old
  | reply answers => exact reply answers rfl
  | resume tid answers => exact resume tid answers rfl

end ProvableZdr.Gate.Proof.Extra.OpenPipe
