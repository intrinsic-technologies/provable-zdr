import ProvableZdr.Gate.Proof.Machine.Quiet.Tty
import ProvableZdr.Gate.Proof.Files.OutsideTask

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

theorem tty_readInput_output {t u : Tty} {requested count bytes}
    (read : t.readInput requested count = some (bytes,u)) : u.output = t.output := by
  unfold Tty.readInput at read
  split at read
  · cases read; rfl
  · cases available : t.availableInput? with
    | none => simp [available] at read
    | some line =>
      simp only [available] at read
      split at read <;> cases read <;> rfl

theorem network_frame {s u : KernelState} {socket event es}
    (step : Engine.step P s (.network socket event) = .next u es) :
    EdgeFrame s.external u.external ∧ u.external.pipes = s.external.pipes := by
  have view := EngineProjection.network_view step
  have field {α : Type} (f : KernelData → α) := congrArg
    (fun v : EngineProjection.EngineSocketView => f v.machine.external) view
  exact ⟨EdgeFrame.same (field (·.ttys)) (field (·.fileSystem)) (field (·.backing)), field (·.pipes)⟩

theorem trigger_frame {s u : KernelState} {file answers es}
    (step : Engine.step P s (.trigger file answers) = .next u es) :
    EdgeFrame s.external u.external ∧ u.external.pipes = s.external.pipes := by
  rcases VM.engine_trigger_every P s file answers with reject | ⟨_,_,_,_,_,_,_,expired,_⟩
  · rw [reject] at step; contradiction
  · rw [expired] at step; cases step; exact ⟨.same, rfl⟩

theorem reapExternal_frame {s u : KernelState} {pid es}
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    EdgeFrame s.external u.external ∧ u.external.pipes = s.external.pipes ∧
      u.external.openFiles.openFiles = s.external.openFiles.openFiles := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i next reaped
  cases step
  unfold KernelData.reapExternal at reaped
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at reaped
  obtain ⟨_, _, _, _, rfl⟩ := reaped
  exact ⟨.same, rfl, rfl⟩

end ProvableZdr.Gate.Proof.Quiet
