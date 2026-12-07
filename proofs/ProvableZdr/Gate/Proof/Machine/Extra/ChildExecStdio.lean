import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecCwd
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Exec
import ProvableZdr.Gate.Proof.Machine.EngineOccupied

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- A successful gate exec consumes the measured stage-three table of
the same child that issued the call. Its non-CLOEXEC slots and original
pipe targets survive handler completion and any subsequent signal delivery. -/
theorem exec_stdio_of_source {h s d u es} (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) : ExecStdio ⟨s,d,u,es⟩ := by
  apply Quiet.exec_of_source_at (KernelFrame.exec_keeps src.machine) step
  intro tid hit
  obtain ⟨answers,decision⟩ := Quiet.executed_reply hit
  change d = .reply answers at decision
  subst d
  obtain ⟨call,_,number,child,_⟩ := pending_at_exec src.machine hit
  exact EngineOccupied.execSource src child call number

end ProvableZdr.Gate.Proof.Extra.ChildTrack
