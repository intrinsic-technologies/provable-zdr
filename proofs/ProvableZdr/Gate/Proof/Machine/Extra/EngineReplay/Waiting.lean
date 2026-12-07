import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay
import ProvableZdr.Gate.TraceProofs.PrefixReplies

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs

/-- A compatible uncut replay cannot contain a waiting joint thread at its current
endpoint. This uses the held standalone history even if the joint image lookup
at that endpoint is unavailable. -/
theorem noWaitingAtPrefix {j task b req weights run loaded past solo}
    (launch : runqLaunch gateElf b req weights run loaded) (engineSafe : Llama2c.PrefixConfined engineElf)
    (admitted : AdmittedEdges loaded past solo) (source : NextSource run past j solo)
    (found : j.external.task? run.tid = some task) (entry : SyscallEntry) :
    ¬ ChildWaiting task.phase entry := by
  intro waiting
  have alive : task.exitWork = none := by
    rcases waiting with ⟨_,ph⟩ | ⟨_,ph⟩ <;> simp [Task.exitWork,ph]
  have live := source.live task found alive
  obtain ⟨st,atSolo,sw⟩ := source.waits task entry found waiting
  have state := (extend_solo_prefix admitted live []).1
  simp only [List.append_nil,Ladder.trace] at state
  have safe := (ProvableZdr.Gate.LinuxLemmas.prefix_state (engineSafe _ _ _ _ _ _ _ _ launch.2.1) (past.map Edge.decision))
  rw [state] at safe
  obtain ⟨_,noBlock,noInterrupt⟩ := safe.completions run.tid st atSolo
  rcases sw with ⟨wait,ph⟩ | ⟨code,ph⟩
  · exact (noBlock entry wait ph).elim
  · exact (noInterrupt entry code ph).elim

end ProvableZdr.Gate.Proof.Extra.EngineReplay
