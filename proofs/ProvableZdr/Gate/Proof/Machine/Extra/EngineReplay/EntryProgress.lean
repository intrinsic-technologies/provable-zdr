import ProvableZdr.Gate.Proof.Machine.Child
import ProvableZdr.Gate.TraceProofs.PrefixReplies
import ProvableZdr.Gate.TraceProofs.MissingDescriptor

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs

private theorem noFiltersAtEntry {loaded s tid ports past}
    (safe : Llama2c.PrefixSafe loaded tid ports) (archive : AdmittedEdges loaded past s)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none) (ref : KernelData.PendingSyscall s.external tid) :
    ref.task.seccompFilters = [] := by
  have state := (extend_solo_prefix archive live []).1
  simp only [List.append_nil,Ladder.trace] at state
  have stateSafe := (ProvableZdr.Gate.LinuxLemmas.prefix_state safe (past.map Edge.decision))
  rw [state] at stateSafe
  exact (stateSafe.completions tid ref.task (pendingSyscall_lookup ref).2.1).1

end ProvableZdr.Gate.Proof.Extra.EngineReplay
