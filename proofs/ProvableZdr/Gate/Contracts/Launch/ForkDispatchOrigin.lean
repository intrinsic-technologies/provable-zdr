import ProvableZdr.Gate.Contracts.Launch.ForkUserFresh
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls

/-- Project any blocked completion back to the raw handler's task phases.
The rseq refresh can change the caller's task record but keeps its phase. -/
theorem blocked_completion_phase {s u : KernelState} {owner : Tid} {out : Syscalls.Result} {es}
    (blocked : out.outcome = .blocked) (step : Engine.completeSyscall P s owner out = .next u es)
    (tid : Tid) : (u.external.task? tid).map Task.phase = (out.kernel.task? tid).map Task.phase := by
  simp only [Engine.completeSyscall,Rseq.guardTransition,blocked] at step
  split at step <;> try contradiction
  split at step
  · cases step; rfl
  · split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    change ((Rseq.scheduleRefreshFor out.kernel owner).task? tid).map Task.phase = _
    rw [Rseq.scheduleRefreshFor,task?_modifyTask]
    split
    · subst tid; cases out.kernel.task? owner <;> rfl
    · rfl

end ProvableZdr.Gate.Proof
