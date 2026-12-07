import ProvableZdr.Gate.Proof.Sub.HandlerWalks.CopyCompletion
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.Quiet

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts

/-- An accepted retry wrapper with an accessible buffer runs the native handler on
the original kernel. Only the retry bookkeeping is local to the wrapper. -/
theorem first_run_of_no_growth {α} {m : SysM α} {c last : Context} {v}
    (safe : ∀ i st n rem, m.run {c with failedGrowths := some []} ≠ .error (.input (.grewStack i st n rem)))
    (done_ : (growingStacks m).run c = .ok (v,last)) :
    ∃ mid, m.run {c with failedGrowths := some []} = .ok (v,mid) ∧ last.kernel = mid.kernel := by
  cases ran : m.run {c with failedGrowths := some []} with
  | error err =>
    have quiet : ∀ i st n rem, err ≠ .input (.grewStack i st n rem) := by
      rintro i st n rem rfl; exact safe i st n rem ran
    rw [VM.growingStacks_run_error _ c err ran quiet] at done_
    contradiction
  | ok value =>
    obtain ⟨a,mid⟩ := value
    rw [VM.growingStacks_run_ok _ c mid a ran] at done_
    cases done_
    exact ⟨mid,rfl,rfl⟩

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
