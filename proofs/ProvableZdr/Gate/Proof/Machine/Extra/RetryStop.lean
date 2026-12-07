import ProvableZdr.Gate.Proof.Machine.KernelFrame.StackRetries
import ProvableZdr.Gate.Contracts.Boot.Replies

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- A syscall stack retry completes or reports its ordinary stop when each
requested growth points to an existing upper mapping and consumes an answer. -/
theorem retry_stop {α : Type} {body : SysM α} {ctx : Context} {why}
    (quiet : ∀ k answers stopped, KernelFrame.Grows ctx.kernel k →
      body.run {ctx with kernel := k, answers, failedGrowths := some []} = .error stopped → Boot.QuietStop stopped)
    (request : ∀ k answers sid start count left, KernelFrame.Grows ctx.kernel k →
      body.run {ctx with kernel := k, answers, failedGrowths := some []} =
        .error (.input (.grewStack sid start count left)) →
      answers ≠ [] ∧ ∃ page, k.mappingAt? ⟨sid⟩ ((start + count) * BackingStore.pageSize) = some page)
    (stop : (growingStacks body).run ctx = .error why) : Boot.QuietStop why := by
  let recurse := privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.growingStacksFrom
  have go (n) (k : KernelData) (answers : List Answer) (grow : KernelFrame.Grows ctx.kernel k)
      (fuel : answers.length < n) (ran : recurse body ctx n k answers = .error why) : Boot.QuietStop why := by
    induction n generalizing k answers with
    | zero => omega
    | succ n ih =>
      conv at ran => lhs; whnf
      split at ran
      · rename_i sid start count rest bodyRan
        obtain ⟨nonempty, page, upper⟩ := request k answers _ _ _ _ grow bodyRan
        dsimp only at ran
        rw [upper] at ran
        apply ih _ _ (grow.grow _ _ _ _ upper) _ ran
        have pos : 0 < answers.length := List.length_pos_iff.mpr nonempty
        rw [List.length_eraseIdx_of_lt (by omega)]
        omega
      · cases ran
      · rename_i stopped raw
        cases ran
        exact quiet k answers _ grow raw
  exact go _ _ _ .refl (by omega) stop

end ProvableZdr.Gate.Proof.Extra.KernelStop
