import ProvableZdr.Spec.Llama2c.EngineRules

namespace ProvableZdr.Llama2c.Main.Cleanup

open LinuxUser Spec.Llama2c

/-- The v5.1 argument rule for musl's attempt to rewind unread stdin bytes.
The displacement is the 64-bit difference of the two reached FILE cursors. -/
def StdinSeekAllowed (rule : Nat → Syscalls.RawArguments → Bool) : Prop :=
  ∀ a, a.arg1 = 0 → a.arg3 = SEEK_CUR → rule SYS_lseek a = true

/-- The frozen v5.1 gate admits the seek for every value of RSI. -/
theorem stdinSeekAllowed : StdinSeekAllowed argsOk := by
  intro a fd mode
  change ((_ && _ && _) || (a.arg1 == 0 && a.arg3 == SEEK_CUR)) = true
  simp [fd, mode]

end ProvableZdr.Llama2c.Main.Cleanup
