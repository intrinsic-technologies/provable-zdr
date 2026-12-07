import ProvableZdr.Llama2c.ZeroDataRetention

/-! The gate's `PendingCallOk` for the llama2c engine, read off the same game as
`ProvableZdr.Llama2c.zero_data_retention` (`Composition.pending_call_ok_of_parts`). Every live state
of the game has `Composition.StateFacts`, whose `calls` field is this fact, and an exit leaves no
call pending. The statement holds at the quantification of `Spec.Llama2c.PrefixSafe`: every launch,
and every decision list in which the outside reader stays passive (`PassiveOutsideList`). -/

namespace ProvableZdr.Llama2c

open LinuxUser LinuxUserPrelude ProvableZdr.Spec ProvableZdr.Spec.Llama2c

/-- A call task `tid` has issued in `s` and the kernel has not answered yet meets the rules of a
completed one (`CallOk`): its number and registers meet `argsOk`, and an `open` names `/m` or `/t`. -/
def PendingCallOk (s : KernelState) (tid : Tid) : Prop :=
  ∀ ref : KernelData.PendingSyscall s.external tid,
    argsOk (LinuxUser.Engine.syscallNumber ref.entry.context).toNat
        (LinuxUser.Engine.syscallArguments ref.entry.context) = true ∧
      ((LinuxUser.Engine.syscallNumber ref.entry.context).toNat = SYS_open →
        OpenPathOk s (LinuxUser.Engine.syscallArguments ref.entry.context).arg1)

/-- At the end of every decision prefix in which the outside reader stays passive, a call the
    engine has issued and the kernel has not answered yet meets the completed-call rules. This is
    the gate's `PendingCallOk`, at the quantification of `PrefixSafe`. -/
theorem pending_call_ok :
    ∀ {loaded tid launch limits body sys user ports},
      LaunchFor Gate.engineElf loaded tid launch limits body sys user ports →
      ∀ ds, PassiveOutsideList ds → PendingCallOk (Ladder.trace P loaded ds).state tid :=
  fun ok ds passive => Composition.pending_call_ok_of_parts ZeroDataRetention.parts ok ds passive

end ProvableZdr.Llama2c
