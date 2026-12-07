import ProvableZdr.Spec.Llama2c.Statements
import ProvableZdr.Llama2c.PendingCallOk

/-! The engine's pending-call fact. `Llama2c.PrefixSafe` has no pending-call clause; the gate
reads the fact from the export `Llama2c.pending_call_ok`, at the quantification of `PrefixSafe`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- A call task `tid` has issued in `s` and the kernel has not answered yet meets the rules of a
completed one (`CallOk`): its number and registers meet `argsOk`, and an `open` names `/m` or `/t`. -/
def Engine.PendingCallOk (s : KernelState) (tid : Tid) : Prop :=
  ∀ ref : KernelData.PendingSyscall s.external tid,
    Spec.Llama2c.argsOk (LinuxUser.Engine.syscallNumber ref.entry.context).toNat
        (LinuxUser.Engine.syscallArguments ref.entry.context) = true ∧
      ((LinuxUser.Engine.syscallNumber ref.entry.context).toNat = Spec.Llama2c.SYS_open →
        Spec.Llama2c.OpenPathOk s (LinuxUser.Engine.syscallArguments ref.entry.context).arg1)

/-- Every engine launch, at the end of every decision prefix in which the outside reader stays
passive, has its pending call within the engine rules. -/
def Engine.PrefixPendingCallOk : Prop :=
  ∀ {loaded tid launch limits body sys user ports},
    Spec.Llama2c.LaunchFor engineElf loaded tid launch limits body sys user ports →
    ∀ ds, PassiveOutsideList ds → Engine.PendingCallOk (Ladder.trace P loaded ds).state tid

/-- `Llama2c.pending_call_ok`: a call the engine has issued and the kernel has not answered
yet meets the completed-call rules. -/
theorem Engine.pendingCallOk : Engine.PrefixPendingCallOk := by
  intro loaded tid launch limits body sys user ports launched ds passive
  exact ProvableZdr.Llama2c.pending_call_ok launched ds passive

end ProvableZdr.Gate.Proof
