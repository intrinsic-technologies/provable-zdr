import LinuxUserPrelude.Entry.Descriptors

namespace ProvableZdr.Llama2c
open LinuxUser LinuxUserPrelude

/-- No description that the task's descriptor table references is an armed timerfd. -/
def ReachableTimersQuiet (s : KernelState) (tid : Tid) : Prop :=
  ∀ fd f state deadline, descriptorFile? s tid fd = some f → f.target = .timerfd state →
    state.timer ≠ .armed deadline

end ProvableZdr.Llama2c
