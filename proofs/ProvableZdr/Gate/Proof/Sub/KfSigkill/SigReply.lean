import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigDeliver

/-! # `SigStep` through syscall completion

`completeSyscall` after a handler: the caller's resume and its signal delivery, a block, or an
exit. The handler's own step is a hypothesis. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM

/-- What delivery to `tid` needs at kernel `k`: nothing pending, or a child task with default
dispositions. -/
def DeliverReady (k : KernelData) (tid : Tid) : Prop :=
  ∀ task, k.task? tid = some task → task.signalPending = false ∨
    (task.process ≠ .namespaceInit ∧ tid ≠ pid1 ∧ Pid1ProcessFacts k ∧
      ∃ proc, k.process? task.process = some proc ∧
        ∀ n, (proc.action n).ignores n = false → (proc.action n).handler = Signal.SIG_DFL)

end ProvableZdr.Gate.Proof.KfSigkill
