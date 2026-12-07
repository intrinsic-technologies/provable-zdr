import LinuxUser.Syscalls.Kill
import ProvableZdr.Gate.Contracts.Attempt.Private

namespace ProvableZdr.Gate.Proof
open LinuxUser Syscalls


/-- CAP_KILL discharges the handler's permission test across process groups,
including after the child has switched its real and saved user IDs. -/
theorem kill_present_permission (sender receiver : Credentials)
    (cap : sender.capabilities.kill = true) :
    (privconst% LinuxUser.Syscalls.Kill LinuxUser.Syscalls.Kill.permitted) sender receiver = true := by
  change (_ || sender.capabilities.kill) = true
  simp [cap]

end ProvableZdr.Gate.Proof
