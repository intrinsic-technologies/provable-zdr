import LinuxUser.Syscalls

namespace ProvableZdr.Gate.Proof

open LinuxUser LinuxUser.Syscalls

/-- The syscall census shared by the gate and its child. -/
def gateReplyNumbers : List Nat :=
  [0, 1, 2, 3, 8, 9, 10, 11, 12, 16, 19, 20, 33, 34, 41, 42, 57, 59, 61, 62, 117, 119, 158, 218, 228, 230, 231, 293, 302, 318]

end ProvableZdr.Gate.Proof
