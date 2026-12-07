import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeConnect
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeDup2
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExec
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExitGroup
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeIoctl
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeOpen
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeWait4
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeWrite
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ChildWriteFd

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases

theorem completionCases : CompletionCases where
  read := readCompleted
  write := writeCompleted_of_childWriteFd KfSigkill.childWriteFd
  openFile := openCompleted
  ioctl := ioctlCompleted
  dup2 := dup2Completed
  socket := socketCompleted
  connect := connectCompleted
  execve := execveCompleted
  wait4 := wait4Completed
  exitGroup := ExitGroup.exitGroupCompleted
  pipe2 := pipe2Completed
  prlimit64 := prlimitCompleted

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
