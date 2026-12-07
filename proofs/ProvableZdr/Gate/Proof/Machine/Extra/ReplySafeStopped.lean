import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecClosed
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExitClosed
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafePrlimitClosed
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeWait4Stop
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.Dup2
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.Ioctl
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.Pipe2
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.Read
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.Socket
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.Write
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.Connect
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.Nanosleep
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.Open
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.Setresgid
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.Setresuid

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases

theorem stopCasesOfWrite (writeCase : Stopped 1) : StopCases where
  read := readStopped
  write := writeCase
  openFile := openStopped
  ioctl := ioctlStopped
  dup2 := dup2Stopped
  socket := socketStopped
  connect := connectStopped
  execve := execveStopped
  wait4 := wait4Stopped
  setresuid := setresuidStopped
  setresgid := setresgidStopped
  nanosleep := nanosleepStopped
  exitGroup := exitGroupStopped
  pipe2 := pipe2Stopped
  prlimit64 := prlimitStopped

theorem stopCases : StopCases := stopCasesOfWrite writeStopped

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
