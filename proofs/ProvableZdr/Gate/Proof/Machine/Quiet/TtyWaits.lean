import ProvableZdr.Gate.Proof.Machine.Quiet.EpollWait
import ProvableZdr.Gate.Proof.Machine.Quiet.FutexWait
import ProvableZdr.Gate.Proof.Machine.Quiet.KvmWait
import ProvableZdr.Gate.Proof.Machine.Quiet.MremapWait
import ProvableZdr.Gate.Proof.Machine.Quiet.PollWait
import ProvableZdr.Gate.Proof.Machine.Quiet.StreamWait

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserProofs Retry

private theorem waitTty {k u : KernelData} (edit : WaitEdit k u) : TtyKept k u :=
  .of_ttys edit.ttys

private theorem streamTty {k u : KernelData} (edit : Streams.Edit k u) : TtyKept k u :=
  .of_ttys edit.ttys

/-- Every engine and wait decision preserves tty output given the raw handler frames. On
lean-x86 every socket wait is AF_VSOCK and a resumed call has no message-batch
continuation, so no socket-family or batch frames are assumed. -/
theorem ttyOutputFrame_of_handlers (handlers : CatalogHandlerFrames) : TtyOutputFrame := by
  apply ttyOutputFrame_of_operations handlers
  intro tid t e w
  cases w with
  | pause => exact (pauseFrames ..).map waitTty
  | child => exact (childFrames ..).map waitTty
  | sleep => exact (sleepFrames ..).map waitTty
  | pipeRead => exact (Streams.pipeReadFrames ..).map streamTty
  | pipeWrite => exact (Streams.pipeWriteFrames ..).map streamTty
  | pipeReadv => exact (Streams.pipeReadvFrames ..).map streamTty
  | pipeWritev => exact (Streams.pipeWritevFrames ..).map streamTty
  | socket sock =>
    cases sock with
    | vsock w => exact (Streams.vsockFrames tid t e w).map streamTty
  | mremap => exact Remap.frames ..
  | poll => exact Polling.pollFrames ..
  | epoll => exact Polling.epollFrames ..
  | eventfdRead => exact Counter.eventReadFrames ..
  | eventfdWrite => exact Counter.eventWriteFrames ..
  | timerfdRead => exact Counter.timerReadFrames ..
  | futex => exact futexFrames ..
  | driver w => exact kvmFrames ..

end ProvableZdr.Gate.Proof.Quiet
